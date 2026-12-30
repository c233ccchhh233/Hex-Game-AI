#pragma GCC optimize("-Ofast")
#define inmap(x,y) ( ((unsigned)(x)<SIZE) && ((unsigned)(y)<SIZE) )
#include <iostream>
#include <cstring>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <algorithm>
#include <chrono>
#include <queue>
#include <immintrin.h>
#include <cstdint>
#include <random>
#include <thread>
#include <atomic>
#include <condition_variable>
using namespace std;
using namespace std::chrono;
high_resolution_clock::time_point start;
struct Move {
	int8_t ex;
	int8_t ey;
	int value;
	Move(int8_t x1, int8_t y1, int cnt)
		:ex(x1), ey(y1), value(cnt) {
	}
};
int fl = 0; int8_t depth, x3, y3;//我的数
enum Flag { EXACT, LOWER, UPPER };
struct TTEntry {
	uint64_t hash;  // 存储完整64位哈希
	int ev;
};
struct zhuTTEntry {
	uint64_t hash;  // 存储完整64位哈希
	int value;
	int8_t age;
	Flag flag;
};
constexpr int TT_SIZE = 1 << 20; // 1MB
TTEntry transpositionTable[TT_SIZE];
zhuTTEntry Table[TT_SIZE];
void storeTTEntry(uint64_t hash, int ev) {
	TTEntry* entry = &transpositionTable[hash % TT_SIZE];
	if (entry->hash != hash) {
		entry->hash = hash;
		entry->ev = ev;
	}
}

void zhustoreTTEntry(uint64_t hash, int value, Flag flag) {
	zhuTTEntry* entry = &Table[hash % TT_SIZE];
	if (entry->hash != hash || entry->age != depth) {
		entry->hash = hash;
		entry->value = value;
		entry->age = depth;
		entry->flag = flag;
	}
}
int8_t currBotColor = -1; // 我所执子颜色（1为红黑，-1为蓝白，棋盘状态亦同）
constexpr const int SIZE = 13;
int whiteplusboard[SIZE - 2][SIZE - 2];
int blackplusboard[SIZE - 2][SIZE - 2];
int resultX, resultY;
uint64_t zobristTable[2][SIZE][SIZE];
void finddo(int x, int y, int8_t cc[SIZE][SIZE], const int8_t(&board)[SIZE][SIZE], int color) {
	static int board1[SIZE][SIZE] = { 0 }, ver = 0;
	static bool board2[SIZE][SIZE] = { 0 };
	int nx, ny, x1, y1;
	static constexpr int8_t dirx[6] = { 1,-1,0,0,1,-1 };
	static constexpr int8_t diry[6] = { 0,0,1,-1,-1,1 };
	static int cx[150], cy[150], cx1[150], cy1[150], cx2[150], cy2[150];
	static int head = 0, tail = 0, head1 = 0, tail1 = 0, head2 = 0, tail2 = 0;
	head = tail = tail1 = head1 = head2 = tail2 = 0;
	ver++;
	board1[x][y] = ver;
	memset(board2, 0, sizeof(board2));
	for (int f = 0; f < 6; f++) {
		nx = x + dirx[f];
		ny = y + diry[f];
		if (inmap(nx, ny)) {
			cx[tail] = nx;
			cy[tail] = ny;
			tail++;
			board1[nx][ny] = ver;
		}
	}
	while (head != tail) {
		x1 = cx[head];
		y1 = cy[head];
		head++;
		if (board[x1][y1] != 0) {
			if (board[x1][y1] == color) {
				for (int i = 0; i < 6; i++) {
					nx = x1 + dirx[i];
					ny = y1 + diry[i];
					if (inmap(nx, ny) && board1[nx][ny] != ver) {
						cx[tail] = nx;
						cy[tail] = ny;
						tail++;
						board1[nx][ny] = ver;
					}
				}
			}
		}
		else {
			cc[x1][y1] = 1;
			cx1[tail1] = x1;
			cy1[tail1] = y1;
			tail1++;
		}
	}
	for (int k = 2; k <= 100; k++) {
		if (k % 2 == 0) {
			if (head1 == tail1) {
				break;
			}
			head2 = tail2 = 0;
			while (head1 != tail1) {
				x = cx1[head1];
				y = cy1[head1];
				head1++;
				head = tail = 0;
				ver++;
				board1[x][y] = ver;
				for (int f = 0; f < 6; f++) {
					nx = x + dirx[f];
					ny = y + diry[f];
					cx[tail] = nx;
					cy[tail] = ny;
					tail++;
					board1[nx][ny] = ver;
				}
				while (head != tail) {
					x1 = cx[head];
					y1 = cy[head];
					head++;
					if (board[x1][y1] != 0) {
						if (board[x1][y1] == color) {
							for (int i = 0; i < 6; i++) {
								nx = x1 + dirx[i];
								ny = y1 + diry[i];
								if (inmap(nx, ny) && board1[nx][ny] != ver) {
									cx[tail] = nx;
									cy[tail] = ny;
									tail++;
									board1[nx][ny] = ver;
								}
							}
						}
					}
					else {
						if (cc[x1][y1] == 0) {
							if (board2[x1][y1] == 0) {
								board2[x1][y1] = 1;
							}
							else if (board2[x1][y1] == 1) {
								cc[x1][y1] = k;
								cx2[tail2] = x1;
								cy2[tail2] = y1;
								tail2++;
							}
						}
					}
				}
			}
		}
		else {
			if (head2 == tail2) {
				break;
			}
			head1 = tail1 = 0;
			while (head2 != tail2) {
				x = cx2[head2];
				y = cy2[head2];
				head2++;
				head = tail = 0;
				ver++;
				board1[x][y] = ver;
				for (int f = 0; f < 6; f++) {
					nx = x + dirx[f];
					ny = y + diry[f];
					cx[tail] = nx;
					cy[tail] = ny;
					tail++;
					board1[nx][ny] = ver;
				}
				while (head != tail) {
					x1 = cx[head];
					y1 = cy[head];
					head++;
					if (board[x1][y1] != 0) {
						if (board[x1][y1] == color) {
							for (int i = 0; i < 6; i++) {
								nx = x1 + dirx[i];
								ny = y1 + diry[i];
								if (inmap(nx, ny) && board1[nx][ny] != ver) {
									cx[tail] = nx;
									cy[tail] = ny;
									tail++;
									board1[nx][ny] = ver;
								}
							}
						}
					}
					else {
						if (cc[x1][y1] == 0) {
							if (board2[x1][y1] == 0) {
								board2[x1][y1] = 1;
							}
							else if (board2[x1][y1] == 1) {
								cc[x1][y1] = k;
								cx1[tail1] = x1;
								cy1[tail1] = y1;
								tail1++;
							}
						}
					}
				}
			}
		}
	}
}
void findandvalue(const int8_t(&board)[SIZE][SIZE]) {
	static int8_t lu[SIZE][SIZE] = { 0 },//左
		ld[SIZE][SIZE] = { 0 },//下
		ru[SIZE][SIZE] = { 0 },//上
		rd[SIZE][SIZE] = { 0 };//右
	memset(lu, 0, sizeof(lu));
	memset(ld, 0, sizeof(ld));
	memset(ru, 0, sizeof(ru));
	memset(rd, 0, sizeof(rd));
	finddo(1, 0, lu, board, -1);
	finddo(12, 1, ld, board, 1);
	finddo(0, 1, ru, board, 1);
	finddo(1, 12, rd, board, -1);

	for (int i = 1; i < SIZE - 1; i++) {
		for (int j = 1; j < SIZE - 1; j++) {
			if (board[i][j] == 0) {
				if (ru[i][j] != 0 && ld[i][j] != 0) {
					blackplusboard[i - 1][j - 1] = ru[i][j] + ld[i][j];
				}
				else {
					blackplusboard[i - 1][j - 1] = 100;
				}
				if (rd[i][j] != 0 && lu[i][j] != 0) {
					whiteplusboard[i - 1][j - 1] = rd[i][j] + lu[i][j];
				}
				else {
					whiteplusboard[i - 1][j - 1] = 100;
				}
			}
			else {
				blackplusboard[i - 1][j - 1] = 100;
				whiteplusboard[i - 1][j - 1] = 100;
			}
		}
	}
	return;
}
int ev(const int8_t(&board)[SIZE][SIZE], uint64_t hash) {
	int M = 100, blackpotential = 100, whitepotential = 100, whitemobility = 0, blackmobility = 0;
	TTEntry* entry = &transpositionTable[hash % TT_SIZE];
	if (entry->hash == hash) {
		return entry->ev;
	}
	findandvalue(board);
	for (int i = 0; i < SIZE - 2; i++) {
		for (int j = 0; j < SIZE - 2; j++) {
			if (blackplusboard[i][j] == blackpotential) blackmobility++;
			else if (blackplusboard[i][j] < blackpotential) {
				blackpotential = blackplusboard[i][j];
				blackmobility = 1;
			}
			if (whiteplusboard[i][j] == whitepotential)whitemobility++;
			else if (whiteplusboard[i][j] < whitepotential) {
				whitepotential = whiteplusboard[i][j];
				whitemobility = 1;
			}
		}
	}
	int score = -(M * (blackpotential - whitepotential) - (blackmobility - whitemobility));
	storeTTEntry(hash, score);
	return score;

}//评估
int ccc(int nowcolor, int deep, int alpha, int beta, int8_t(&board)[SIZE][SIZE], uint64_t hash) {
	int bestscore, score, c2, nx, ny, c3, c4;
	float c;
	uint64_t newHash;
	static constexpr int8_t dirx[18] = { 1,0,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1 };
	static constexpr int8_t diry[18] = { -1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1,1,0 };
	static constexpr int8_t shx[6] = { 1,-1,-2,-1,1,2 };
	static constexpr int8_t shy[6] = { -2,-1,1,2,1,-1 };
	int8_t bb[SIZE][SIZE] = { 0 };
	auto now = high_resolution_clock::now();
	if (duration_cast<milliseconds>(now - start).count() > 980) {
		fl = 1;
		return 0;
	}

	zhuTTEntry* entry = &Table[hash % TT_SIZE];
	if (entry->hash == hash && entry->age == depth) {
		if (entry->flag == EXACT)
			return entry->value;
		if (entry->flag == LOWER)
			alpha = max(alpha, entry->value);
		else if (entry->flag == UPPER)
			beta = min(beta, entry->value);
		if (alpha >= beta)
			return entry->value;
	}
	vector<Move> moves;
	moves.reserve(121);
	if (deep <= 0) {
		return ev(board, hash);
	}
	if (board[resultX][resultY] == 0) {
		moves.emplace_back(resultX, resultY, -1);
		bb[resultX][resultY] = 1;
	}
	for (int i = 1; i < SIZE - 1; i++) {
		for (int j = 1; j < SIZE - 1; j++) {
			if (board[i][j] == nowcolor) {
				for (int f = 0; f < 6; f++) {
					nx = i + shx[f];
					ny = j + shy[f];
					if (inmap(nx, ny)) {
						if (board[nx][ny] == 0 && bb[nx][ny] == 0) {
							c2 = i - 6; c3 = j - 6;
							if (c2 < 0) {
								c2 = -c2;
							}
							if (c3 < 0) {
								c3 = -c3;
							}
							c = c2 + c3 + 50;
							moves.emplace_back(nx, ny, c);
							bb[nx][ny] = 1;
						}
						if (board[nx][ny] == nowcolor) {
							if (board[i + dirx[f]][j + diry[f]] == -nowcolor && board[i + dirx[f + 1]][j + diry[f + 1]] == 0) {
								moves.emplace_back(i + dirx[f + 1], j + diry[f + 1], 0);
								bb[i + dirx[f + 1]][j + diry[f + 1]] = 1;
							}
							if (board[i + dirx[f]][j + diry[f]] == 0 && board[i + dirx[f + 1]][j + diry[f + 1]] == -nowcolor) {
								moves.emplace_back(i + dirx[f], j + diry[f], 0);
								bb[i + dirx[f]][j + diry[f]] = 1;
							}
						}
					}
				}
			}
		}
	}
	for (int i = 1; i < SIZE - 1; i++) {
		for (int j = 1; j < SIZE - 1; j++) {
			if (board[i][j] == 0 && bb[i][j] == 0) {
				bb[i][j] = 1;
				if (c) {
					c2 = i - x3; c3 = j - y3;
					if (c2 < 0) {
						c2 = -c2;
					}
					if (c3 < 0) {
						c3 = -c3;
					}
					c = c2 + c3;
					c2 = i - 6; c3 = j - 6;
					if (c2 < 0) {
						c2 = -c2;
					}
					if (c3 < 0) {
						c3 = -c3;
					}
					c = c + 10 * (c2 + c3) + 100;
					moves.emplace_back(i, j, c);
				}
			}
		}
	}
	//放置评估
	sort(moves.begin(), moves.end(), [](const Move& a, const Move& b) {return a.value < b.value; });

	bestscore = ((nowcolor == 1) ? -10000000 : 10000000);
	if (nowcolor == 1) {
		bool isFirstMove = true;
		for (const auto& move : moves) {
			board[move.ex][move.ey] = 1;
			newHash = hash ^ zobristTable[0][move.ex][move.ey];
			if (isFirstMove) {
				score = ccc(-1, deep - 1, alpha, beta, board, newHash);
				isFirstMove = false;
			}
			else {
				score = ccc(-1, deep - 1, alpha, alpha + 1, board, newHash);
				if (score > alpha) {

					score = ccc(-1, deep - 1, alpha, beta, board, newHash);
				}
			}
			if (score > bestscore) {
				bestscore = score;
				if (deep == depth) {
					x3 = move.ex;
					y3 = move.ey;
				}
			}
			alpha = max(alpha, bestscore);
			board[move.ex][move.ey] = 0;
			if (alpha >= beta) break;
		}
	}
	else {
		bool isFirstMove = true;
		for (const auto& move : moves) {
			board[move.ex][move.ey] = -1;
			newHash = hash ^ zobristTable[1][move.ex][move.ey];
			if (isFirstMove) {
				score = ccc(1, deep - 1, alpha, beta, board, newHash);
				isFirstMove = false;
			}
			else {
				score = ccc(1, deep - 1, beta - 1, beta, board, newHash);
				if (score < beta) {
					score = ccc(1, deep - 1, alpha, beta, board, newHash);
				}
			}
			if (score < bestscore) {
				bestscore = score;
				if (deep == depth) {
					x3 = move.ex;
					y3 = move.ey;
				}
			}
			beta = min(beta, bestscore);
			board[move.ex][move.ey] = 0;
			if (alpha >= beta) break;
		}
	}
	moves.clear();
	Flag flag;
	if (bestscore <= alpha) flag = UPPER;
	else if (bestscore >= beta) flag = LOWER;
	else flag = EXACT;
	zhustoreTTEntry(hash, bestscore, flag);
	return bestscore;
}
//我的极大极小函数
void initZobrist() {
	std::mt19937_64 rng(1);  // 初始化
	for (int c = 0; c < 2; ++c)
		for (int i = 0; i < SIZE; ++i)
			for (int j = 0; j < SIZE; ++j)
				zobristTable[c][i][j] = rng();
}
int main()
{
	initZobrist(); // 添加在开头
	alignas(32) int8_t board[SIZE][SIZE] = { 2,1,1,1,1,1,1,1,1,1,1,1,2,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 -1,0,0,0,0,0,0,0,0,0,0,0,-1,
							 2,1,1,1,1,1,1,1,1,1,1,1,2 };//空白0 
	int x, y, n, score;
	//恢复目前的棋盘信息
	cin >> n;
	for (int i = 0; i < n - 1; i++) {
		cin >> x >> y; if (x != -1) board[x + 1][y + 1] = -currBotColor;//对方
		else { currBotColor = 1; }
		cin >> x >> y; if (x != -1) board[x + 1][y + 1] = currBotColor;	//我方
	}
	cin >> x >> y;
	x3 = x + 1, y3 = y + 1;
	if (x != -1) { if (n == 1) { cout << 7 << ' ' << 3 << endl; return 0; } if (n == 2 && x == 7 && y == 3) { cout << 7 << ' ' << 1 << endl; return 0; }board[x + 1][y + 1] = -currBotColor; }
	else { currBotColor = 1; cout << 1 << ' ' << 2 << endl; return 0; }//第一红能进
	start = high_resolution_clock::now();
	// 做出决策（你只需修改以下部分）
	//auto start1 = std::chrono::high_resolution_clock::now();
	for (depth = 1; depth <= 10; depth++) {
		score = ccc(currBotColor, depth, -100000, 100000, board, 0);
		if (fl == 0) {
			resultX = x3;
			resultY = y3;
		}
	}
	//auto end = std::chrono::high_resolution_clock::now();
	//auto duration = std::chrono::duration_cast<std::chrono::microseconds>(end - start1);
	//std::cout << "代码执行耗时: " << duration.count() << " 微秒" << std::endl;
	//决策结束，输出结果（你只需修改以上部分）
	// 向平台输出决策结果
	cout << resultX - 1 << ' ' << resultY - 1 << endl;
	return 0;
}
/*
12
-1 -1
1 2
5 5
2 10
5 7
5 6
4 6
4 7
3 7
3 8
2 8
1 10
0 10
1 9
0 9
1 8
0 8
1 7
0 7
1 6
0 6
1 5
0 5




3
25
2 3

4
480-490
1 4
*/