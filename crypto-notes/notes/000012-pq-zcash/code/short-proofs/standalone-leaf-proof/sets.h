// sets.h: written by sets.py. Compile with -DSET_name.
#if defined(SET_main)
#define NAME "main"
#define SHAPE {16, 0, 0}
#define CHAIN 0
#define LAMBDA 132
#define NL 6
#define NU 6
#define L 16
#define D 8
#define K1 24
#define K2 9
#define NR 113
#define N0 3
#define TH 14
#define NQ 16
#define PT 249
#define S0 3
#define KTAIL 0x87
#define TAPS {35}
#define THR_OPEN 343786531564295ull
#define SIBCAP 171
#elif defined(SET_fast)
#define NAME "fast"
#define SHAPE {16, 0, 0}
#define CHAIN 0
#define LAMBDA 132
#define NL 8
#define NU 6
#define L 16
#define D 8
#define K1 24
#define K2 7
#define NR 112
#define N0 1
#define TH 15
#define NQ 17
#define PT 191
#define S0 3
#define KTAIL 0x87
#define TAPS {9}
#define THR_OPEN 848662617599601ull
#define SIBCAP 170
#elif defined(SET_short)
#define NAME "short"
#define SHAPE {16, 0, 0}
#define CHAIN 0
#define LAMBDA 132
#define NL 6
#define NU 6
#define L 18
#define D 7
#define K1 28
#define K2 7
#define NR 111
#define N0 1
#define TH 17
#define NQ 13
#define PT 233
#define S0 3
#define KTAIL 0x200001
#define TAPS {9, 4, 1}
#define THR_OPEN 47477214214254ull
#define SIBCAP 161
#elif defined(SET_main128)
#define NAME "main128"
#define SHAPE {16, 0, 0}
#define CHAIN 0
#define LAMBDA 128
#define NL 6
#define NU 6
#define L 16
#define D 8
#define K1 24
#define K2 8
#define NR 126
#define N0 3
#define TH 14
#define NQ 15
#define PT 227
#define S0 3
#define KTAIL 0x87
#define TAPS {10, 9, 4}
#define THR_OPEN 199586030092216ull
#define SIBCAP 162
#elif defined(SET_fast128)
#define NAME "fast128"
#define SHAPE {16, 0, 0}
#define CHAIN 0
#define LAMBDA 128
#define NL 8
#define NU 6
#define L 16
#define D 8
#define K1 24
#define K2 7
#define NR 112
#define N0 1
#define TH 15
#define NQ 16
#define PT 195
#define S0 3
#define KTAIL 0x87
#define TAPS {8, 3, 2}
#define THR_OPEN 371397346009441ull
#define SIBCAP 162
#elif defined(SET_short128)
#define NAME "short128"
#define SHAPE {16, 0, 0}
#define CHAIN 0
#define LAMBDA 128
#define NL 6
#define NU 6
#define L 17
#define D 7
#define K1 21
#define K2 10
#define NR 109
#define N0 1
#define TH 17
#define NQ 13
#define PT 259
#define S0 3
#define KTAIL 0x101
#define TAPS {10, 6, 2}
#define THR_OPEN 322230283268377ull
#define SIBCAP 161
#elif defined(SET_preimage)
#define NAME "preimage"
#define SHAPE {16, 1, 0}
#define CHAIN 0
#define LAMBDA 132
#define NL 6
#define NU 6
#define L 16
#define D 8
#define K1 24
#define K2 9
#define NR 114
#define N0 3
#define TH 14
#define NQ 16
#define PT 249
#define S0 3
#define KTAIL 0x87
#define TAPS {35}
#define THR_OPEN 343786531564295ull
#define SIBCAP 171
#elif defined(SET_deep)
#define NAME "deep"
#define SHAPE {20, 0, 0}
#define CHAIN 0
#define LAMBDA 132
#define NL 6
#define NU 6
#define L 16
#define D 8
#define K1 24
#define K2 9
#define NR 127
#define N0 3
#define TH 14
#define NQ 16
#define PT 249
#define S0 3
#define KTAIL 0x87
#define TAPS {35}
#define THR_OPEN 343786531564295ull
#define SIBCAP 171
#elif defined(SET_exclusion)
#define NAME "exclusion"
#define SHAPE {16, 0, 1}
#define CHAIN 0
#define LAMBDA 132
#define NL 12
#define NU 9
#define L 16
#define D 8
#define K1 40
#define K2 10
#define NR 174
#define N0 1
#define TH 16
#define NQ 17
#define PT 411
#define S0 3
#define KTAIL 0x87
#define TAPS {12, 10, 3}
#define THR_OPEN 283269378071123ull
#define SIBCAP 187
#elif defined(SET_exclusion128)
#define NAME "exclusion128"
#define SHAPE {16, 0, 1}
#define CHAIN 0
#define LAMBDA 128
#define NL 12
#define NU 9
#define L 20
#define D 6
#define K1 30
#define K2 15
#define NR 122
#define N0 3
#define TH 15
#define NQ 16
#define PT 377
#define S0 2
#define KTAIL 0x1b
#define TAPS {41}
#define THR_OPEN 1406259908937045ull
#define SIBCAP 187
#elif defined(SET_chain)
#define NAME "chain"
#define SHAPE {0, 0, 0}
#define CHAIN 873
#define LAMBDA 132
#define NL 12
#define NU 10
#define L 18
#define D 7
#define K1 49
#define K2 13
#define NR 232
#define N0 1
#define TH 16
#define NQ 18
#define PT 529
#define S0 3
#define KTAIL 0x200001
#define TAPS {42}
#define THR_OPEN 34306144151537ull
#define SIBCAP 197
#endif
