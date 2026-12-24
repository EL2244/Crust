// table.h: the cap's committed oracle. It is the group proof's commitment and random-modulus test
// (shared/group-proof/commit.h, modulus.h), opened at 44 columns, with 11 masked entries in a row.
//
// A group is 64 bit rows, stored as 26 lanes of 8 vectors: byte z of vector o of lane l holds entry 64 l + z of rows 8 o .. 8 o + 7.
// Field elements are 16 bytes in the tower basis, and "planes" are 16 vectors holding 64 elements byte by byte.
// A coin is the 128-byte last call of an oracle query.
#pragma once
#include <stddef.h>
#include <stdint.h>
enum{ROW=1624,OPENED=44,MASKED=11,RESIDUE=640,RESPONSE=7008,WIDE_MASKS=17};
struct TableSizes{int groups; size_t column,opening; int column_calls;}; // committed groups; bytes of a column and of the whole opening
void table_init(TableSizes*);
// Lane 25 of a committed row: entries 0-10 are masks, 12-51 do not exist, 11 and 52-63 are free for the circuit.
// entries: a row of 26 lanes of planes to its ROW entries in committed order, and back
void table_entries(const void*lanes,void*entries); void table_lanes(const void*entries,void*lanes);
// Groups 0 and 1 are the bit rows of the wide cell, group 2 + g is group g of the grid, and one zero group follows.
// masks: the 17 wide rows N, Q^0, Q^{i,e} as lanes. Writes the 64 subroots.
void table_commit(void*groups,const void*masks,const uint64_t*tape,uint8_t*subroots);
int table_plain(int late,const uint64_t*coin);                 // the prover's test on the sample (0) or on the late challenges (1)
int table_residue(const uint64_t*coin,uint8_t*residue);        // RESIDUE elements; 0 if all is well
// The row at cell (a, i, n) has weight la[a] lb[i] lc[n]; wide: weight of the wide cell; mask: weight of N; r: the sumcheck's point
struct TablePoint{const void*la,*lb,*lc,*wide,*mask,*r;};
int table_response(const uint64_t*coin,const TablePoint*,uint8_t*response); // RESPONSE symbols of 16 bits
void table_open(const uint64_t*coin,uint8_t*opening);
// The verifier. subroots: out. Returns 0, or bits: 1 a challenge is refused, 2 the value read from the response, 4 a column
int table_check(const uint64_t*sample,const uint64_t*late,const uint64_t*points,const TablePoint*,const uint8_t*residue,const void*v,const void*v0,int n0,
                const uint8_t*response,const uint8_t*opening,uint8_t*subroots);
// The verifier's weights alone. At point q the test is: response(x) = sum of column[q][i] x symbol i + sum of residue[q][j] x (symbol j of the residue's elements)(x)
struct TableWeights{uint8_t theta[16],xi[16]; uint32_t point[OPENED]; uint16_t residue[OPENED][8],column[OPENED][2048];};
int table_weights(const uint64_t*sample,const uint64_t*late,const uint64_t*points,const TablePoint*,TableWeights*);
void table_positions(int*data,int*weight);                     // for each committed polynomial: the group that it packs, and the group whose weights it takes
int table_coins(const uint64_t*late);                          // 1 if the late challenges are in range
