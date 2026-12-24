// items.h: caps, heads and full items in a block proof. Field elements are 16 bytes in the tower basis.
#pragma once
#include "../table.h"
typedef struct{uint8_t b[16];} Word;
// What a cap's type fixes
struct CapForm{uint32_t bytes[16],groups,m3,np3,delta; int entry[1664];}; // lengths of the messages; the committed entry at each of the gates' entries, or -1
// All that V computes for a cap, from the statement, the stub and the folds. Step 0 hashes it whole.
struct CapRecord{uint8_t statement[32],digest[16][64]; Word target,product[2],sent[4096],port[2048], // the first sum: weights on E1 E2 and E3 E4, on the messages of rounds 3-11, on tg | ce
 x1[316],x2[156],x3[320],gate[256],entry[1664],psi[256]; TableWeights table;};
// kind 0: a full item; 1: a head; 2: a cap. hd: the group's statement, with V's root, anchor and bit for the anchor check. tables: of its closed epochs
struct Listed{int kind; const uint8_t*hd,*tables,*stub,*approval_stub,*body; size_t nb; const uint8_t*approval; size_t na; const uint8_t*head; size_t nh; const uint8_t*salt; const CapRecord*cap; const void*library; void*record;}; // kind 3: a node as a top, with its library's nd_tops
void items_init(const CapForm*,const uint8_t*tables,size_t n,const uint8_t*approval_type,const uint8_t*statement,const void*four,const void*one); // tables: of the group proof; four, one: nd_tops for the two nodes
void items_describe(),items_write(const char*dir);
long items_close(int n,const Listed*,int threads,int any,uint8_t*out,size_t room,long*sites); // -1: does not fit, -2: refused, -3: false (any: proved all the same)
int items_verify(int n,const Listed*,const uint8_t*proof,size_t len,int threads);
int item_fails(const Listed*); // the rows that fail on the calls of this body; for a cap, as the bits of its verifier's verdict. -1: a wrong length or record
long item_loose(const Listed*,long tries); // bits of the calls' inputs that can change alone
