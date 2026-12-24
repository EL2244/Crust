// The front ends, on packages in row form: with cuts (Section A.2) and without (Section B.2)
#include "package.h"
extern const Package*pk; extern int fr_n,fr_real; extern V*fr_in,*fr_out; extern double fr_tm[12]; extern size_t fr_sz[4];
void fr_init(int set,const u8*table,int LN,int cuts,int prover);
int fr_admit(int slot,const u8*rec,const u8*body);  // Check; fills the slot whatever it says
void fr_seal(int real);                             // slots from real on repeat slot 0; writes the copies of links and the outputs
size_t fr_prove(const u8*fresh,u8*pf,size_t cap);
size_t fr_cut(const u8*live,u8*out);                // what stands in for the slots that are not live
int fr_verify(int real,const u8*live,const u8*const*rec,const u8*cut,size_t ncut,u8*pf,size_t len); // 1, or a negative code
void fr_words(int group,u8*abs,u8*out);             // the absorbed words and outputs of eight slots
void*fr_handle(int slot);
// tests. small: a round of the slot-local proof draws from 2^small values; aim[2i], aim[2i+1]: the values that slot i bets on; lucky[i]: it won
// drop: 1 the slots are summed before a is absorbed; left out are 2 the ranges of versions, 4 links, 8 the check after the sum over slots,
// 16 the check of end number mend, 32 the check of the products, 64 the root of a, 128 what a version's cells share. skip: fixed constraints left out
// lie: a message is changed. mend: that end is chosen to pass the check after the sum. For slot 0, shift 1 notes the error of the first claim and 2 moves it
// to the products, and swap puts a weight that fits in place of the absorbed one
extern int fr_small,fr_drop,fr_false,fr_helper,fr_lie,fr_mend,fr_shift,fr_swap,(*fr_skip)(const Fix*); extern u32*fr_aim; extern u8*fr_lucky;
