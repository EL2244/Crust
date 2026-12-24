// The back end of the short block proof: commitment, keel, layers, opening and outer proof. Include after params.h and outer.h.
// l keel levels (0: no keel), J rows of a fingerprint, grinding g at positions, b after roots, bh after hidden words;
// level i has rate 2^-lr[i], t[i] positions and cp[i] subroots in its tag tree (level 1 takes its rate and subroots from the opening).
// The outer table has 2^lay[0] calls in blocks of 2^lay[1], of which lay[2] hold sponge calls and lay[3] nodes.
typedef struct{int l,J,g,b,bh,lr[9],t[9],cp[9],lay[4];}Shape;
extern Shape ks;
void kb_init(int LN);                 // 2^LN slots; ks is set first
void kb_header(Tr*);                  // resets the outer table and absorbs all parameters
void kb_commit(Tr*,const V*IN);       // the root of level 0; the caller then makes the first query
void kb_keel(Tr*,const V*IN);         // steps 1 to 3 of the keel
int kb_finish(Tr*,const V*IN,const F*rcl,F*Sin,F*Sout,F*Uin,F*Uout,F v); // calls, layers, opening with step 4, outer proof
extern size_t kb_sz[8]; extern double kb_tm[8]; extern int kb_calls,kb_why;
// for the reader and the tests
extern long kl_k[9],kl_N[9]; extern u8 kl_id[9][32]; extern u32 kl_u[9][8][34]; extern int kl_word;
extern void(*kl_log)(int level,u32 y,const u64*s); extern int(*kl_skip)(int level,u32 y); extern void(*kl_hook)(int step,void*);
extern int kl_drop; // left out: 1 tags, 2 the check of the last word, 4 symbols of level 1 against leaves, 8 other symbols in the tie, 16 the tie
u8 kl_tag(int level,u32 y,const u64*s); const V*ob_table(void); int ob_first(int id);
void ob_kprof(const F*),ob_kleaf(int,const F*),ob_tag(int,int),ob_join(int c,int d,int lane); extern int ob_bh;
enum{D_TAG=0x30,D_TAGTOP=0x38,D_WGT=0x40};
