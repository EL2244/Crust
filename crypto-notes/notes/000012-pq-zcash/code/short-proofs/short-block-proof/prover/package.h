// A package in row form (Section B.2): what the front ends read. Addresses are bytes: ABS 136 c + b in the absorbed
// words, OUT and IN 200 c + b.
#ifndef NTY
#define NTY 3 // proofs in a package
#endif
enum { ABS = 0, OUT_, IN_ };
typedef struct {
    int src, at, stride, n, len, e, es;
    const __m128i *tab;
    int add;
} Run; // view e + es i gets tab[k] times bit k of the len bytes at at + stride i; if len < 0, tab[h] times element h of
       // -len bytes. add: to what an earlier run gave
typedef struct {
    int sa, a, sb, b, len, rec;
    uint8_t c[16];
} Fix; // bytes at a, plus bytes at b if b >= 0, equal c, or the record's bytes at rec if rec >= 0
typedef struct {
    int calls, nrec, nbody, ncoin[NTY], ng[NTY], ne[NTY], nfix, lk_in, lk_out, cp;
    const uint8_t *chained;
    const Fix *fix;
    uint8_t id[32];
} Package;
typedef struct {
    int index, cells;
    uint8_t start[64], end[64], name[32], version[64];
} Place; // the cell's place in its version, the constant links, G(rec), what the cells of a version share
#ifdef __cplusplus
extern "C" {
#endif
const Package *pk_init(int set, const uint8_t *table /* and what else names it */, const __m128i *images,
                       const __m128i *inverse); // the wallet proofs' field in K: images of its basis, and back
void *pk_new(void);
int pk_derive(void *, const uint8_t *rec, Place *, int prover); // the wallet challenges; 0 if a test on them fails
int pk_check(void *, const uint8_t *body, uint64_t *in); // Check and the ties T1, T2; fills the calls; 0 if all pass
void pk_coins(int k, const __m128i *);
extern int pk_drop;
extern const uint8_t
    *pk_keys; // tests. drop: 1 the identities at columns, 2 (V0), 4 paths. keys: other ports for the key proofs
void pk_products(int k, void *, const uint8_t *abs, __m128i *om, __m128i *a, __m128i *b);
int pk_views(int k, const __m128i *eg, Run *);
// <W,views> = s0 L + s1 sum eg (om ? om_g : 1) A_g + s2 sum eg B_g, where the constraints say L = sum om_g A_g B_g. The
// last view is the constant 1. Entries that no run names are left as they are, and count as zero. om: the om_g
void pk_weights(int k, void *, __m128i s0, __m128i s1, __m128i s2, int use_om, __m128i *W);
void pk_omega(int k, void *, __m128i *om);
// <W, ee> for ee = eq(rho, .) on the entries of type k, which start at a multiple of 1,024 (the first type) or 128
void pk_point(int k, const __m128i *rho, const __m128i *ee);
__m128i pk_fold(int k, void *, __m128i s0, __m128i s1, __m128i s2, int use_om);
void pk_body(const uint8_t *abs, void *, uint8_t *body); // the body that the absorbed words spell
#ifdef __cplusplus
}
#endif
