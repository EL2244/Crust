// api.h: libnd. Types: 0 void, 1 group, 2 four-slot node, 3 one-slot node, 4 group + approval; + 4 a K step (nd_steps; a step moves no number, id or byte of the steps below). Needs a 256 MB stack (ulimit -s 262144)
#include <stddef.h>
typedef struct{const unsigned char*hd; void*tab; const unsigned char*stub,*as,*body; size_t nb; const unsigned char*ab; size_t na; const unsigned char*head; size_t nh;} jc; // tab must live as long as the handle; only its first HDS bytes are written
typedef struct{unsigned char ty,h,mark[4]; struct{unsigned char root[64],dep; unsigned short pl; unsigned nonce;}r[8]; unsigned char om[64]; struct{unsigned char ty; unsigned short sz; unsigned char name[32],nv[16];}s[4]; unsigned char name[32]; unsigned short sz;} jn; // h = live depth, sz = sum of weights, s[].sz = weight of the slot; r[] = the type's rounds in order
#ifdef __cplusplus
extern "C"{
#endif
extern int j_bad; /* out: 4 x node + slot of a refused child, or -1 */ void nd_steps(const unsigned*K,int n); /* before nd_init: the K steps of the branch, rising; default the K in the name; aborts if a liblf is missing. j_ns is read once, at nd_init, and enters the ids. nd_leaf is not Derive: sane, valid coins, M(x) wait for nd_node */
extern int j_any,j_pool,j_keep,j_ns; // j_any = 1 (tests): nd_merge goes on with false children. j_pool = 1: workers stay between batches; j_keep bounds the nodes whose tables a worker keeps. nd_merge tests Tie. j_ns = 6: nd_node ignores the low six bits of a nonce, takes the least that grinds, writes it back; set 0 for whole nonces
 void nd_timing(unsigned E,unsigned lag,unsigned life); // before nd_init; default 32768, 512, 4096 (they enter the leaf's ty)
void nd_init(const unsigned char*pid64,unsigned*no,unsigned char*gb,unsigned*caps/*weight, live depth, root depth*/);
int nd_type(int ty,unsigned*o/*slots, rounds, calls, j, longest body, 8 ground bits*/,unsigned char*id32);
void nd_type0(int ty,unsigned char*id32); /* the id with leaf and approval types read as 0; nd_init's pid has 64 B: pid, branch digest */
void*nd_leaf(const jc*); void*nd_node(jn*,void*const ch[4]); int nd_check(void*rec,const unsigned char*body,size_t n); void nd_free(void*);
void nd_nodes(int n,jn*,void*const ch[][4],void**out); // nd_node for n nodes, none a child of another: one pass over the tables of tops for eight
int nd_merge(int n/*<= 256*/,void*const ch[][4],const jc*c[][4],const unsigned char*const b[][4],const size_t nb[][4],jn*out/*ty (one for the batch) in*/,unsigned char*const body[],size_t*len,int threads);
#ifdef __cplusplus
}
#endif
