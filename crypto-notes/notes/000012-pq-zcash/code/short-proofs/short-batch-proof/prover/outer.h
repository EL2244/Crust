// Interfaces of the outer proof: pl_ plain layers, pp_ outer commitment, ob_ outer table, pc_ inner commitment.
// HR is the number of Keccak rounds in the hash h: 12 for TurboSHAKE256, 24 for SHAKE256.
#ifndef DG
#define DG 8
#endif
#ifndef DOFF
#define DOFF 0
#endif
enum{D_L0=0x21+DOFF,D_ND,D_MSG,D_L1,D_TOP};
#define PADW(D) ((u64)(D)|(HR==24?0x1F00:0))
#define PADN (PADW(D_ND)|1ULL<<63)
void pl_init(int,int); void pl_prove(Tr*,const V*,F*,F*,F*); int pl_verify(Tr*,F*,F*,F*); void pl_fold(const V*,const F*,F*); void pl_out(const V*,V*);
void pp_init(int,int,const u32*); void pp_commit(Tr*,const V*); int pp_vcommit(Tr*); void pp_open(Tr*,const V*,const F*,const F*,const F*,const F*,F); int pp_verify(Tr*,const F*,const F*,const F*,const F*,F);
void ob_init(int,int,int,int); void ob_reset(int); void ob_hash(const u64*,int,int,u64*,int); int ob_msg(const u64*,int,int,u64*); void ob_pub(int,const u64*); int ob_hide(Tr*,const void*,int); int ob_last(int);
int ob_node(const u64*,const u64*,int,int,u64*); void ob_link(int,int,int); void ob_term(int,int,const F*,int); void ob_leaf(int,F); void ob_prof(const F*); void ob_close(F); void ob_prove(Tr*); int ob_verify(Tr*);
void pc_mkm(V*,const F*,int); void pc_lin17(const V*,const V*,V*);
void pc_open(Tr*,const V*,const Wt*,const Wt*,F*,F*,F*,F*); int pc_verify(Tr*,const Wt*,const Wt*,F*,F*,F,F);
extern F sb_U[2][1600],sb_S[2][1600],sb_v[2];
static inline int ev_(const char*s,int d){char*e=getenv(s);return e?atoi(e):d;}
#ifndef OLJ
#define OLJ 13
#endif
#define OLK ev_("OLK",10)
#define ONS ev_("ONS",4)
#define ONN ev_("ONN",3)
#define L3K 6
#define L3S 4
#define L3N 3
