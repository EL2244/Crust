// libap: the approval at S, lv, l, k, eta, s = 64, 4, 37, 32, 26, 4, no nonce, 60 B digests. wire = body less pc. Y48: byte 47 is 0.
#include "fast_check.h"
#define EX_ extern "C" __attribute__((visibility("default")))
enum{LL=37,ET=26,LF=334+2*ET,M2=(2*ET*(32+LL)+15&~15)+2416,M3=16*(64+LL)};static Rel*R;static PQ P{64,4,LL,5,ET,4,60};static CK*C;
EX_ void ap_init(const u8*pid,const u8*hm){if(!R)init(),R=new Rel(relAes(3,7,2112));P.init(*R,pid,hm);if(!C)C=new CK(P);}
EX_ void ap_ty(u8*o){memcpy(o,P.ty,32);}
EX_ void ap_gen(const u8*seed,const u8*pid,const u8*name,u8*z,u8*tn){In i;gen(seed,pid,name,i);memcpy(z,i.z,32);memcpy(tn,i.tn,32);}
static void blks(const u8*key,int zk,int st,int n,u8*o){u8 s[64]={};memcpy(s+32*zk,key,32);Bytes v(R->nw+1);R->wit(s,s,&v[0],0);v[R->nw]=1;F(j,n)F(i,16)o[16*j+i]=ev(R->lin[16*(st*j+!zk)+i],&v[0]);}
EX_ void ap_vk(const u8*z,u8*Y){blks(z,0,1,3,Y);}
EX_ void ap_lk(const u8*k,const u8*Y,u8*pc){blks(k,1,4,7,pc);F(j,7){L x=s2l(pc+16*j);F(i,3)x+=P.mu[i+j]*s2l(Y+16*i);l2s(x,pc+16*j);}}
EX_ long ap_prove(const u8*tn,const u8*aux,const u8*z,const u8*k,const u8*m,u32 g,u8*stub,u8*wire){if(g>>12)return 0;In i={};memcpy(i.tn,tn,32);memcpy(i.z,z,32);memcpy(i.k,k,32);memcpy(i.m,m,32);memcpy(i.aux,aux,96);i.g=g;Bytes s,b;if(!Prove(P,i,s,b))return 0;memcpy(stub,&s[0],180);memcpy(wire,&b[0],32);memcpy(wire+32,&b[144],b.size()-144);return b.size()-112;}
EX_ int ap_derive(const u8*m,u32 g,const u8*stub){Rec r;return g>>12||!Derive(P,m,g,stub,r);}
EX_ int ap_check(const u8*m,u32 g,const u8*stub,const u8*pc,const u8*w,size_t n){Rec r;if(n+112!=P.len||g>>12||!Derive(P,m,g,stub,r))return 1;Bytes b(w,w+32);b.insert(b.end(),pc,pc+112);b.insert(b.end(),w+32,w+n);return!(*C)(r,b);}
// Coefficients of a record, L in tower bytes: w[r][c] cell weights of rows < 135 (Q rows summed over s), de[s][34], c0, rho[s][7], ze[12], xi; Ga[150 + eta]; J[l]; lk = last link
struct ap_co{u8 w[135][32][16],de[4][34][16],c0[16],rho[4][7][16],ze[13][16],lk[32];u16 Ga[150+ET],J[LL];};
EX_ int ap_coef(const u8*m,u32 g,const u8*stub,ap_co*o){Rec r;if(g>>12||!Derive(P,m,g,stub,r))return 1;auto T=pts2(P,r);Wt w;weights(P,r,T,0,w);F(i,68*32)l2s(w.w[i],o->w[i/32][i%32]);F(a,67)F(c,32){L x=L0;F(s,4)x+=w.qa[s*67+a]*w.qo[s*32+c];l2s(x,o->w[68+a][c]);}
 F(i,136)l2s(w.de[i],o->de[i/34][i%34]);l2s(w.c0,o->c0);F(i,28)l2s(T[i/7].rho[i%7],o->rho[i/7][i%7]);memcpy(o->ze,&r.co[1][16*38],208);memcpy(o->lk,r.lk,32);memcpy(o->Ga,&r.co[0][0],300+2*ET);auto J=posn(P,r);F(i,LL)o->J[i]=J[i];return 0;}
// the strings a wire omits in part: leaves (salt, 151 + eta symbols), 64 tops, m_2 (R, fill, parts, tail), m_3; 0 iff Check passes
struct ap_bd{u8 lf[LL][LF],top[64][64],m2[M2],m3[M3];};
EX_ int ap_expand(const u8*m,u32 g,const u8*stub,const u8*pc,const u8*w,size_t n,ap_bd*o){if(ap_check(m,g,stub,pc,w,n))return 1;F(i,LL)memcpy(o->lf[i],XB[3]+704*i,LF);memcpy(o->top,XB[2],4096);memcpy(o->m2,XB[0],M2);memcpy(o->m3,XB[1],M3);return 0;}
