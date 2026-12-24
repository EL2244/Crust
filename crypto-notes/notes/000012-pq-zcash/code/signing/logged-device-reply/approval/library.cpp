// Approval library: set (32,5,29,16,23,3; 4 quarters, cap 129, bound 255), 60-byte digests. The wire here leaves out pc: 21,760 bytes.
#include "short_proof.h"
#define EX_ extern "C" __attribute__((visibility("default")))
static Rel*R;static PX P(32,5,29,23,129,255);static CX*C;
EX_ void ap_init(const u8*pid,const u8*hm){if(!R)init(),R=new Rel(relAes(3,7,2112));P.init(*R,pid,hm);if(!C)C=new CX(P);}
EX_ void ap_ty(u8*o){memcpy(o,P.ty,32);}
EX_ void ap_gen(const u8*seed,const u8*pid,const u8*name,u8*z,u8*tn){In i;gen(seed,pid,name,i);memcpy(z,i.z,32);memcpy(tn,i.tn,32);}
EX_ int ap_derive(const u8*m,u32 g,const u8*stub){if(g>>12)return 1;RX r;DeriveX(P,m,g,stub,r);return 0;}
EX_ long ap_prove(const u8*tn,const u8*aux,const u8*z,const u8*k,const u8*m,u32 g,u8*stub,u8*wire){if(g>>12)return 0;In i={};memcpy(i.tn,tn,32);memcpy(i.z,z,32);memcpy(i.k,k,32);memcpy(i.m,m,32);memcpy(i.aux,aux,96);i.g=g;Bytes s,b;C->prove(i,s,b);memcpy(stub,&s[0],180);memcpy(wire,&b[0],32);memcpy(wire+32,&b[144],b.size()-144);return b.size()-112;}
static int chk(const u8*m,u32 g,const u8*stub,const u8*pc,const u8*w,size_t n,Bd*B){if(n+112!=P.len||g>>12)return 1;RX r;DeriveX(P,m,g,stub,r);Bytes b(w,w+32);b.insert(b.end(),pc,pc+112);b.insert(b.end(),w+32,w+n);return!(*C)(r,b,B);}
EX_ int ap_check(const u8*m,u32 g,const u8*stub,const u8*pc,const u8*w,size_t n){return chk(m,g,stub,pc,w,n,0);}
// record only, L in tower bytes; w^(p,s,j)(v~_u) = da[s][j] phi^-j(zk[s][u]); draws = 256 on the fixed draw
struct ap_co{u8 w0[137][16][16],de[3][24][16],c0[16],rho[3][7][16],ze[31][16],la[29][16],zk[3][2112][16],da[3][16][16],lk[32];u16 Ga[175],J[29],nc,draws;};
EX_ int ap_coef(const u8*m,u32 g,const u8*stub,ap_co*o){if(g>>12)return 1;RX r;DeriveX(P,m,g,stub,r);static Px T[3];static L w[16*R4];L de[72],t[16];ptx(P,r,T);l2s(C->wts(r,T,0,w,de),o->c0);F(i,16*RU)l2s(w[i%16*R4+i/16],o->w0[i/16][i%16]);F(i,72)l2s(de[i],o->de[i/24][i%24]);F(i,21)l2s(T[i/7].rho[i%7],o->rho[i/7][i%7]);
 memcpy(o->ze,&r.co[1][432],496);memcpy(o->la,&r.co[2][0],464);F(s,3){F(a,132){lagx(T[s],T[s].h[a],a,t);F(j,16)l2s(t[j],o->zk[s][16*a+j]);}F(j,16)l2s(de[24*s+8+j]*EMB[sfr(SD2[j%8],16-j)],o->da[s][j]);}memcpy(o->lk,r.lk,32);memcpy(o->Ga,&r.co[0][0],350);F(i,29)o->J[i]=r.J[i];o->nc=r.nc;o->draws=r.dr;return 0;}
// the body's strings; 0 iff the wire is accepted
struct ap_bd{u8 lf[29][384],nd[29][5][128],top[32][64],m2[6304],m3[976];};
EX_ int ap_expand(const u8*m,u32 g,const u8*stub,const u8*pc,const u8*w,size_t n,ap_bd*o){Bd B;if(chk(m,g,stub,pc,w,n,&B))return 1;u8*p=*o->lf;for(Bytes*q:{&B.lf,&B.nd,&B.top,&B.m2,&B.m3})memcpy(p,&(*q)[0],q->size()),p+=q->size();return 0;}
