// folds.h: a fold as a form in six vectors of the parent's challenges (ML), and its gradients for the switch rounds
#pragma once
#include "world.h"
#include "algebra.h"
#ifndef FORMAL
typedef bool Bit; static Bit position_bit(const Values&v,int e){return v.position>>e&1;}
#define IF(bit,x) ((bit)?(x):K0)
#endif
enum{VECTORS=6,SW=SLOTS+1+PATH}; // sw = native values, omega, bits of the position
// x1 = 1 | UF | scalars, x2 = 1 | wb, x3 = 1 | wa | uz | lq, x4 = powers of t, x5, x6 = Lagrange values on the two sides of the node's grid
static std::vector<int> SCALARS; static int LENGTH[VECTORS],WB_USED[64];
static void folds_init(){auto range=[](int a,int n){for(int i=0;i<n;i++)SCALARS.push_back(a+i);}; range(sUJ,52); range(sLP,1); range(sLW,25); range(sLA+40,4); range(sLX,4); range(sLT,1);
 int G=NODE->G,n=0; for(int j=0;j<G;j++)WB_USED[n++]=j<32?j:j+26; for(int l=32;l<58;l++)WB_USED[n++]=l; int L[VECTORS]={129+(int)SCALARS.size(),1+n,193,NODE->ms,NODE->m2,64}; memcpy(LENGTH,L,sizeof L);}
static Vec vector_of(const FoldPoint&p,int k){Vec x(LENGTH[k]+64); const C2&c=p.coins; x[0]=K1;
 if(k==0){kv2aos(c.UF,&x[1]); kv2aos(c.UF+1,&x[65]); for(size_t i=0;i<SCALARS.size();i++)x[129+i]=SC(&c,SCALARS[i]);}
 if(k==1){K w[64]; kv2aos(&c.wb,w); for(int i=1;i<LENGTH[1];i++)x[i]=w[WB_USED[i-1]];}
 if(k==2)kv2aos(&c.wa,&x[1]),kv2aos(&c.uz,&x[65]),kv2aos(&c.lq,&x[129]);
 if(k==3)return powers(p.t,LENGTH[3]); if(k==4){x.resize(192); for(int h=0;h<3;h++)kv2aos(p.lb+h,&x[64*h]);} if(k==5)kv2aos(&p.la,&x[0]); x.resize(LENGTH[k]); return x;}
static void set_vector(FoldPoint&p,int k,const Vec&x){C2&c=p.coins;   // entry 0 of the first three is taken as 1, and x4 as the powers of its entry 1
 if(k==0){c.UF[0]=planes(&x[1]); c.UF[1]=planes(&x[65]); for(size_t i=0;i<SCALARS.size();i++)SC(&c,SCALARS[i])=x[129+i];}
 if(k==1){K w[64]={}; for(int i=1;i<LENGTH[1];i++)w[WB_USED[i-1]]=x[i]; c.wb=planes(w);}
 if(k==2)c.wa=planes(&x[1]),c.uz=planes(&x[65]),c.lq=planes(&x[129]);
 if(k==3)p.t=x[1]; if(k==4)for(int h=0;h<3;h++)p.lb[h]=planes(&x[0]+64*h,std::max(0,LENGTH[4]-64*h)); if(k==5)p.la=planes(&x[0]);}
static Vec vector_at(int k,K s){return k<4?powers(s,LENGTH[k]):lagrange(s,LENGTH[k]);}
// the value at s of the polynomial that x makes: reversed coefficients, or values on the grid
static K tilde(int k,const Vec&x,K s){Vec p=vector_at(k,s); if(k<4)std::reverse(p.begin(),p.end()); return dot(&x[0],&p[0],LENGTH[k]);}

// A child of the tree, with its weight and the batch of its parent
struct Child{K theta; int parent; const LRec*content; int batch; Values values;};
static const Rec*record(const Child&c,const Records&r){if(c.content)return c.content; static Nd n; n=r.batch[c.batch]; place_values(&n,c.values); return &n;}
// novel basis to powers, for 256 coefficients
static void to_powers(K*a,int m){for(int b=1;b<m;b++){int h=1<<b; for(K*p=a;p<a+(1<<m);p+=2*h)for(int e=0;e<h;e++)for(int j=0;j<b;j++)if((j&b)==j)p[(1<<j)+e]=kx(p[(1<<j)+e],p[h+e]);}}
// The gradient in vector k at p, from the validator's fold alone: one fold for each entry. The reference for the fast prover.
static Vec slow_gradient(FoldPoint p,int k,const std::vector<Child>&children,int parent,const Records&r){int L=LENGTH[k]; Vec g(256);
 auto at=[&](const Vec&x){set_vector(p,k,x); fold_at(&p); K s=K0; for(auto&c:children)if(c.parent==parent)s=kx(s,sm(c.theta,fold(&p,record(c,r)))); return s;};
 if(k==3){for(int i=0;i<256;i++)g[i]=at({K1,kfromb(WB[i])}); knb(&g[0],8,0,1); to_powers(&g[0],8);}
 else for(int u=0;u<L;u++){Vec e(L); e[u]=K1; g[u]=at(e); if(k<3&&u)g[u]=kx(g[u],g[0]);} g.resize(L); return g;}

// What V computes at the final point: a fold for each content and batch, and the form in sw
struct FinalFolds{Vec content,batch; K sw[SW];};
static void final_folds(const FoldPoint&p,const Records&r,FinalFolds&f){fold_at(&p); f.content.clear(); f.batch.clear(); for(auto&c:r.content)f.content.push_back(fold(&p,&c)); for(auto&b:r.batch)f.batch.push_back(fold(&p,&b));
 static Nd n; for(int i=0;i<SW;i++){Values v={}; if(i<SLOTS)v.nv[i]=K1; else if(i==SLOTS)v.omega=K1; else v.position=1<<(i-SLOTS-1); n=r.batch[0]; place_values(&n,v); f.sw[i]=kx(fold(&p,&n),f.batch[0]);}}
static K sw_form(const K*sw,const Values&v){K s=sm(sw[SLOTS],v.omega); for(int c=0;c<SLOTS;c++)s=kx(s,sm(sw[c],v.nv[c])); for(int e=0;e<PATH;e++)s=kx(s,kand(v.position>>e&1,sw[SLOTS+1+e])); return s;}
