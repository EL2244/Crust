// program.h: format of a row program. K=GF(2^128), x^128=0x87. A slot is one call of p; lane id=(slot*25+l)*2+isOut, NOL none. Input bytes: pw_pub | T (pw_big) | x, 320 B | body with its restored part
#pragma once
#include <vector>
#include <stdint.h>
#include <stdio.h>
typedef unsigned __int128 K;enum:uint32_t{NOL=~0u};
// phase 1, in order. t0: d=(input bytes [a,a+c), zero-extended)^lane b; t1: d=c^lane a^lane b; t2: Out(slot d)=p(In); t3: if bit c of the input bytes at a: swap 8 In lanes from d with 8 from b
struct HOp{uint32_t t,d,a,b;uint64_t c;};
// phase 2, wire i in order. t0 view: mp[map]((ln0^ln1)|(ln2^ln3)<<64), map 0 = identity; t1 sum: kc[k]+sum X[x0..x0+nx)+sum kc[L.c]*L.w+sum P.u*P.v; t2: public word k; t3: mp[map](R[k & 63] of T[k >> 6]); t4: message weight k (pw_msgw); t5: W[k & 7] of T[k >> 3]
struct Wire{uint32_t t,map,k,ln[4],x0,nx,l0,nl,p0,np;};
struct LT{uint32_t w,c;};struct PT{uint32_t u,v;};struct Fx{uint32_t ln[6],pad[2];K c;};// lane row: (ln0^ln1^ln4)|(ln2^ln3^ln5)<<64 = c; true by construction of phase 1
struct Prog{uint32_t ncall,npub,rec,beta;std::vector<HOp>h;std::vector<Wire>w;std::vector<uint32_t>X,az;std::vector<LT>L;std::vector<PT>P;std::vector<K>kc,mp;std::vector<Fx>fx;// az: wires asserted 0, but the first 2 TQ and the last, joined in one row: sum nu_q az[q] + sum nu_(64+q) az[TQ+q] = last; kc[0]=0; mp 128 images a map
 template<class T>static void io(FILE*f,std::vector<T>&v,int wr){uint64_t n=v.size();if(wr)fwrite(&n,8,1,f);else fread(&n,8,1,f),v.resize(n);if(wr)fwrite(v.data(),sizeof(T),n,f);else fread(v.data(),sizeof(T),n,f);}
 void file(const char*p,int wr){FILE*f=fopen(p,wr?"wb":"rb");if(wr)fwrite(&ncall,16,1,f);else fread(&ncall,16,1,f);io(f,h,wr);io(f,w,wr);io(f,X,wr);io(f,az,wr);io(f,L,wr);io(f,P,wr);io(f,kc,wr);io(f,mp,wr);io(f,fx,wr);fclose(f);}};
