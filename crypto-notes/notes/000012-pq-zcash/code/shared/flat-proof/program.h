// program format. K=GF(2^128), x^128=0x87. lane id=(slot*25+l)*2+isOut, NOL none. slots<ncall are p-calls; hint h = In lanes 2(h%12),+1 of slot ncall+h/12
#pragma once
#include <vector>
#include <stdint.h>
#include <stdio.h>
typedef unsigned __int128 K;enum:uint32_t{NOL=~0u};
// phase 1, in order. t0: d=(bytes [a,a+(c&15)) of the record x|proof, zero-extended)^lane b; t1: d=c^lane a^lane b; t2: Out(slot d)=p(In); t3: if bit c of lane a: swap 4 In lanes from d with 4 from b; t4: admit iff lane a == bytes [b,b+8) of the record; t5: d=c^((lane a>>(b&63))&(2^(b>>8)-1))
struct HOp{uint32_t t,d,a,b;uint64_t c;};
// phase 2, wire i in order. t0 view: mp[map]((ln0^ln1)|(ln2^ln3)<<64), map 0 = identity; t1 sum: kc[k]+sum X[x0..x0+nx)+sum kc[L.c]*L.w+sum P.u*P.v; t2 pub: word k of x (low lane);
// t3 hint: writes lanes ln0, ln2 := wire src (op 0) or its inverse (op 1), which is its value. dep 0.
struct Wire{uint8_t t,dep,op,ev;uint32_t map,k,src,ln[4],x0,nx,l0,nl,p0,np;};
struct LT{uint32_t w,c;};struct PT{uint32_t u,v;};struct Fx{uint32_t ln[6],z[2];K c;};// fixed row: identity view = c; true by construction of phase 1
// -DPROG_EMAP: the header has a sixth word, emap; a hint then writes map k of its result, its value is the view of its lanes, and op 2 gives the coordinates of src in the basis mp[emap][j%16]*X[x0+j/16], j<128
#ifdef PROG_EMAP
#define PROG_HEAD 24
#else
#define PROG_HEAD 20
#endif
struct Prog{uint32_t ncall,nhint,npub,rec,D,emap;std::vector<HOp>h;std::vector<Wire>w;std::vector<uint32_t>X,az;std::vector<LT>L;std::vector<PT>P;std::vector<K>kc,mp;std::vector<Fx>fx;// az: wires asserted 0; kc[0]=0; mp 128 images a map
 template<class T>static void io(FILE*f,std::vector<T>&v,int wr){uint64_t n=v.size();if(wr)fwrite(&n,8,1,f);else fread(&n,8,1,f),v.resize(n);if(wr)fwrite(v.data(),sizeof(T),n,f);else fread(v.data(),sizeof(T),n,f);}
 void file(const char*p,int wr){file(fopen(p,wr?"wb":"rb"),wr);}
 void file(FILE*f,int wr){if(wr)fwrite(&ncall,PROG_HEAD,1,f);else fread(&ncall,PROG_HEAD,1,f);io(f,h,wr);io(f,w,wr);io(f,X,wr);io(f,az,wr);io(f,L,wr);io(f,P,wr);io(f,kc,wr);io(f,mp,wr);io(f,fx,wr);fclose(f);}};
