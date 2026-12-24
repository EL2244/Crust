#include "hash.h"
void b3hash(void*out,int ol,const void*key,const void*in,int len){b3x(out,ol,key?key:IV,key?16:0,in,len);}
void fs_q(u8*st,const void*in,int len,void*coins,int n){static u8 AL o[8192];b3x(o,32+16*n,IV,0,in,len);memcpy(st,o,32);memcpy(coins,o+32,16*n);}
void fs_kept(u8*st,const void*m,int len,void*coins,int n){u8 AL b[128];memcpy(b,st,32);memcpy(b+32,m,len);
#ifdef ZKT
memset(b+32,0,len);
#endif
fs_q(st,b,32+len,coins,n);}
void fs_long(u8*st,const void*m,int ne,int dom,void*coins,int n){u8 d[32];hlong(m,ne,dom,d);fs_kept(st,d,32,coins,n);}
