// test scenery: a wallet of eight accounts, and bundles of four actions that pay one of them
#include "memo.c"
#include <stdio.h>
#include <stdlib.h>
static u64 ct;static void R(void*o,int n){ct++;O(tT,o,n,&ct,8);}
static W RW(void){W x;R(&x,32);return x;}
static W byte(int b){W x;memset(&x,b,32);return x;}
typedef struct{W e[ENTRY],ad,ovk,r,text[TEXT];u64 v;u32 p;Pair pairs[4];Address y;}Pay;
static void fresh(Wallet*w){for(int a=0;a<NA;a++)account(w->a+a,RW(),RW());wallet(w);}
static void seal(Pay*b){b->pairs[b->p].cm=commitment(&b->y,b->r,b->v,b->text,b->pairs[b->p].psi);entry(b->e,b->ovk,b->ad,&b->y,b->r,b->v,b->text,b->pairs[b->p].cm,b->p);}
static void pay(Pay*b,const Account*a){R(b,sizeof*b);b->ad=label(b->ad);b->v>>=14;b->p&=3;address(&b->y,a,index_of(RW()));seal(b);}
