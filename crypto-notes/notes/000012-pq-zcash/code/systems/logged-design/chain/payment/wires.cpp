// wires.cpp: the library of the chain: wires in, wires out
#include "prover.cpp"
extern "C"{
#pragma GCC visibility push(default)
#ifndef TEST
// honest provers: the release build makes each statement from the core, rehashes the tables it folds and meets the header's nr
int rel_sheaf(int n,const u8*hd,const u8*tab,const u8*wit,const u8*ck,const u8*core,size_t nc,const u32*tm,u8*stub,u8*w,u64*ln){static u8*B=(u8*)big(8*BSZ+64); auto s=(const Stm*)hd; int e=pay_sheaf((u8*)s->pid,core,nc,s->pad>>12>>SD_,(u8*)s->rt,tab+HDS,s->e,tm[0],tm[1],tm[2],(u8*)s->nr,wit,ck,stub,B)||memcmp(hd,&BND,HDS); for(int j=0;j<n&&!e;j++)ln[j]=pay_wire(B+j*BSZ,w+j*BSZ,pay_wflag(hd+j*HDS)); return e;}
#else
void test_par(u64*o){u64 t[]={HDS,sizeof(Stm),sizeof(Wit),BSZ,SD_,C6,WD,KS}; memcpy(o,t,64);}
size_t test_tables(u8*o){std::vector<u32> t; size_t n=ser(t); if(o)memcpy(o,t.data(),n); return n;} // the bytes that the type's digest hashes
static u8*B_,*W_; static void ini(){if(!B_)B_=(u8*)big(BSZ+64),W_=(u8*)big(BSZ+64);}
// Check and Tie on a wire; gives pc and the head's wire
int test_check(const u8*hd,u8*tab,const u8*stub,const u8*w,size_t n,u8*pc,u8*hw,u64*hn){ini(); memcpy(tab,hd,HDS); int f=pay_wflag(tab); static size_t ln[64]; if(!ln[f])ln[f]=pay_wire(B_,W_,f); if(n!=ln[f])return -1; pay_wire(B_,(u8*)w,f+1); u8 h[4096]; if(!pay_head(tab,stub,B_,h))return 1; pay_pc(B_,pc); *hn=pay_hwire(h,hw,f); return 0;}
int test_open(const u8*hd,u8*tab,const u8*stub,const u8*w,size_t n){u8 h[4096]={},t[4096]; memcpy(tab,hd,HDS); int f=pay_wflag(tab); if(n!=pay_hwire(h,t,f))return -1; pay_hwire(h,(u8*)w,f+1); return pay_open(tab,stub,h);}
size_t test_head(const u8*hd,u8*tab,const u8*stub,const u8*w,u8*hw){ini(); memcpy(tab,hd,HDS); int f=pay_wflag(tab),e=oG-PCB; pay_wire(B_,(u8*)w,f+1); check((Stm*)tab,stub,B_); u8 h[4096]={}; memcpy(h,B_,e); memcpy(h+e,RT_,64); memcpy(h+e+64,B_+oN,4); memcpy(h+e+68,B_+oH,64*SD_); return pay_hwire(h,hw,f);} // tests: the head of any body
int test_derive(const u8*hd,u8*tab,const u8*stub){memcpy(tab,hd,HDS); return pay_derive(tab,stub);}
// one sheaf; any = 1: the honest prover on any witness (negative tests). Wires at w + j * BSZ
int test_sheaf(int n,const u8*hd,u8*tab,const u8*wit,const u8*ck,int any,u8*stub,u8*w,u64*ln){static u8*B=(u8*)big(8*BSZ+64); int e=0; if(!any)e=pay_sheaf(0,hd,0,((Stm*)hd)->pad>>12>>SD_,0,tab,0,0,0,0,0,wit,ck,stub,B); else if(n<2)memcpy(tab,hd,HDS),pay_prove(tab,wit,ck,stub,B,1);
 else{size_t z=4096+n*(BSZ+64); u8*m=(u8*)mmap(0,z,3,MAP_SHARED|MAP_ANONYMOUS,-1,0); SH_=(Shf*)m; SH_->n=n; for(int j=0;j<n;j++)if(!fork()){u8 t[448]; memcpy(tab,hd+j*HDS,HDS); pay_prove(tab,wit+j*sizeof(Wit),ck,j?t:m+2048,m+4096+j*(BSZ+64),1); _exit(0);} while(wait(0)>0); SH_=0; memcpy(stub,m+2048,7*WD); for(int j=0;j<n;j++)memcpy(B+j*BSZ,m+4096+j*(BSZ+64),BSZ); munmap(m,z);}
 for(int j=0;j<n&&!e;j++)ln[j]=pay_wire(B+j*BSZ,w+j*BSZ,pay_wflag(hd+j*HDS)); return e;}
#endif
#pragma GCC visibility pop
}
