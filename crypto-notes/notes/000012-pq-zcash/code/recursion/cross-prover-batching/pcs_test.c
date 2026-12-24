// pcs_test LN reps trials
#define PC_HOOK
#include "pcs.c"
static u64 rs=88172645463325252ULL; static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x2545F4914F6CDD1DULL;} static F rf(){u64 a=rn();return _mm_set_epi64x(rn(),a);}
static V*IN; static Wt w[2]; static F s[2][1600]; static u8*pf; static size_t pl; static long vc;
static void prove(){Tr t; tr_init(&t,pf,8<<20,0); pc_commit(&t,IN); tr_pub(&t,s,sizeof s); pc_open(&t,IN,w,w+1); pl=t.n;}
static int ver(){int c=pc_cheat; pc_cheat=0; Tr t; tr_init(&t,pf,pl,1); pc_vroot(&t); tr_pub(&t,s,sizeof s); int r=pc_verify(&t,w,s[0],w+1,s[1])&&t.n==pl; vc=t.calls; pc_cheat=c; return r;}
// adaptive: s false by EE at index EI; honest messages leave error del*prod r; at level pc_cheat-4 the committed vector is altered to cancel it
static F EE; static int EI; void pc_hook(int l,F*D,F*A,long m){if(l!=pc_cheat-4)return; F d=fm(W0[EI],lm_ap(&PH,EE)); for(int i=0;i<NR_;i++)d=fm(d,RS[i]); long j=rn()%m; D[j]=fx(D[j],fm(d,finv(A[j])));}
int main(int c,char**v){int ln=atoi(v[1]),reps=atoi(v[2]),nt=atoi(v[3]),sp=ln>7; pc_init(ln); long ng=(long)PCH<<(ln+3); IN=big(ng*1600+65536); pf=big(8<<20); for(long i=0;i<ng*200;i++)((u64*)IN)[i]=rn();
 for(int k=0;k<2;k++){for(int i=0;i<24;i++)w[k].r[i]=rf(); for(int i=0;i<512;i++)w[k].in[i]=sp&&i%61!=k?F0:rf(); int NE=ln-3+PLC; F*e=malloc(16L<<NE); eqt(w[k].r,NE,e);
  for(long g=0;g<ng;g++)for(int l=0;l<8;l++){F x=w[k].in[g%64*8+l]; if(fz(x)||k&&g/64%PCH>=CHL)continue; x=fm(x,e[(g/64/PCH<<PLC)+g/64%PCH]); for(int L=0;L<25;L++)for(u64 b=((u64*)(IN+g*25+L))[l];b;b&=b-1){F*p=s[k]+64*L+__builtin_ctzll(b); *p=fx(*p,x);}}}
 double b[8],bt=1e9,sm=0; for(int i=0;i<8;i++)b[i]=1e9; for(int r=0;r<reps;r++){double t0=now(); prove(); t0=now()-t0; sm+=t0; if(t0<bt)bt=t0; for(int i=0;i<8;i++)if(pc_tm[i]<b[i])b[i]=pc_tm[i];}
 int ok=ver(); double t0=now(); ok&=ver(); t0=now()-t0; printf("LN %d CH %d ok %d total best %.1f mean %.1f ms = %.0f ns/call | ms pass1 %.1f pass2 %.1f coin %.1f DA %.1f r01 %.1f upcommit %.1f query %.1f rounds %.1f | bytes %ld V %.2f ms | levels",ln,PCH,ok,bt,sm/reps,bt*1e6/ng/8,b[0],b[1],b[2],b[3],b[4],b[5],b[6],b[7],pl,t0); for(int l=0;l<NLV;l++)printf(" (n %ld t %d gq %d gf %d)",(long)nco[l]<<lk[l],tq[l],gq[l],gf[l]); puts("");
 if(!nt)return 0; int a=0; for(int k=0;k<nt*20;k++){long i=k%4?rn()%pl:rn()%300; u8 m=1<<rn()%8; pf[i]^=m; a+=ver(); pf[i]^=m;} printf("flips %d/%d\n",a,nt*20);
 for(int ch=0;ch<4+NLV;ch++){a=0; for(int k=0;k<nt;k++){pc_cheat=ch; EI=rn()%1600; EE=ch==3?F0:rf(); DL=rf(); int q=ch?0:k&1; s[q][EI]=fx(s[q][EI],EE); prove(); a+=ver(); s[q][EI]=fx(s[q][EI],EE);} printf("cheat %d accepted %d/%d\n",ch,a,nt);} pc_cheat=0;
 a=0; for(int k=0;k<nt;k++){long i=rn()%(ng*200); if(sp)i=i/12800*12800+rn()%25*8; u64 m=1ULL<<rn()%64; ((u64*)IN)[i]^=m; prove(); a+=ver(); ((u64*)IN)[i]^=m;} printf("IN flips %d/%d\n",a,nt); prove(); printf("honest %d\n",ver());}
