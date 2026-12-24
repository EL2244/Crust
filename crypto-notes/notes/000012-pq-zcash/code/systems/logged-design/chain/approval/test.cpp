// test nz nk ng S lv l ka eta s n flipstep [vec seed bad]
#include "fast_check.h"
static void hx(const char*n,const void*p,int l){printf(",\"%s\":\"",n);F(i,l)printf("%02x",((u8*)p)[i]);printf("\"");}
int main(int c,char**a){init();int g[20]={};F(i,c-1)g[i]=atoi(a[i+1]);Rel R=relAes(g[0],g[1],g[2]);PQ P{g[3],g[4],g[5],g[6],g[7],g[8],60};u8 pid[64]="toy pid",hm[144],sd[32];GO("hm",pid,32,3).at(0,hm,144);P.init(R,pid,hm);CK C(P);int n=g[9],ok=0;
 auto mk=[&]{In i;F(j,sizeof i)((u8*)&i)[j]=rand();memcpy(sd,i.tn,32);gen(sd,pid,i.aux+64,i);i.g&=15;return i;};
 if(g[11]){srand(g[12]);BAD=g[13];In i=mk();if(!g[12])memset(i.k,0,32);Bytes s,b;Prove(P,i,s,b);Rec r;ok=Derive(P,i.m,i.g,&s[0],r)&&C(r,b)&&Check(P,r,b);printf("{\"par\":[%d,%d,%d,%d,%d,%d,%d,%d,%d],\"ok\":%d,\"g\":%u",g[0],g[1],P.S,P.lv,P.l,P.ka,P.eta,P.s,P.dw,ok,i.g);printf(",\"b\":[%d,%d,%d]",P.b[0],P.b[1],P.b[2]);hx("seed",sd,32);hx("pid",pid,32);hx("hm",hm,144);hx("in",&i,sizeof i);hx("x",i.m,32);hx("ty",P.ty,32);hx("stub",&s[0],s.size());
#ifdef DUMP
  hx("m2",&DM[1][0],DM[1].size());hx("m3",&DM[2][0],DM[2].size());
#endif
  hx("wire",&b[0],b.size());puts("}");return 0;}
 vector<Bytes>st(n),bd(n);vector<In>x;nP=nG=0;F(i,n){x.push_back(mk());Prove(P,x[i],st[i],bd[i]);}int pP=nP/n,pG=nG/n,cP=0;
 F(z,2)F(i,n){nP=0;Rec rc;bool r=Derive(P,x[i].m,x[i].g,&st[i][0],rc)&&(z?C(rc,bd[i]):Check(P,rc,bd[i]));ok+=r;if(!z)cP=nP;}
 Rec rc;Derive(P,x[0].m,x[0].g,&st[0][0],rc);int acc=0,tt=0;Bytes&b=bd[0];for(size_t i=0;i<b.size();i+=g[10],tt++){b[i]^=1<<i%8;acc+=C(rc,b);b[i]^=1<<i%8;}
 int bad=0,same=0,nt=0;F(i,32+180+1){Rec r;In y=x[0];Bytes s=st[0];if(i<32)y.m[i]^=1;else if(i<212)s[i-32]^=2;bad+=Derive(P,y.m,y.g^i==212,&s[0],r)&&C(r,b);}
 if(g[10]<999){u8 r0[64];Bytes s,e;Prove(P,x[0],s,e);same+=e!=b;memcpy(r0,ROOT,64);F(i,sizeof(In)){In y=x[0];((u8*)&y)[i]^=1<<i%8;Prove(P,y,s,e);nt++;same+=!memcmp(r0,ROOT,64)||!memcmp(&e[0],&b[0],32);}P.ty[3]^=1;Prove(P,x[0],s,e);P.ty[3]^=1;nt++;same+=!memcmp(r0,ROOT,64);}
 for(BAD=1;BAD<5;BAD++)if(BAD<4||P.s>1){Rec r;Prove(P,x[0],st[0],bd[0]);bad+=Derive(P,x[0].m,x[0].g,&st[0][0],r)&&C(r,bd[0]);}
 printf("n %d N %d l %d s %d B %d ok %d/%d flips %d/%d bad %d sametop %d/%d calls prove %d G %d check %d nr %d\n",P.n,P.N,P.l,P.s,P.len,ok,2*n,acc,tt,bad,same,nt,pP,pG,cP,P.nr);}
