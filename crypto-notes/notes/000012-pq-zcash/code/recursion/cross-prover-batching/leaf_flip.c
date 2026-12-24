// leaf_flip wires: 100 bit flips per message, and hash pattern vectors
#include "leaf.c"
int main(int c,char**v){FILE*f=c>1?fopen(v[1],"rb"):0; if(!f)return fputs("usage: leaf_flip wires\n",stderr),2; st_init();lf_init(); static u8 w[WIRE+64]; int n=0,a=0,h=0,m=0; srand(5); while(fread(w,WIRE,1,f)==1){h+=lf_check(w);m++; for(int k=0;k<100;k++){int p=k<20?rand()%(O_2+PX):rand()%WIRE,b=1<<rand()%8; w[p]^=b; a+=lf_check(w);n++; w[p]^=b;}}
 // RFC 9861 / FIPS 202 pattern vectors
 static u8 p[4913],o[32]; for(int i=0;i<4913;i++)p[i]=i%251; for(int l=1;l<5000;l*=17){hs(p,l,-1,o,32); printf("ptn(%d) ",l); for(int i=0;i<16;i++)printf("%02x",o[i]); puts("");}
 printf("MR%d HR%d honest %d/%d, wire flips accepted %d/%d\n",MR,HR,h,m,a,n);}
