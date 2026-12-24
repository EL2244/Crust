// bulk check: decodes encoded proofs eight at a time, runs the verifier's program on them and writes the records that pass.
// bulk program pin wires records [verdicts]; pin is read for three trees only. verdicts: a byte a wire, 1 if accepted. env REPS: timing runs
#include "admission.h"
static double wall(){timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e3+t.tv_nsec*1e-6;}
int main(int c,char**a){if(c<5)return puts("bulk program pin wires records [verdicts]"),2;double q=wall();f_init();decoder(a[1],a[2]);nost=ng=1;load(a[1]);prepare();
 RS=(u8*)big(8L*G.rec+64);WR=(u8*)big(8*DC.wl+64);FILE*f=fopen(a[3],"rb");if(!f)return puts("no wires"),2;printf("load %.1f ms\n",wall()-q);
 int reps=getenv("REPS")?atoi(getenv("REPS")):1;vector<double>t;long all=0,ok=0;if(reps<1)return puts("REPS"),2;
 for(int r=0;r<reps;r++){FILE*g=fopen(a[4],"wb"),*v=c>5?fopen(a[5],"wb"):0;if(!g||c>5&&!v)return puts("cannot write"),2;u32 h[12]={0,G.rec-32,G.npub};fwrite(h,48,1,g);rewind(f);all=ok=0;q=wall();
  for(int m;m=fread(WR,DC.wl,8,f);all+=m){dn.assign(8,0);for(int i=0;i<8;i++)ro[i]=(long)G.rec*(i%m); // a short last group repeats its records
   int b=phw(0);for(int i=0;i<m;i++){int y=~b>>i&1;if(y)fwrite(RS+ro[i],G.rec,1,g),ok++;if(v)fputc(y,v);}}
  h[0]=ok;rewind(g);fwrite(h,48,1,g);fclose(g);if(v)fclose(v);if(!all||ftell(f)!=all*DC.wl)return puts("no wires, or a short last wire"),2;t.push_back((wall()-q)/all);}
 std::sort(t.begin(),t.end());printf("accepted %ld of %ld | ms a proof min %.3f med %.3f\n",ok,all,t[0],t[reps/2]);return ok<all;}
