// simulation test (ideal linear commitment): a simulated view (uniform messages, uniform y on the last check) is reproduced by the prover for the true w by solving the pads in order
static int zk(int n){int ok=0,ct=0,fw=0;for(int k=0;k<3*n;k++){gen();P();for(int i=0;i<NP;i++)tg[i]=rn()|(K)rn()<<64;for(int i=0;i<kd;i++)ty[i]=rn()|(K)rn()<<64;memcpy(pf,tg,16*NP);xp=1;Vf();
  if(k%3==1)drop=5+rn()%12;if(k%3==2)in[perm[rn()%NB]][3]^=4;
  if(k%3==2){xp=0;P();xp=1;}isP=1;run(pf,&len);xp=2;run(pf,&len);xp=0;drop=-1;int e=!memcmp(ms,tg,16*NP)&&!memcmp(ya+pl_tl,ty,16*kd);if(k%3==0)ok+=e;else if(k%3==1)ct+=e;else fw+=e;}
 printf("ZK explain: simulated views reproduced %d/%d; controls: one pad fixed %d, false witness %d\n",ok,n,ct,fw);return 0;}
// adaptive cheater: false x, one round's challenge cut to 8 (256) values, the lie is a polynomial with deg roots among them
static int adv(int n){for(int i=0;i<256;i++)ASET[i]=rn()|(K)rn()<<64;int w[65]={0},c[65]={0},R=rounds;do adq=rn()%NI;while(par[adq]<NI||SEG(perm[adq]));pub[0][adq]^=1;for(int k=0;k<n;k++){ad=k%3?1+rn()%R:1+22*(1+rn()%(J-1));adm=k%3?7:255;adk=0;P();if(adk==64&&adm==7)continue;c[adk]++;w[adk]+=!Vf();}printf("adaptive cheater wins: deg2 %d/%d (1/4) deg4 %d/%d (1/2) deg64 %d/%d (1/4) no lie %d/%d\n",w[2],c[2],w[4],c[4],w[64],c[64],w[0],c[0]);return 0;}
