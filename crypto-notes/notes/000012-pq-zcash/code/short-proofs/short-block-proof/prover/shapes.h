// Keel shapes from ../keel_sizes.out. KEEL=0 in the environment drops the keel, and LAYOUT gives the outer table's, from layout.c.
static void shape(int LN,int cuts){
 static const Shape s[3][2]={
  {{3,6,20,16,0,{0,2,6,6},{0,44,16,16},{0,0,2,2}},{5,6,20,16,0,{0,1,2,3,4,6},{0,88,44,30,23,16},{0,0,8,4,4,2}}},
  {{3,7,20,18,0,{0,2,6,6},{0,50,18,18},{0,0,4,4}},{5,7,20,18,0,{0,1,2,3,4,6},{0,100,50,34,26,18},{0,0,8,4,4,4}}},
  {{3,7,22,22,8,{0,2,6,6},{0,57,20,23},{0,0,4,4}},{5,7,22,22,8,{0,1,2,3,4,6},{0,108,55,38,30,23},{0,0,8,8,4,4}}}};
 ks=s[(LAM>110)+(LAM>120)][LN>8]; for(int i=2;i<=ks.l;i++)ks.cp[i]*=CH; if(!ev_("KEEL",1))ks.l=0;
 char*e=getenv("LAYOUT"); if(!e||sscanf(e,"%d,%d,%d,%d",ks.lay,ks.lay+1,ks.lay+2,ks.lay+3)<4)exit(puts("LAYOUT="));}
