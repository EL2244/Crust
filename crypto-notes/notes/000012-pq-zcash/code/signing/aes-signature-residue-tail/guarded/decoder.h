// Thumb-2 decoder (ARMv7E-M without FPU; most DSP SIMD forms are UNK = UsageFault, counted)
typedef unsigned char u8;typedef unsigned short u16;typedef unsigned u32;typedef unsigned long long u64;typedef int s32;typedef long long s64;
struct I{u8 op,len,rd,rn,rm,ra,sh,st,cyc,s,x,hk;u32 imm;};
enum{UND,UNK,NOP,DPI,DPR,SHR,EORL,EORR,EORO,ADDL,ADDO,MOVI,MOVR,ADDI,ANDI,ANDL,ORRL,LDW,STW,LD,ST,LDRG,STRG,LDM,STM,LDRD,STRD,B,BC,BL,BX,BLX,CBZ,TB,IT,MUL,MLA,MLS,LMUL,DIV,MOVT,BFX,BFI,XT,MISC,PKH,MRS,MSR,CPS,SVC,BKPT,WFE,WFI,SEV,SMM,SMXY,ADDPC,LDEX,STEX,HOOK};
enum{AND_=0,BIC_=1,ORR_=2,ORN_=3,EOR_=4,ADD_=8,ADC_=10,SBC_=11,SUB_=13,RSB_=14,MOV_=5,MVN_=7};
static inline u32 ror(u32 x,u32 n){return x>>(n&31)|x<<(-n&31);}
static inline s32 sx(u32 v,int b){return (s32)(v<<(32-b))>>(32-b);}
// s: 0 none, 1 set, 2 set outside IT; rd 16 = discard; x = dp op; LD/ST: st size, s signed, x = P | W<<1; cyc 255 = load/store
static void dpi(I&d,int x,int rd,int rn,u32 imm,int s,int c=2){d.op=DPI;d.x=x;d.rd=rd;d.rn=rn;d.imm=imm;d.s=s;d.st=c;if(!s&&rd<13&&rn<15){if(x==MOV_)d.op=MOVI;if(x==ADD_)d.op=ADDI;if(x==SUB_)d.op=ADDI,d.imm=-imm;if(x==AND_)d.op=ANDI;if(x==BIC_)d.op=ANDI,d.imm=~imm;}}
static void dpr(I&d,int x,int rd,int rn,int rm,int st,int sh,int s){if(!sh&&(st==1||st==2))sh=32;if(!sh&&st==3)st=4;d.op=DPR;d.x=x;d.rd=rd;d.rn=rn;d.rm=rm;d.st=st;d.sh=sh;d.s=s;
 if(!s&&rd<13&&sh<32){if(x==EOR_&&st==0)d.op=EORL;if(x==EOR_&&st==1)d.op=EORR;if(x==EOR_&&st==3)d.op=EORO;if(x==ADD_&&st==0)d.op=ADDL;if(x==ADD_&&st==3)d.op=ADDO;if(x==AND_&&st==0)d.op=ANDL;if(x==ORR_&&st==0)d.op=ORRL;if(x==MOV_&&!st&&!sh)d.op=MOVR;}}
static void ls(I&d,int L,int sz,int sg,int rt,int rn,u32 imm,int x=1){d.op=L?LD:ST;d.st=sz;d.s=sg;d.rd=rt;d.rn=rn;d.imm=imm;d.x=x;d.cyc=255;if(sz==2&&x==1&&rt<13)d.op=L?LDW:STW;}
static void lm(I&d,int L,int rn,u32 list,int db,int wb){d.op=list?L?LDM:STM:UND;d.rn=rn;d.imm=list;d.st=db;d.s=wb&&!(L&&list>>rn&1);d.sh=__builtin_popcount(list);d.cyc=1+d.sh;}
static I dec(u32 pc,u32 a,u32 b){I d={};d.cyc=1;d.len=2;int r0=a&7,r3=a>>3&7,r6=a>>6&7,r8=a>>8&7,i5=a>>6&31,i8=a&255;u32 al=(pc+4)&~3;
 if(a<0x1800)dpr(d,MOV_,r0,0,r3,a>>11,i5,2);else if(a<0x2000){int x=a&512?SUB_:ADD_;if(a&1024)dpi(d,x,r0,r3,r6,2);else dpr(d,x,r0,r3,r6,0,0,2);}
 else if(a<0x4000){int o=a>>11&3;dpi(d,o==0?MOV_:o==2?ADD_:SUB_,o==1?16:r8,r8,i8,o==1?1:2);}
 else if(a<0x4400){int o=a>>6&15;static const signed char X[16]={AND_,EOR_,-1,-2,-3,ADC_,SBC_,-4,AND_,0,SUB_,ADD_,ORR_,0,BIC_,MVN_};
  if(o==9)dpi(d,RSB_,r0,r3,0,2);else if(o==13)d.op=MUL,d.rd=d.rm=r0,d.rn=r3,d.s=2;else if(X[o]<0)d.op=SHR,d.rd=d.rn=r0,d.rm=r3,d.st=-1-X[o],d.s=2;else{int t=o==8||o==10||o==11;dpr(d,X[o],t?16:r0,r0,r3,0,0,t?1:2);}}
 else if(a<0x4800){int o=a>>8&3,rd=r0|(a>>4&8),rm=a>>3&15;if(o==3)d.op=a&128?BLX:BX,d.rm=rm;else if(rd==15&&o!=1)d.op=ADDPC,d.rm=rm,d.x=o;else dpr(d,o==0?ADD_:o==1?SUB_:MOV_,o==1?16:rd,rd,rm,0,0,o==1);}
 else if(a<0x5000)ls(d,1,2,0,r8,17,al+4*i8);
 else if(a<0x6000){int o=a>>9&7;static const u8 Z[8]={2,1,0,0,2,1,0,1};ls(d,o>2,Z[o],o==3||o==7,r0,r3,0);d.op=o>2?LDRG:STRG;d.rm=r6;}
 else if(a<0x9000){int z=a<0x7000?2:a<0x8000?0:1;ls(d,a>>11&1,z,0,r0,r3,i5<<z);}else if(a<0xa000)ls(d,a>>11&1,2,0,r8,13,4*i8);
 else if(a<0xa800)dpi(d,MOV_,r8,0,al+4*i8,0);else if(a<0xb000)dpi(d,ADD_,r8,13,4*i8,0);
 else if(a<0xc000){int o=a>>8&15;if(o==0)dpi(d,a&128?SUB_:ADD_,13,13,4*(a&127),0);else if((o&5)==1)d.op=CBZ,d.rn=r0,d.s=o>>3,d.imm=pc+4+((a>>3&31)<<1|(a>>9&1)<<6);
  else if(o==2){d.op=XT;d.rd=r0;d.rm=r3;d.rn=17;d.x=(const u8[]){0,4,1,5}[a>>6&3];}else if((o&6)==4)o&8?lm(d,1,13,i8|(o&1)<<15,0,1):lm(d,0,13,i8|(o&1)<<14,1,1);
  else if(o==6){if((a&0xec)==0x60)d.op=CPS,d.imm=a;}else if(o==10){if((a>>6&3)!=2)d.op=MISC,d.rd=r0,d.rm=r3,d.x=a>>6&3;}else if(o==14)d.op=BKPT;else if(o==15){if(a&15)d.op=IT,d.imm=i8;else d.op=i8==32?WFE:i8==48?WFI:i8==64?SEV:NOP;}}
 else if(a<0xd000)lm(d,a>>11&1,r8,i8,0,1);else if(a<0xde00)d.op=BC,d.x=a>>8&15,d.imm=pc+4+sx(i8,8)*2;else if(a<0xdf00);else if(a<0xe000)d.op=SVC;else if(a<0xe800)d.op=B,d.imm=pc+4+sx(a&2047,11)*2;
 else{d.len=4;int rn=a&15,rd=b>>8&15,rt=b>>12,rm=b&15,S=a>>4&1,o=a>>5&15,sh=(b>>10&28)|(b>>6&3);u32 i12=(a&1024)<<1|(b>>4&0x700)|(b&255);
  auto dp=[&](int&x){x=o;if(!(0x6d1f>>o&1))return 0;if(rn==15&&o==2)x=MOV_;if(rn==15&&o==3)x=MVN_;if(rd==15){if(S&&(o==0||o==4||o==8||o==13))rd=16;else return 0;}return 1;};int x;
  if(a<0xea00){if(!(a&64)){int m=a>>7&3;if((m==1||m==2)&&rn<15)lm(d,S,rn,b&(S?0xdfff:0x5fff),m==2,a>>5&1);}
   else if(a&0x120){d.op=S?LDRD:STRD;d.rd=rt;d.ra=rd;d.rn=rn;d.imm=a&128?4*(b&255):-4*(b&255);d.x=(a>>8&1)|(a>>4&2);d.cyc=3;if(rn==15)d.rn=17,d.imm+=al,d.x=1;if(rt==15||rd==15)d.op=UND;}
   else if(!(a&128)){d.op=S?LDEX:STEX;d.rd=rt;d.ra=rd;d.rn=rn;d.imm=4*(b&255);d.cyc=255;if(rt==15||(!S&&rd==15))d.op=UND;}else if(S&&(b&0xe0)==0)d.op=TB,d.rn=rn,d.rm=rm,d.s=b>>4&1;else d.op=UNK;}
  else if(a<0xec00){if(o==6){if(!S&&!(b&16)&&rd<15)d.op=PKH,d.rd=rd,d.rn=rn,d.rm=rm,d.s=b>>5&1,d.sh=sh;}else if(dp(x))dpr(d,x,rd,rn,rm,b>>4&3,sh,S);}
  else if(a<0xf000);else if(a<0xf800){if(b&0x8000){u32 s=a>>10&1,j1=b>>13&1,j2=b>>11&1;if(b&0x1000)d.op=b&0x4000?BL:B,d.imm=pc+4+sx(s<<24|(~(j1^s)&1)<<23|(~(j2^s)&1)<<22|(a&1023)<<12|(b&2047)<<1,25);else if(b&0x4000);
    else if((a&0x380)!=0x380)d.op=BC,d.x=a>>6&15,d.imm=pc+4+sx(s<<20|j2<<19|j1<<18|(a&63)<<12|(b&2047)<<1,21);
    else{int q=a>>4&127;if((q&126)==0x38)d.op=MSR,d.rn=rn,d.imm=b&255,d.x=b>>10&3;else if(q==0x3a){int h=b&255;if(!(b&0x700))d.op=h==2?WFE:h==3?WFI:h==4?SEV:NOP;}else if(q==0x3b){int h=b>>4&15;if(h==2||(h>3&&h<7))d.op=NOP;}else if((q&126)==0x3e&&rd<15)d.op=MRS,d.rd=rd,d.imm=b&255;}}
   else if(!(a&512)){u32 v=i12&255,c=2;if(i12>>10)v=ror(128|(i12&127),i12>>7),c=v>>31;else v*=(const u32[]){1,0x10001,0x1000100,0x1010101}[i12>>8];if(dp(x))dpi(d,x,rd,rn,v,S,c);}
   else if(rd<15){int q=a>>4&31;d.rd=rd;d.rn=rn;d.sh=sh;if(q==0||q==10){if(rn==15)dpi(d,MOV_,rd,0,q?al-i12:al+i12,0);else dpi(d,q?SUB_:ADD_,rd,rn,i12,0);}else if(q==4)dpi(d,MOV_,rd,0,rn<<12|i12,0);else if(q==12)d.op=MOVT,d.imm=(rn<<12|i12)<<16;
    else if(q==20||q==28){d.st=(b&31)+1;if(sh+d.st<=32)d.op=BFX,d.s=q==20;}else if(q==22){int m=b&31;if(m>=sh)d.op=BFI,d.imm=(0xffffffffu>>(31-m))&(0xffffffffu<<sh);if(rn==15)d.rn=17;}else if((q&21)==16)d.op=UNK;}}
  else if(a<0xfa00){int z=a>>5&3,g=a>>8&1;if(z==3||(g&&(!S||z==2))||(!S&&(rn==15||rt==15)));else{if(rn==15)ls(d,1,z,g,rt,17,a&128?al+(b&4095):al-(b&4095));else if(a&128)ls(d,S,z,g,rt,rn,b&4095);
    else if(b&2048){int p=b>>8&7;if(p&5)ls(d,S,z,g,rt,rn,p&2?b&255:-(b&255),p==6?5:(p>>2)|(p&1)<<1);}else if(!(b&0x7c0))ls(d,S,z,g,rt,rn,0),d.op=S?LDRG:STRG,d.rm=rm,d.sh=b>>4&3;if(rt==15&&z<2&&d.op)d.op=NOP,d.cyc=1;}}
  else if(a<0xfb00){int p=a>>4&15,q=b>>4&15;d.rd=rd;d.rn=rn;d.rm=rm;if(rt!=15||rd==15);else if(p<8&&!q)d.op=SHR,d.st=p>>1,d.s=p&1;else if(p<6&&q&8){d.op=XT,d.x=p,d.sh=(q&3)*8;if(rn==15)d.rn=17;}else if(p==9&&(q&12)==8)d.op=MISC,d.x=q&3;else if(p==11&&q==8)d.op=MISC,d.x=4;else if(p>7)d.op=UNK;}
  else if(a<0xfb80){int p=a>>4&7,q=b>>4&15;d.rd=rd;d.rn=rn;d.rm=rm;d.ra=rt==15?17:rt;if(rd==15||q>3);else if(!p){if(q<2)d.op=q?MLS:MLA;}else if(p==1)d.op=SMXY,d.x=q;else if(p==5&&q<2)d.op=SMM,d.s=q;else d.op=UNK;}
  else if(a<0xfc00){int p=a>>4&7,q=b>>4&15;d.rd=rd;d.rn=rn;d.rm=rm;d.ra=rt;d.x=p;if(rd==15);else if((p==1||p==3)&&q==15)d.op=DIV,d.cyc=8;else if(rt==15);else if(!(p&1)&&!q)d.op=LMUL;else if(p==6&&q==6)d.op=LMUL,d.x=7;else if(p==4||p==5)d.op=UNK;}}
 return d;}
