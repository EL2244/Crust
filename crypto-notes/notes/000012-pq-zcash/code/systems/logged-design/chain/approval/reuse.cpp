// reuse.cpp trials : two approval proofs on one tape give the key. A fault flips one bit of the txid after the tape's key is derived, so the same table answers other challenges.
// A row of the table has degree below 69 and each proof opens 37 columns. From any 69 distinct columns we interpolate the row whose cells hold the spending key.
// test.sh builds it on a copy of approval.h with that fault, switched by FAULT.
#include "approval_faulted.h"
int main(int c,char**a){if(c!=2)return fputs("usage: reuse trials\n",stderr),2; init(); Rel R=relAes(3,7,2112); PQ P{64,4,37,5,26,4,60}; u8 pid[64]="toy pid",hm[144]; GO("hm",pid,32,3).at(0,hm,144); P.init(R,pid,hm);
 int n=atoi(a[1]),valid=0,enough=0,found=0,alone=0,cell0=R.secwire[0]/2,row=cell0/P.k,step=32+2*P.rows+64*P.lv,start=P.len-64*(P.S-P.l)-P.l*step;
 auto key=[&](const std::map<int,u16>&col,u8*z){vector<u16> x,y; for(auto[p,v]:col)if((int)x.size()<=P.d)x.push_back(OM[p+OFF]),y.push_back(v);      // Lagrange interpolation at the cells' points
  F(i,16){u16 t=OM[cell0%P.k+i],s=0; F(j,x.size()){u16 w=y[j]; F(e,x.size())if(e!=j)w=sm(w,sm(t^x[e],sinv(x[j]^x[e]))); s^=w;} memcpy(z+2*i,&s,2);}};
 F(t,n){In in; F(j,sizeof in)((u8*)&in)[j]=rand(); in.g&=15; std::map<int,u16> col; u8 z[32];
  F(f,2){FAULT=f; Bytes s,b; Prove(P,in,s,b); u8 m[32]; memcpy(m,in.m,32); m[0]^=f; Rec r; valid+=Derive(P,m,in.g,&s[0],r)&&Check(P,r,b);
   auto J=posn(P,r); F(i,P.l)memcpy(&col[J[i]],&b[start+i*step+32+2*row],2);
   if(!f)key(col,z),alone+=!memcmp(z,in.z,32);}
  if((int)col.size()>P.d)enough++,key(col,z),found+=!memcmp(z,in.z,32);}
 printf("one tape, two txids: trials %d, valid proofs %d, 69 columns or more %d, key found %d; from one proof alone %d\n",n,valid,enough,found,alone);}
