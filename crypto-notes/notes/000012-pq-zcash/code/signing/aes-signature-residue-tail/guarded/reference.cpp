#include "relation.h"
static Rel S;static Par P;static D net,gid;
extern "C"{
int init(int fmt,u8*n){fields();S=relS();{int r,*q=&P.fmt;FILE*f=fopen("../reference/formats.txt","r");do{fscanf(f,"%d",&r);for(int i=0;i<14;i++)fscanf(f,"%d",q+i);}while(P.fmt!=fmt);}P.init(S);memcpy(&net,n,32);gid=P.gid(S,net);return P.len;}
void key(D*seed,u8*o){D z,zc;keygen(S,*seed,net,0,z,zc,o);for(int i=0;i<4;i++)((K*)o)[4+i]=pack(o+8*i);memcpy(o+64,&z,32);memcpy(o+96,&zc,32);S.wit((u8*)&z,o,o+128,1);} // pk bytes, packed, z, zc, wires
int ver(K*pw,u8*m,u8*s,int n){return verify(S,P,gid,pw,m,Bytes(s,s+n));}
int sg(D*seed,D*bid,u8*m,D*rq,D*no,u8*o){D z,zc;u8 pk[32];keygen(S,*seed,net,0,z,zc,pk);Bytes s;int r=sign(S,P,gid,*bid,zc,(u8*)&z,pk,m,*rq,*no,s);memcpy(o,&s[0],s.size());return r;}
int getj(K*pw,u8*m,u8*s,int*J){D sid;auto m0=stmt(S,gid,pw,m,sid);Tr T;T.p=s;T.end=s+P.len;T.io(&T.st,32);K sa=0;T.io(&sa,8*!!P.sh);if(P.sh)m0.push_back(sa);Out O;core(S,P,T,m0,0,0,0,0,O,pw,0);if((int)O.J.size()<P.l)return 0;std::copy(O.J.begin(),O.J.end(),J);return T.p-s;}
// number of wire words found by solving for the coefficients outside [z0, z1) (taken as zero) from the given columns
int rec(int n,int*J,u16*col,int z0,int z1,u8*v){int got=0,m=P.d0+1-(z1-z0),st=(P.rows+3)/4*4;if(n<m)return 0;Mat A;for(int i=0;i<m;i++){auto x=basis(J[i]);x.resize(P.d0+1);x.erase(x.begin()+z0,x.begin()+z1);x.insert(x.end(),col+i*st,col+i*st+P.rows);A.push_back(x);}
 for(int c=0;c<m;c++){int p=c;while(p<m&&!A[p][c])p++;if(p==m)return 0;A[p].swap(A[c]);u16 t=sinv(A[c][c]);for(auto&x:A[c])x=sm(x,t);for(int r=0;r<m;r++)if(r!=c&&A[r][c]){u16 q=A[r][c];for(size_t j=0;j<A[r].size();j++)A[r][j]^=sm(q,A[c][j]);}}
 for(int u=0;u<P.ne;u++){L x=L0;for(int i=0;i<m;i++)x+=P.nz_[u%P.m][i<z0?i:i+z1-z0]*sk(A[i][m+u/P.m]);got+=2*(x==L{pack(v+16*u),pack(v+16*u+8)});}return got;}
int rows(){return (P.rows+3)/4;}}
