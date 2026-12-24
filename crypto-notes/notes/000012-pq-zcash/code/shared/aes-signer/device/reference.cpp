// Our reference signer as a library for campaign.py, and the linear algebra that tells whether its faulted signatures give away secret wires
#include "relation.h"
static Rel S;static Par P;static D net,gid;
static bool slv(vector<vector<K>>A,vector<K>&x){int n=A.size(),m=A[0].size()-1;for(int c=0;c<m;c++){int p=c;while(p<n&&!A[p][c])p++;if(p==n)return 0;swap(A[p],A[c]);K v=kinv(A[c][c]);for(auto&e:A[c])e=km(e,v);for(int r=0;r<n;r++)if(r!=c&&A[r][c]){K f=A[r][c];for(int j=c;j<=m;j++)A[r][j]^=km(f,A[c][j]);}}x.clear();for(int c=0;c<m;c++)x.push_back(A[c][m]);return 1;}
extern "C"{
int init(int*p,u8*n){fields();S=relS();P=Par{p[9],p[0],p[1],p[2],p[3],p[4],p[5],p[6],p[7],p[8]};P.init(S);memcpy(&net,n,32);gid=P.gid(S,net);return P.len;}
void key(D*seed,u8*o){D z,zc;keygen(S,*seed,net,0,z,zc,o);for(int i=0;i<4;i++)((K*)o)[4+i]=pack(o+8*i);memcpy(o+64,&z,32);memcpy(o+96,&zc,32);S.wit((u8*)&z,o,o+128,1);} // pk bytes, packed, z, zc, wires
int ver(K*pw,u8*m,u8*s,int n){return verify(S,P,gid,pw,m,Bytes(s,s+n));}
int getj(K*pw,u8*m,u8*s,int*J){D sid;auto m0=stmt(S,gid,pw,m,sid);Tr T;T.p=s;T.end=s+P.len;T.io(&T.st,32);Out O;core(S,P,T,m0,0,0,0,O);if((int)O.J.size()<P.l)return 0;std::copy(O.J.begin(),O.J.end(),J);return T.p-s;}
// number of wire words found by solving for the coefficients outside [z0, z1) (taken as zero) from the given columns
int rec(int n,int*J,K*col,int z0,int z1,u8*wires,int mg){int got=0,m=P.d+1-(z1-z0);if(n<m)return 0;for(int r=P.w0/P.k;r<P.rows;r++){vector<vector<K>>A;for(int i=0;i<m;i++){auto x=basis(P,J[i]);if(mg)for(int q=z0;q<z1;q++)x[q-8]^=x[q];x.erase(x.begin()+z0,x.begin()+z1);x.push_back(col[i*P.rows+r]);A.push_back(x);}vector<K>x;if(!slv(A,x))continue;for(int j=0;j<P.k;j++){int s=r*P.k+j-P.w0;got+=s<S.nw/8&&x[m-P.k+j]==pack(wires+8*s);}}return got;}
int rows(){return P.rows;}}
