// layout ops.txt DIR id words : lays an operation text into blocks and rows; writes rows.bin (circuit file as in ../flat-proof/sample_circuit.py, single rows only), advice.txt (forms for the layout check) and program.bin (witness program). Untrusted.
#include "ops.h"
#include <sstream>
#include <fstream>
#include <set>
typedef std::pair<u32,u64> En; typedef vector<En> Fm; static const u32 SY=1u<<31;
static Fm add(const Fm&a,const Fm&b,u64 c=1){Fm o;size_t i=0,j=0;while(i<a.size()||j<b.size()){if(j==b.size()||i<a.size()&&a[i].first<b[j].first)o.push_back(a[i++]);else{u64 y=c==1?b[j].second:kmul(c,b[j].second);if(i<a.size()&&a[i].first==b[j].first)y^=a[i++].second;if(y)o.push_back({b[j].first,y});j++;}}return o;}
static Fm ck(u64 c){return c?Fm{{ONE,c}}:Fm{};} static Fm vr(u32 c){return{{c,1}};} static Fm scl(u64 c,const Fm&a){return add({},a,c);}
struct Rw{vector<std::pair<Fm,Fm>>p;Fm c;bool operator<(const Rw&o)const{return std::tie(p,c)<std::tie(o.p,o.c);}};
struct F3{u32 col;u64 f[3];bool operator<(const F3&o)const{return std::tie(col,f[0],f[1],f[2])<std::tie(o.col,o.f[0],o.f[1],o.f[2]);}}; typedef vector<F3> Ff;
struct FR{int k;vector<Ff>s;bool operator<(const FR&o)const{return std::tie(k,s)<std::tie(o.k,o.s);}}; // k 0 mul (a, b, c), 1 lin, 2 dot (c, a0, b0, ..)
static Ff pack(const Fm*x,int n){std::map<u32,F3>m;for(int j=0;j<n;j++)for(auto&e:x[j]){F3&z=m[e.first];z.col=e.first;z.f[j]^=e.second;}Ff o;for(auto&e:m)o.push_back(e.second);return o;}
static vector<Fm>def;static vector<u8>st;static vector<u32>sreg,skind,use; // skind: 0 value, 1 inverse, 2 value that only a single word may define, 3 + j bit j
static Fm fresh(u32 r,u32 k){def.push_back({});st.push_back(0);sreg.push_back(r);skind.push_back(k);use.push_back(0);return vr(SY|def.size()-1);}
static Fm nrm(const Fm&a){Fm o,t;for(auto&e:a)if(e.first&SY&&st[e.first^SY]){u32 s=e.first^SY;def[s]=nrm(def[s]);t=add(t,def[s],e.second);}else o.push_back(e);return t.empty()?o:add(o,t);}
static void die(const char*s,long a=0){fprintf(stderr,"lay: %s %ld\n",s,a);exit(1);}
int main(int ac,char**av){Prog P;P.id=atoi(av[3]);u32 nw=P.nw=atoi(av[4]);string dir=av[2];
 const char*nm[]={"var","bit","cst","xor","sc","dot","gate","not","isz","tst","call","node","alu","out","-","zero","pub","fdot","bits"};
 {std::ifstream in(av[1]);string l;u32 nv=0;while(getline(in,l)){std::istringstream s(l);string w,x;s>>w;u32 k=0;while(k<NOPS&&w!=nm[k])k++;if(k==NOPS)die("op",P.op.size());Op o={k,0,0,(u32)P.arg.size(),0,0,0};u64 n,f,h;
  if(k<=BIT)s>>o.c,nv=std::max<u32>(nv,o.c+1);if(k==CST||k==SC)s>>std::hex>>o.c>>std::dec;if(k==TST||k==OUT||k==PUB)s>>o.j;if(k==CALL)s>>n>>f>>h,o.c=n|f<<32|1ull<<56|h<<63;if(k==NODE)s>>f,o.c=64|f<<32|0x19ull<<56;
  if(k==ZERO){u32 a;s>>a;P.arg.push_back(a);o.n=1;s>>x;o.c=std::find(P.nm.begin(),P.nm.end(),x)-P.nm.begin();if(o.c==P.nm.size())P.nm.push_back(x);}for(u32 a;s>>a;o.n++){if(a>=P.op.size())die("order",a);P.arg.push_back(a);}for(;o.n<(k==CALL?13:k==NODE?14:k==ALU?3:k==GATE?2:k==SC||k==NOT||k==ISZ||k==TST||k==BITS);o.n++)P.arg.push_back(~0u);P.op.push_back(o);}P.nvar=(nv+5)/6*6;}
 u32 N=P.nop=P.op.size();P.nreg=N+1;for(u32&a:P.arg)if(!~a)a=N; // missing arguments read 0
 u32 sc=0,sa=0;for(Op&o:P.op)sc+=o.k==CALL||o.k==NODE,sa+=o.k==ALU||o.k==TST;
 u32 NB=std::max(sc+1,sa),xc=1,xa=0;if(NB>1<<14)die("blocks");vector<u8>bk(1<<14),au(1<<14); // bk: 1 call, 2 CUR taken; block 0 holds the public words and no call
 auto blk=[&](int cur){bk[xc]=1|cur;return xc++;};auto alu=[&]{au[xa]=1;return xa++;};
 vector<Fm>F(N+1),V(P.nvar),lin;vector<vector<Fm>>FX(N),fd;vector<u8>hv(P.nvar),fr(N);vector<Rw>mu;std::set<u32>taken;
 for(u32 i=0;i<N;i++){Op&o=P.op[i];u32*a=&P.arg[o.a0];auto A=[&](int j)->Fm&{return F[a[j]];};auto wire=[&](u32 c,int j,int n){for(int u=0;u<n;u++)lin.push_back(add(vr(c+u),A(j+u)));};Fm&f=F[i];switch(o.k){
  case VAR:case BIT:fr[i]=1;if(!hv[o.c])hv[o.c]=1,V[o.c]=fresh(i,0);f=V[o.c];if(o.k==BIT)mu.push_back({{{f,f}},f});break;case CST:f=ck(o.c);break;case XOR:for(u32 j=0;j<o.n;j++)f=add(f,A(j));break;case SC:f=scl(o.c,A(0));break;
  case DOT:{f=fresh(i,0);fr[i]=1;Rw r;if(o.n>17)die("dot");for(u32 j=0;j+1<o.n;j+=2)r.p.push_back({A(j),A(j+1)});r.c=o.n&1?add(f,A(o.n-1)):f;if(o.n<2)skind.back()=2,lin.push_back(r.c);else mu.push_back(r);break;}
  case FDOT:{if(o.n>51)die("fdot");o.z=P.nreg;P.nreg+=2;f=fresh(i,0);fr[i]=1;FX[i]={f,fresh(o.z,0),fresh(o.z+1,0)};vector<Fm>r=FX[i];u32 n=o.n/6*6;for(u32 j=n;j<o.n&&j<n+3;j++)r[j-n]=add(r[j-n],A(j));for(u32 j=0;j<n;j++)r.push_back(A(j));fd.push_back(r);break;}
  case BITS:{Fm z=A(0);fr[i]=1;for(u32 j=0;j<64;j++){Fm b=fresh(i,3+j);FX[i].push_back(b);z=add(z,b,1ull<<j);mu.push_back({{{b,b}},b});}lin.push_back(z);f=FX[i][0];break;}
  case GATE:f=fresh(i,0),fr[i]=1,mu.push_back({{{A(1),A(0)}},f});break;case NOT:f=add(ck(1),A(0));break;
  case ISZ:f=fresh(i,0);FX[i]={f,fresh(i,1)};fr[i]=1;mu.push_back({{{A(0),FX[i][1]}},add(ck(1),f)});mu.push_back({{{A(0),f}},{}});break;
  case TST:{u32 B=256*(o.blk=alu());f=fresh(i,0);fr[i]=1;wire(B+JX,0,1);lin.push_back(add(vr(B+JY),ck(1ull<<o.j)));lin.push_back(add(vr(B+JAND),f,1ull<<o.j));break;}
  case CALL:{u32 B=256*(o.blk=blk(o.c>>63<<1));lin.push_back(add(vr(B+JLF),ck(o.c)));wire(B+JT,0,1);wire(B+JK,1,4);wire(B+JM,5,8);f=vr(B+JOUT);break;}
  case NODE:{u32 B=256*(o.blk=blk(2));lin.push_back(add(add(vr(B+JLF),ck(o.c)),A(5),SELB));wire(B+JT,0,1);wire(B+JK,1,4);wire(B+JCUR,6,4);for(u32 u=0;u<4;u++)lin.push_back(add({{B+JM+u,1},{B+JM+4+u,1},{B+JCUR+u,1}},A(10+u)));f=vr(B+JOUT);break;}
  case ALU:{u32 B=256*(o.blk=alu());Fm co=add(vr(B+JCO),A(2),2);mu.push_back({{{co,co}},co});wire(B+JX,0,2);f={{B+JX,1},{B+JY,1},{B+JC,1}};break;}
  case OUT:{Op&s=P.op[a[0]];u32 B=256*(o.blk=s.blk);if(s.k==ALU){o.k=OUTA;f=o.j==0?A(0):o.j==1?add(vr(B+JCO),F[P.arg[s.a0+2]],2):vr(B+JAND);a[0]=P.arg[s.a0+2];}else if(s.k==CALL||s.k==NODE){if(o.j>3&&!(s.c>>63))die("out");f=vr(B+(o.j<4?JOUT+o.j:JCUR+o.j-4));}else if(!o.j)o.k=XOR,f=A(0);else if(s.k==FDOT&&o.j<3)f=FX[a[0]][o.j],o.k=XOR,a[0]=s.z+o.j-1;else if(s.k==BITS&&FX[a[0]].size()>o.j)f=FX[a[0]][o.j],o.k=BITS,a[0]=P.arg[s.a0];else die("out of a plain op",i);break;}
  case ZERO:lin.push_back(A(0));break;case PUB:lin.push_back(add(vr(ONE+o.j),A(0)));taken.insert(ONE+o.j);break;}}
 auto opk=[&](u32 s){return sreg[s]<N?P.op[sreg[s]].k:FDOT;};
 // elimination: a fresh value is defined by the first short lin row that names it
 auto cnt=[&](const Fm&x){for(auto&e:x)if(e.first&SY)use[e.first^SY]++;};for(auto&x:lin)cnt(x);for(auto&r:mu){for(auto&p:r.p)cnt(p.first),cnt(p.second);cnt(r.c);}for(auto&r:fd)for(auto&x:r)cnt(x);const u32 LM=5;
 for(u32 L=1;L<=LM+1;L++)for(int ch=1;ch;){ch=0;for(auto&x:lin){if(x.empty()||!(x.back().first&SY))continue;x=nrm(x);u32 n=x.size()-(x.size()&&x[0].first==ONE);if(L>LM?x.size()<2||x[x.size()-2].first&SY||!(x.back().first&SY)||opk(x.back().first^SY)!=GATE:n>L)continue;int b=-1;for(u32 j=0;j<x.size();j++)if(x[j].first&SY){u32 s=x[j].first^SY;if(skind[s]==2&&(x.size()!=2||x[0].second!=1||x[1].second!=1||x[0].first==ONE||x[0].first&SY))continue;if(b<0||use[s]<use[x[b].first^SY])b=j;}
   if(b<0)continue;u32 s=x[b].first^SY;if(n==1&&opk(s)<=BIT&&!skind[s])continue;u64 c=kinv(x[b].second);ch=1;x.erase(x.begin()+b);def[s]=scl(c,x);st[s]=1;x.clear();}}
 // hosts: aux, CUR under no selector, idle adders, block 0, idle blocks
 u32 hb=0,hw=JT-1,nh=0;auto fre=[&](u32 b,u32 w){if(taken.count(b<<8|w))return false;if(w>=JAUX)return true;if(w>=JC||w>=JOUT&&w<JX||w==JLF)return false;if(w>=JX)return !au[b];if(!b)return w<JM||w>=JK;if(!bk[b])return true;return w>=JCUR&&!(bk[b]&2);};
 for(u32 s=0;s<def.size();s++)if(!st[s]){do if(++hw==JT+nw)hw=JT,hb++;while(!fre(hb,hw));NB=std::max(NB,hb+1);def[s]=vr(hb<<8|hw);st[s]=2;nh++;P.host.insert(P.host.end(),{hb*nw+hw-JT,sreg[s],skind[s]>2?skind[s]-1:skind[s]==1});}P.NB=NB;
 // rows: K-rows (deduplicated), packed three a row by left factor
 std::set<Rw>kr;for(auto&x:lin){Fm y=nrm(x);if(y.size())kr.insert({{},y});}for(auto&r:mu){Rw q;u32 nz=0;for(auto&p:r.p){Fm a=nrm(p.first),b=nrm(p.second);if(a.size())q.p.push_back({a,b}),nz+=b.size();}if(!nz)q.p.clear();q.c=nrm(r.c);if(q.p.size()||q.c.size())kr.insert(q);}
 std::set<FR>fo;for(auto&r:fd){for(auto&x:r)x=nrm(x);FR q={2,{pack(&r[0],3)}};for(u32 j=3;j<r.size();j+=6){Ff a=pack(&r[j],3),b=pack(&r[j+3],3);if(a.size()&&b.size())q.s.push_back(a),q.s.push_back(b);}if(q.s.size()==1){for(int j=0;j<3;j++)if(r[j].size())kr.insert({{},r[j]});continue;}if(q.s.size()==3)q={0,{q.s[1],q.s[2],q.s[0]}};else q.s.resize(17);fo.insert(q);}
 vector<FR>out(fo.begin(),fo.end());long nk[3]={};std::map<vector<Fm>,vector<const Rw*>>by;for(auto&r:kr){vector<Fm>a;for(auto&p:r.p)a.push_back(p.first);by[a].push_back(&r);nk[r.p.empty()?1:r.p.size()>1?2:0]++;}
 for(auto&q:by)for(size_t i=0;i<q.second.size();i+=3){int n=std::min<size_t>(3,q.second.size()-i),np=q.first.size();Fm x[3];auto pk=[&](int p){for(int j=0;j<n;j++)x[j]=p<0?q.second[i+j]->c:q.second[i+j]->p[p].second;return pack(x,n);};FR r={np>1?2:!np};if(!np)r.s={pk(-1)};else if(np==1)r.s={pack(&q.first[0],1),pk(0),pk(-1)};else{r.s.resize(17);r.s[0]=pk(-1);for(int p=0;p<np;p++)r.s[1+2*p]=pack(&q.first[p],1),r.s[2+2*p]=pk(p);}out.push_back(r);}
 {long cap=64,n=0;while(cap<NB)cap*=2;cap=getenv("MCAP")&&*getenv("MCAP")?atoi(getenv("MCAP")):4*cap-8;for(auto&r:out)n+=!r.k;for(auto&r:out)if(!r.k&&n>cap)n--,r={2,{r.s[2],r.s[0],r.s[1]}},r.s.resize(17);} // products past MCAP go to dot rows
 vector<u64>v={P.id,0,NB,nw,0,0,1,NB};v.resize(72);long nr[3]={},nz=0;for(int s=0;s<32;s++){int k=s<3?0:s==3?1:s==8||s>15?2:3,j=s<3?s:s<16?0:s<24?2*s-31:2*s-46;vector<u64>pt,e;for(auto&r:out)if(r.k==k){for(auto&x:r.s[j])e.insert(e.end(),{x.col,x.f[0],x.f[1],x.f[2]});pt.push_back(e.size()/4);}if(s==0||s==3||s==8)nr[k]+=pt.size();nz+=e.size()/4;v.push_back(pt.size());v.push_back(e.size()/4);v.insert(v.end(),pt.begin(),pt.end());v.insert(v.end(),e.begin(),e.end());}
 FILE*f=fopen((dir+"/rows.bin").c_str(),"wb");fwrite(v.data(),8,v.size(),f);fclose(f);save(P,(dir+"/program.bin").c_str());f=fopen((dir+"/advice.txt").c_str(),"w");auto pf=[&](u32 i,int k,const Fm&x){Fm y=nrm(x);fprintf(f,"F %u %d %zu",i,k,y.size());for(auto&e:y)fprintf(f," %u %lx",e.first,e.second);fputc(10,f);};
 for(u32 i=0;i<N;i++){u32 k=P.op[i].k;if(k>=TST&&k<=ALU)fprintf(f,"B %u %u\n",i,P.op[i].blk);if(fr[i])pf(i,0,F[i]);for(u32 j=1;j<FX[i].size();j++)pf(i,j,FX[i][j]);}fclose(f);
 printf("ops %u vars %u calls %u adders %u blocks %u nw %u hosts %u | K-rows mul %ld lin %ld dot %ld | file rows mul %ld lin %ld dot %ld entries %ld\n",N,P.nvar,sc,sa,NB,nw,nh,nk[0],nk[1],nk[2],nr[0],nr[1],nr[2],nz);}
