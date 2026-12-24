// builder.h: builds the verifier program while it evaluates it
#include "program.h"
static Prog G;static int D,CHL,nbad,ph;static vector<K>val;static vector<int>cmw;static vector<u64>LN_(4096*50);static u8*rec;static std::map<K,u32>kix;static long st_[24][6];
static u32 kx(K c){auto i=kix.find(c);if(i!=kix.end())return i->second;G.kc.push_back(c);return kix[c]=G.kc.size()-1;}
static K ap(int m,K x){K r=0;for(int i=0;i<128;i++)if(x>>i&1)r^=G.mp[128*m+i];return r;}template<class F>static int nmap(F f){for(int i=0;i<128;i++)G.mp.push_back(f(i));return G.mp.size()/128-1;}
static u64 lv(u32 l){return l==NOL?0:LN_[l];}struct Ce{u32 l[4];};static K cv(const Ce&c){return lv(c.l[0])^lv(c.l[1])|(K)(lv(c.l[2])^lv(c.l[3]))<<64;}
struct E{K k=0;vector<std::pair<u32,K>>l;vector<PT>p;E(){}E(K c):k(c){}E(int c):k(c){}bool c()const{return l.empty()&&p.empty();}bool z()const{return c()&&!k;}};
static u32 put(Wire w,K v){G.w.push_back(w);val.push_back(v);cmw.push_back(-1);st_[ph][w.t==1?1:w.t==3?2:0]++;st_[ph][3]+=w.np;st_[ph][4]+=w.nl;st_[ph][5]+=w.nx;return val.size()-1;}static E wr(u32 w){E e;e.l.push_back({w,1});return e;}
static u32 fz(E&a){if(!a.k&&a.p.empty()&&a.l.size()==1&&a.l[0].second==1)return a.l[0].first;Wire w={1};w.k=kx(a.k);w.x0=G.X.size();w.l0=G.L.size();w.p0=G.P.size();K v=a.k;int d=0;
 for(auto&t:a.l){if(t.second==1)G.X.push_back(t.first),w.nx++;else G.L.push_back({t.first,kx(t.second)}),w.nl++;v^=km(val[t.first],t.second);d=std::max(d,(int)G.w[t.first].dep);}for(auto&t:a.p)G.P.push_back(t),w.np++,v^=km(val[t.u],val[t.v]),d=std::max(d,1+std::max(G.w[t.u].dep,G.w[t.v].dep));w.dep=d;u32 i=put(w,v);a=wr(i);return i;}
static E&sh(E&a){if(a.l.size()+2*a.p.size()>1)fz(a);return a;}
static E&operator^=(E&a,E&&b){a.k^=b.k;a.l.insert(a.l.end(),b.l.begin(),b.l.end());a.p.insert(a.p.end(),b.p.begin(),b.p.end());return a;}static E&operator^=(E&a,E&b){return a^=E(sh(b));}
static E operator^(E&&a,E&&b){a^=std::move(b);return std::move(a);}static E operator^(E&a,E&&b){return std::move(b^=a);}static E operator^(E&&a,E&b){return std::move(a^=b);}static E operator^(E&a,E&b){E c(sh(a));return std::move(c^=b);}
// az: asserts that a is zero, as the check named s. In test builds (-DHOOKS), SKIP=s in the environment leaves that check out
static void az(E a,const char*s){if(tenv("SKIP")&&!strcmp(s,getenv("SKIP")))return;if(a.c()){if(a.k)abort();return;}u32 w=fz(a);G.az.push_back(w);if(val[w])nbad++,printf("row false: %s %lx\n",s,(u64)val[w]);}
static std::map<std::array<u32,5>,u32>vix;static E vw(const Ce&c,int m){std::array<u32,5>q={c.l[0],c.l[1],c.l[2],c.l[3],(u32)m};auto i=vix.find(q);if(i!=vix.end())return wr(i->second);Wire w={0};w.map=m;memcpy(w.ln,c.l,16);return wr(vix[q]=put(w,ap(m,cv(c))));}
static Ce cel(u32 w){Ce c;memcpy(c.l,G.w[w].ln,16);return c;}
static u32 hint(u32 s,int op,K f){u32 h=G.nhint++,l=((CHL+h/12)*25+h%12*2)*2;Wire w={3};w.op=op;w.src=s;w.ln[0]=l;w.ln[2]=l+2;w.ln[1]=w.ln[3]=NOL;LN_[l]=f;LN_[l+2]=f>>64;return put(w,f);}
static E&H(E&a){if(a.c())return a;u32 w=fz(a);if(G.w[w].t%3==0&&!G.w[w].map)return a;if(cmw[w]<0){u32 h=hint(w,0,val[w]);cmw[w]=h;az(wr(w)^wr(h),"hint");}return a=wr(cmw[w]);}static E H(E&&a){return H(a);}
static E ml(E&a,E&b){if(a.c()!=b.c()&&b.c())return ml(b,a);if(a.c()){if(!a.k)return E();E r(sh(b));if(a.k!=1){r.k=km(r.k,a.k);for(auto&t:r.l)t.second=km(t.second,a.k);}return r;}u32 u=fz(a),v=fz(b);if(G.w[u].dep>=D||cmw[u]>=0)u=fz(H(a));if(G.w[v].dep>=D||cmw[v]>=0)v=fz(H(b));E r;r.p.push_back({u,v});return r;}
static E operator*(E&a,E&b){return ml(a,b);}static E operator*(E&&a,E&b){return ml(a,b);}static E operator*(E&a,E&&b){return ml(a,b);}static E operator*(E&&a,E&&b){return ml(a,b);}
static E inv(E a){if(a.c())return E(ki(a.k));u32 w=fz(a);E h=wr(hint(w,1,ki(val[w])));az(h*a^E(1),"inverse");return h;}
static E inv2(E&a,E&b){E s=a^b;u32 w=fz(s);E h=wr(hint(w,1,ki(val[w])));az(h*a^h*b^E(1),"inverse");return h;} // 1/(a + b)
static int FM[128];static E fr(E&a,int n){n&=127;if(!n)return sh(a);if(a.c())return E(ap(FM[n],a.k));return vw(cel(fz(H(a))),FM[n]);}// a^(2^n)
