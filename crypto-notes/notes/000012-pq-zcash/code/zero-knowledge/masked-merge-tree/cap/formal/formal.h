// formal.h: runs the cap's table-building code on indeterminates.
// A field element that is not a constant is a handle to a polynomial over K. Handles have 16 bytes, so the code that only moves elements runs as it is.
// The arithmetic is redirected by macros, which take effect in the headers included after them.
#pragma once
#define FORMAL
#include "batch.h"
#include <map>
#include <unordered_map>
namespace formal{
static const u64 MAGIC=0xf0a5c3965a0f3c69ULL;
struct Term{u32 m; K c;}; struct Node{std::vector<Term> t; K a,b; bool sum;};
static std::vector<std::string> names; static std::vector<bool> bit; static std::map<std::string,u32> ids;
static std::vector<std::vector<u32>> monomials={{}}; static std::map<std::vector<u32>,u32> monomial_ids={{{},0}}; static std::unordered_map<u64,u32> products; static std::vector<Node*> nodes;
static bool is(K a){return (u64)a[1]==MAGIC;}
static u32 monomial(const std::vector<u32>&v){auto[i,fresh]=monomial_ids.try_emplace(v,monomials.size()); if(fresh)monomials.push_back(v); return i->second;}
static u32 times(u32 a,u32 b){if(!a||!b)return a|b; if(a>b)std::swap(a,b); u32&r=products[(u64)a<<32|b]; if(r)return r; std::vector<u32> v,w; auto&x=monomials[a],&y=monomials[b]; std::merge(x.begin(),x.end(),y.begin(),y.end(),std::back_inserter(v));
 for(u32 e:v)if(w.empty()||w.back()!=e||!bit[e])w.push_back(e); u32 m=monomial(w); return products[(u64)a<<32|b]=m;} // a bit is its own square
static void collect(std::vector<Term>&t){std::sort(t.begin(),t.end(),[](auto&a,auto&b){return a.m<b.m;}); size_t n=0; for(auto&e:t)if(n&&t[n-1].m==e.m)t[n-1].c=kx(t[n-1].c,e.c); else{if(n&&kz(t[n-1].c))n--; t[n++]=e;} if(n&&kz(t[n-1].c))n--; t.resize(n);}
static K handle(Node*n){nodes.push_back(n); return _mm_set_epi64x(MAGIC,nodes.size()-1);}
static K make(std::vector<Term>&t){collect(t); if(t.empty())return K0; if(t.size()==1&&!t[0].m)return t[0].c; return handle(new Node{t});}
static const std::vector<Term>&terms(K a){static std::vector<Term> c[4]; static int at; if(!is(a)){auto&o=c[at++&3]; o.clear(); if(!kz(a))o.push_back({0,a}); return o;} Node*n=nodes[a[0]]; if(!n->sum)return n->t;
 std::vector<K> todo={n->a,n->b}; while(!todo.empty()){K x=todo.back(); todo.pop_back(); if(!is(x)){if(!kz(x))n->t.push_back({0,x}); continue;} Node*y=nodes[x[0]]; if(y->sum)todo.push_back(y->a),todo.push_back(y->b); else n->t.insert(n->t.end(),y->t.begin(),y->t.end());}
 collect(n->t); n->sum=0; return n->t;}
static K var(const std::string&s,bool b=0){auto[i,fresh]=ids.try_emplace(s,names.size()); static std::vector<K> h; if(fresh){names.push_back(s); bit.push_back(b); std::vector<Term> t={{monomial({i->second}),K1}}; h.push_back(make(t));} return h[i->second];}
template<class...A> static std::string name(const char*s,A...a){std::string o=s; ((o+="."+std::to_string(a)),...); return o;}
static K add(K a,K b){if(!is(a)&&!is(b))return kx(a,b); if(kz(a))return b; if(kz(b))return a; auto big=[](K x){return is(x)&&(nodes[x[0]]->sum||nodes[x[0]]->t.size()>24);};
 if(big(a)||big(b))return handle(new Node{{},a,b,1}); std::vector<Term> t=terms(a); auto&u=terms(b); t.insert(t.end(),u.begin(),u.end()); return make(t);}
static K mul(K a,K b){if(!is(a)&&!is(b))return sm(a,b); if(kz(a)||kz(b))return K0; std::vector<Term> t; auto&x=terms(a),&y=terms(b); for(auto&e:x)for(auto&f:y)t.push_back({times(e.m,f.m),kz(kx(e.c,K1))?f.c:kz(kx(f.c,K1))?e.c:sm(e.c,f.c)}); return make(t);}
struct Lanes{K e[64]; Lanes(){memset(e,0,1024);} Lanes(const KV*a){kv2aos(a,e);} void to(KV*o){aos2kv(e,o);}};
static void km(const KV*a,const KV*b,KV*o){Lanes x(a),y(b); for(int i=0;i<64;i++)x.e[i]=mul(x.e[i],y.e[i]); x.to(o);}
static void ka(KV*o,const KV*a){Lanes x(o),y(a); for(int i=0;i<64;i++)x.e[i]=add(x.e[i],y.e[i]); x.to(o);}
static void kma(const KV*a,const KV*b,KV*o){KV t; formal::km(a,b,&t); formal::ka(o,&t);}
static void kms(const KV*a,K s,KV*o){Lanes x(a); for(K&e:x.e)e=mul(e,s); x.to(o);}
static void sex(K s,SE*o){memcpy(o,&s,16);} static K of(const SE*e){return _mm_loadu_si128((const K*)e);} static void kse(const KV*a,const SE*e,KV*o){formal::kms(a,of(e),o);}
static K hs(const KV*a){Lanes x(a); K s=K0; for(K e:x.e)s=add(s,e); return s;}
static void dots(const V*v,long sv,const SE*s,long ss,int n,V*o){KV a,t; k0(&a); for(int i=0;i<n;i++)formal::kms((const KV*)(v+i*sv),of(s+i*ss),&t),formal::ka(&a,&t); *(KV*)o=a;}
static void dotv(const KV*a,const KV*b,int n,KV*o,long sb=16){KV s; k0(&s); for(int i=0;i<n;i++)formal::kma(a+i,(const KV*)(b->p+i*sb),&s); *o=s;}
// Folding along the rows is kept formal: against ROWS, a vector of weights gives the indeterminate row.j, and weights[j] keeps the vector
static const KV*ROWS; static std::vector<Lanes> weights;
static K dotk(const KV*a,const KV*b,int n,long sb=16){if(b==ROWS){static std::map<std::string,int> seen; auto[i,fresh]=seen.try_emplace(std::string((char*)a,1024),weights.size()); if(fresh)weights.push_back(Lanes(a)); return var(name("row",i->second));} KV s; formal::dotv(a,b,n,&s,sb); return formal::hs(&s);}
static void put(const KV*x,K s,int n,K*o){for(int i=0;i<n;i+=64){KV t; formal::kms(x+i/64,s,&t); kv2aos(&t,o+i);}}
template<int N> static void muly(const KV*a,KV*o){formal::kms(a,tau(N/2),o);}
static K kg(K a,u8 c){return mul(a,k64(c));} static K kb16(K a,u16 c){return mul(a,k64(c));}
// Oracle answers. Kilobyte k of the answer to round i holds the indeterminates ci.k.0 to ci.k.63, laid out as its reader takes them: in planes, or one after another
static void fill(const Coin*c,void*o,int k,bool in_planes){Lanes x; for(int i=0;i<64;i++)x.e[i]=var(name("c",c->m[0],k,i)); if(in_planes)x.to((KV*)o); else memcpy(o,x.e,1024);}
template<class T> static void cx(const Coin*c,T*o,size_t n,int k=0){int planes=std::is_same_v<T,C2>?7:std::is_same_v<T,K>||std::is_same_v<T,KV>?0:5; for(int i=0;1024*i<n;i++)fill(c,(u8*)o+1024*i,k+i,i<planes);}
static void cs(const Coin*c,K*o,int k=1){for(int i=0;i<4;i++)o[i]=var(name("s",c->m[0],k,i));}
static std::string of_var(K s){auto&t=terms(s); if(t.size()!=1||monomials[t[0].m].size()!=1)abort(); return names[monomials[t[0].m][0]];}
static void show(FILE*f,K a){for(auto&e:terms(a))fprintf(f," %u:%llx:%llx",e.m,e.c[1],e.c[0]);}
static void legend(FILE*f){for(size_t i=0;i<names.size();i++)fprintf(f,"var %zu %s\n",i,names[i].c_str()); for(size_t i=0;i<monomials.size();i++){fprintf(f,"mono %zu",i); for(u32 v:monomials[i])fprintf(f," %u",v); fputs("\n",f);}}
}
#define kx formal::add
#define sm formal::mul
#define km formal::km
#define ka formal::ka
#define kma formal::kma
#define kms formal::kms
#define sex formal::sex
#define kse formal::kse
#define hs formal::hs
#define dots formal::dots
#define dotv formal::dotv
#define dotk formal::dotk
#define muly formal::muly
#define kg formal::kg
#define kb16 formal::kb16
#define cx formal::cx
#define cs formal::cs
static void formal_put(const KV*x,K s,int n,K*o){formal::put(x,s,n,o);}
#define put formal_put
#include "world.h"
#include "algebra.h"
using formal::var; using formal::name;
// Powers of a challenge and Lagrange values at it are indeterminates of their own
static Vec formal_powers(K s,int n){if(!formal::is(s))return powers(s,n); Vec p(n); for(int i=0;i<n;i++)p[i]=i?var(name(("pow."+formal::of_var(s)).c_str(),i)):K1; return p;}
static Vec formal_lagrange(K s,int n){if(!formal::is(s))return lagrange(s,n); Vec p(n); for(int i=0;i<n;i++)p[i]=var(name(("lag."+formal::of_var(s)).c_str(),n,i)); return p;}
#define powers formal_powers
#define lagrange formal_lagrange
#include "folds.h"
#define tilde(k,x,y) var(name(("tilde."+formal::of_var(y)).c_str(),k,b))
static void formal_folds(FinalFolds&f,int contents,int batches){for(int i=0;i<contents;i++)f.content.push_back(var(name("fold.content",i))); for(int i=0;i<batches;i++)f.batch.push_back(var(name("fold.batch",i))); for(int i=0;i<SW;i++)f.sw[i]=var(name("fold.sw",i));}
#define final_folds(p,r,f) formal_folds(f,x.contents(),x.batches())
#define point_of(a,b)
// The statement: every public bit and word is an indeterminate
struct Bit{K v;}; static K IF(Bit b,K x){return sm(b.v,x);} static Bit bit_var(const std::string&s){return {var(s,1)};} static Bit position_bit(const Values&,int e){return bit_var(name("sw.position",e));}
struct Statement{const World*w; const Records*r; u8 type[32],digest[32]; int n,table;
 int batches()const{return table;} int contents()const{return n;}
 Bit past_table(int k)const{return bit_var(name("past",k));} Bit in_table(int k)const{return {kx(past_table(k).v,K1)};} Bit listed(int i)const{return i<n?bit_var(name("listed",i)):Bit{K0};} Bit named(int i)const{return i<n?bit_var(name("named",i)):Bit{K0};}
 Bit first(int k,int i)const{return bit_var(name("first",k,i));} Bit up_size(int k,int i)const{return bit_var(name("up",k,i));} Bit height_1(int k,int i)const{return bit_var(name("height1",k,i));} Bit past_depth(int k,int i)const{return bit_var(name("deep",k,i));}
 K top()const{K s=K0; for(int i=0;i<9;i++)s=kx(s,IF(bit_var(name("top",i)),basis(i))); return s;} K size_height(int k,int c)const{return var(name("pattern",k,c));}
 K root(int k,int p)const{return var(name("root",k,p));} K d1(int i,int p)const{return var(name("d1",i,p));} K batch_label(int k,int h)const{return var(name("lab",k,h));} K content_label(int i,int h)const{return var(name("label",i,h));}
 K window(int e,int k)const{return var(name("window",e,k));} K anchor(int e)const{return var(name("anchor",e));}};
static K port_word(const u8*,int p,int n){K s=K0; for(int i=0;i<n;i++)s=kx(s,sm(var(name("port",p+i)),tau(2*i))); return s;}
static K key_abscissa(u32 i){return var(name("ex",i));}
