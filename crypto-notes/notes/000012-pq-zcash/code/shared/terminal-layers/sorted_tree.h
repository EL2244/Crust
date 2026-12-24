// sorted_tree.h: sorted tree of whole 256-bit digests, gap coded. Heights <= jb are positional; above, a node is G(5, h, nonce; L | R) at the least nonce with b_h = min(gv, gw - lg nodes) top zero bits
struct U{u64 w[4];bool operator<(const U&o)const{for(int i=3;i>=0;i--)if(w[i]!=o.w[i])return w[i]<o.w[i];return 0;}bool operator==(const U&o)const{return !memcmp(w,o.w,32);}};
static bool usub(const U&a,const U&b,U&o){u8 c=0;for(int i=0;i<4;i++)c=_subborrow_u64(c,a.w[i],b.w[i],(unsigned long long*)&o.w[i]);return c;}
static bool uadd(const U&a,const U&b,U&o){u8 c=0;for(int i=0;i<4;i++)c=_addcarry_u64(c,a.w[i],b.w[i],(unsigned long long*)&o.w[i]);return c;}
static void usort(U*a,U*t,u64 n,bool par,int z){if(n<4096){sort(a,a+n);return;}int lg=63-__builtin_clzll(n),b1=min(12,lg/2),b2=lg-b1,nt=par?omp_get_max_threads():1;vector<u64>h((size_t)nt<<b1,0),st((1<<b1)+1);
 _Pragma("omp parallel for if(par)") for(int k=0;k<nt;k++)for(u64 i=n*k/nt;i<n*(k+1)/nt;i++)h[((size_t)k<<b1)+(a[i].w[3]<<z>>(64-b1))]++;
 u64 s=0;for(int b=0;b<1<<b1;b++){st[b]=s;for(int k=0;k<nt;k++){u64&x=h[((size_t)k<<b1)+b],c=x;x=s;s+=c;}}st[1<<b1]=n;
 _Pragma("omp parallel for if(par)") for(int k=0;k<nt;k++)for(u64 i=n*k/nt;i<n*(k+1)/nt;i++)t[h[((size_t)k<<b1)+(a[i].w[3]<<z>>(64-b1))]++]=a[i];
 _Pragma("omp parallel if(par)") {vector<u32>c(1<<b2);_Pragma("omp for schedule(dynamic,8)") for(int b=0;b<1<<b1;b++){U*x=t+st[b],*o=a+st[b];u32 m=st[b+1]-st[b],s=0;fill(c.begin(),c.end(),0);for(u32 i=0;i<m;i++)c[x[i].w[3]<<z+b1>>(64-b2)]++;
   for(auto&y:c){u32 z=y;y=s;s+=z;}for(u32 i=0;i<m;i++)o[c[x[i].w[3]<<z+b1>>(64-b2)]++]=x[i];for(u32 i=1;i<m;i++)if(o[i]<o[i-1]){U v=o[i];u32 j=i;for(;j&&v<o[j-1];j--)o[j]=o[j-1];o[j]=v;}}}}
struct Gst{int H,n0,L,r,beta,jb;u64 n;VI zb;vector<array<u32,16>>key;vector<U*>lv;vector<vector<u32>>non;map<u64,vector<vector<Dig>>>blk;
 ~Gst(){for(U*p:lv)free(p);}
 void init(const LP&p,const Forest&f,int L_,int r_,u32*pk){H=f.dep[0];n0=f.dep.size();n=f.n;L=L_;r=r_;beta=min(p.I("Mx",13),H);jb=p.I("jb");if(f.dep.back()!=H||jb>beta-4||p.I("gv",0)>14||BL<88){puts("bad sorted-tree parameters");exit(2);}
  for(int h=0;h<=H;h++)zb.push_back(h>jb?max(0,min(p.I("gv",0),p.I("gw",0)-64+__builtin_clzll((n>>h)-1|1))):0),key.emplace_back(),mkkey(pk,h,key[h].data());}
 u64 cnt(int h){return n>>h;}int sh(int h){return 186+__builtin_clzll(cnt(h))-zb[h];}u64 gm(int h){return (693ULL<<(256-zb[h]-sh(h)))/1000/(cnt(h)+1);}
 U leaf(u64 x,const u8*c){U d;leafHash(key[0].data(),L,r,x,c,&d);return d;}
 u32 least(int h,const U*z,u32 t=0){if(!zb[h])return 0;u64 m[16];memcpy(m+5,z,64);GX<4>x(m);V8 w[4];for(Z y=_mm512_set1_epi64(~0ULL<<64-zb[h]);t<64<<zb[h];t+=16){w[0]=(I8<<32)+TG2(5,h,0,0,t);w[1]=w[0]+(8ULL<<32);gx_g(w,w+1,&x,w+2,w+3);if(unsigned k=_mm512_testn_epi64_mask((Z)w[2],y)|(t+8<64<<zb[h])*_mm512_testn_epi64_mask((Z)w[3],y)<<8)return t+__builtin_ctz(k);}return 0;}
 void build(Enc&E){lv.assign(H+1,0);non.resize(H+1);lv[jb]=amalloc<U>(n>>jb);double t0=now();beta=E.fe->Kb;if(jb>beta-4)exit(2);BTree::low(E,key,n,jb,(Dig*)lv[jb]);
  cntG+=n*(E.ns+1);U*tmp=amalloc<U>(n>>jb);double t1=now();
  for(int h=jb;;){u64 m=n>>h;usort(lv[h],tmp,m,1,zb[h]);if(h==H)break;m/=2;U*c=lv[h++],*o=lv[h]=amalloc<U>(m);int b=zb[h],ch=max<u64>(1,min<u64>(2048,m/96));auto&nn=non[h];if(b)nn.resize(m),cntG+=m<<b;
   _Pragma("omp parallel for schedule(dynamic)") for(u64 i=0;i<m;i+=ch){u32 q[2056],e=min<u64>(ch,m-i),t=0;for(u32 j=0;j<e+8;j++)q[j]=min(j,e-1);
    for(;e>15&&b<7&&t<128;t++){u32 y=0;for(u32 j=0;j<e;j+=16){Z w[26],d[8];U x[16];for(int u=0;u<2;u++){Z*z=w+13*u;for(int l=0;l<8;l++)z[5+l]=LD(c+2*(i+q[min(j+8*u+l,e-1)]));tr8(z+5);*z=_mm512_set1_epi64(TG2(5,h,0,0,t));}gx_n(w,w+13,&gxn_,d,d+4);if(!b&&j+16<=e){dg8(d,o+i+j);dg8(d+4,o+i+j+8);continue;}Z z=_mm512_set1_epi64(~(~0ULL>>b));unsigned k=_mm512_testn_epi64_mask(d[3],z)|_mm512_testn_epi64_mask(d[7],z)<<8;if(k)dg8(d,x),dg8(d+4,x+8);for(u32 l=0;l<16&&j+l<e;l++)if(k>>l&1){o[i+q[j+l]]=x[l];if(b)nn[i+q[j+l]]=t;}else q[y++]=q[j+l];}e=y;}
    for(u32 j=0;j<e;j++){u64 x=i+q[j];u32 y=least(h,c+2*x,t);node1(key[h].data(),c+2*x,y,o+x);if(b)nn[x]=y;}}}free(tmp);if(getenv("VERB"))printf("sorted tree: blocks %.2f s, global levels %.2f s\n",t1-t0,now()-t1);}
 vector<Dig> roots(){return vector<Dig>((Dig*)lv[H],(Dig*)lv[H]+n0);}
 void prep(Enc&E,const vector<u64>&pos){if(jb)BTree::redo(E,key,jb,pos,blk);}
 static void bitsio(bool P,Bits&io,U&u,int a,int b){for(int i=a,k;i<b;i+=k){k=min(b-i,64-i%64);if(P)io.put(u.w[i/64]>>i%64,k);else u.w[i/64]|=(u64)io.get(k)<<i%64;}}
 vector<Dig> walk(bool P,Bits&io,const vector<u64>&pos,const vector<vector<u8>>&col){vector<pair<u64,U>>c;for(size_t i=0;i<pos.size();i++)c.push_back({pos[i],leaf(pos[i],col[i].data())});
  for(int h=0;h<H;h++){if(h<jb){vector<pair<u64,U>>e;for(size_t i=0;i<c.size();i++){u64 x=c[i].first;U z[2];z[x&1]=c[i].second;if(i+1<c.size()&&c[i+1].first==(x^1))z[1]=c[++i].second;else if(P)memcpy(&z[~x&1],&blk[x>>(beta-h)][h][(x^1)&((1<<(beta-h))-1)],32),io.putb((u8*)&z[~x&1],256);else io.getb((u8*)&z[~x&1],256);e.push_back({x/2,{}});node1(key[h+1].data(),z,x/2,&e.back().second);}c=e;continue;}
   if(h==jb)for(auto&x:c)x.first=0;sort(c.begin(),c.end());vector<pair<u64,U>>e;int s=sh(h);u64 m=gm(h);
   for(size_t i=0;i<c.size();i++){U z[2],d=c[i].second,sb,g{};u64 ix=0;if(P){U*a=lv[h];ix=lower_bound(a,a+cnt(h),d)-a;sb=a[ix^1];}bool mg=0,neg;
    if(i+1<c.size()&&c[i+1].first==c[i].first&&(usub(c[i+1].second,d,g),(g.w[3]>>(s-192))<58*m)){if(P)io.put(mg=sb==c[i+1].second,1);else mg=io.get(1);}
    if(mg)sb=c[++i].second,neg=0;else if(P){neg=ix&1;neg?usub(d,sb,g):usub(sb,d,g);io.put(neg,1);io.golomb(g.w[3]>>(s-192),m);bitsio(1,io,g,0,s);}
    else{neg=io.get(1);u64 hi=io.golomb(m);g=U{};g.w[3]=hi<<(s-192);bitsio(0,io,g,0,s);if(hi>>(256-s)||(neg?usub(d,g,sb):uadd(d,g,sb)))throw Reject{"gap range"};}
    z[neg]=d;z[!neg]=sb;node1(key[h+1].data(),z,!P?least(h+1,z):zb[h+1]?non[h+1][ix/2]:0,&d);if(d.w[3]>>63-zb[h+1]>>1)throw Reject{"node work"};e.push_back({c[i].first,d});}c=e;}
  vector<U>t;for(auto&x:c)t.push_back(x.second);if((int)t.size()>n0)throw Reject{"cap"};if(P){for(int i=0;i<n0;i++)if(!count(t.begin(),t.end(),lv[H][i]))bitsio(1,io,lv[H][i],0,256-zb[H]);return {};}
  size_t k=t.size();while((int)t.size()<n0){U u{};bitsio(0,io,u,0,256-zb[H]);if(t.size()>k&&u<t.back())throw Reject{"cap order"};t.push_back(u);}sort(t.begin(),t.end());return vector<Dig>((Dig*)t.data(),(Dig*)t.data()+n0);}};
