// bit packing; public parameters by table
static u8*put(u8*o,const u32*v,size_t n,int b,int sh){u64 a=0;int c=0;for(size_t i=0;i<n;i++){a|=(u64)(v[i]>>sh)<<c;for(c+=b;c>=8;c-=8)*o++=a,a>>=8;}if(c)*o++=a;return o;}
static const u8*get(const u8*o,u32*v,size_t n,int b,int sh){u64 a=0;int c=0;for(size_t i=0;i<n;i++){for(;c<b;c+=8)a|=(u64)*o++<<c;v[i]=(u32)(a&(1ULL<<b)-1)<<sh;a>>=b;c-=b;}return o;}
static int ubits(size_t R){int b=24;for(size_t x=N;x<R;x*=4)b++;return b;}
static Pub*pubs(const u32*par,u32 tag,size_t R,int srv){static struct{u32 t;size_t R;int s;Pub*p;}c[256];static int n;if(!n&&!CD[0])init(),gini();for(int i=0;i<n;i++)if(c[i].t==tag&&c[i].R==R&&c[i].s>=srv)return c[i].p; // the cache ignores par, so a process can use only one public seed
 u32 s[8];xof(s,32,par,9,tag,R);Pub*p=pub(s,R,srv),*k=pub(par,N,0);memcpy(p->k1,k->k1,sizeof p->k1);memcpy(p->k2,k->k2,sizeof p->k2);free(k->a);free(k);c[n].t=tag;c[n].R=R;c[n].s=srv;return c[n++].p=p;}
static void ykey(vd(*yk)[N],Qry**q,int m){for(int k=0;k<TD;k++){for(int i=0;i<N;i++){vd x={0};for(int l=0;l<m;l++)x[l]=q[l]->y1[k*N+i];yk[k][i]=x;}ntt(yk[k]);for(int i=0;i<N;i++)yk[k][i]=rd(yk[k][i]);}}
