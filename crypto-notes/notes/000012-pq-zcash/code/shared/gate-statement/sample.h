// Seeded generator and random witnesses of the benchmark statement.
static u64 rs=88172645463325252ULL;static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x9E3779B97F4A7C15ULL;}static K rk(){return K{(long long)rn(),(long long)rn()};}
static void rows(Wit&w){for(int l=0;l<2;l++)if(w.tau[l]){int p=w.row[l],c=w.col[l];put(Tb(p,c/8),c%8,OUT(19+11*l,1));tx(p,c)=pi_(0,OUT(19+11*l,0))[0];}}
static void mkw(Wit&w,Pub&x,int t0,int t1){for(size_t i=0;i<sizeof w/8;i++)((u64*)&w)[i]=rn();w.ak[1][1]=(u64)w.ak[1][1]>>8|1ULL<<56;w.tau[0]=t0;w.tau[1]=t1;for(int l=0;l<2;l++){int p=rn()&1;for(int i=0;i<10;i++)p|=rn()%3<<(1+2*i);w.pos[l]=p;w.row[l]&=w.tau[l]?63:0;w.col[l]=rn()%160;w.v[l]=w.tau[l]?rn()>>13:0;}
 u64 s=w.v[0]+w.v[1],fee=s?rn()%1000000:0;w.v[2]=(s-fee)/2;w.v[3]=s-fee-w.v[2];x.misc=K{(long long)fee,7};x.sighash[0]=rk();gen(w,x);
 rows(w);x.tab[0]=rk();}
