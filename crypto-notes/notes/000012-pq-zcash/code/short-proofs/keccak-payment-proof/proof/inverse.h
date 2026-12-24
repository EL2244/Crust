static K8 FR[4][16];
IN K sqr(K a){return kred(_mm_clmulepi64_si128(a,a,0),_mm_setzero_si128(),_mm_clmulepi64_si128(a,a,17));}
static void initinv(){for(int t=0;t<4;t++)for(int i=0;i<128;i++){K x=_mm_setzero_si128();x[i/64]=1ULL<<(i%64);for(int j=0;j<64>>t;j++)x=sqr(x);put(FR[t][i/8],i%8,x);}}
IN K frob(int t,K x){Z l[2]={},h[2]={};for(int i=0;i<16;i++){__mmask8 k=(u64)x[i/8]>>8*(i%8);l[i&1]=_mm512_mask_xor_epi64(l[i&1],k,l[i&1],FR[t][i].l);h[i&1]=_mm512_mask_xor_epi64(h[i&1],k,h[i&1],FR[t][i].h);}Z a=l[0]^l[1],b=h[0]^h[1];return hx(_mm512_unpacklo_epi64(a,b)^_mm512_unpackhi_epi64(a,b));}
static K inv(K x){K p=frob(0,x);x=mul(x,p);for(int t=1;t<4;t++){K c=frob(t,x);x=mul(x,c);p=mul(p,c);}for(int e=4;e;e/=2){K c=x;for(int j=0;j<e;j++)c=sqr(c);x=mul(x,c);p=mul(p,c);}return p;}
