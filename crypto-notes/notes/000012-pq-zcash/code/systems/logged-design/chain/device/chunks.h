// host: chunks of 576 bytes from prover.c > body, stub
static Bytes canon(const PQ&P,const u8*x,u32 g,const u8*o){int K=576,wR=2*P.eta*(P.d+1),mR=wR+15&~15,M2=mR+16*(34*P.s+4*P.s-1);const u8*m3=o+(M2+K-1)/K*K,*h=m3+(16*P.A+K-1)/K*K,*op=h+K+(P.S+8)/9*K,*kt=h+K;Bytes b,st;auto put=[&](const u8*p,int n){b.insert(b.end(),p,p+n);};F(i,3)st.insert(st.end(),h+32+64*i,h+92+64*i);Rec c;if(!Derive(P,x,g,&st[0],c))return b;
 put(h,32);put(h+236,P.port);put(o,wR);F(s,P.s)put(o+mR+16*34*s,288),put(o+mR+16*34*s+304,16*34-304);put(m3,496);put(m3+512,16*P.A-512);auto J=posn(P,c);auto tp=[&](int i){put(kt+i/9*K+i%9*64,64);};
 F(i,P.l){put(op+K*i,32+2*P.rows);put(op+K*i+(35+2*P.rows&~3),256);}int j=0;F(i,P.S)if(j<P.l&&J[j]>>4==i)j++;else tp(i);put(&st[0],180);return b;}
