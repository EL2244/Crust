\\ gp -q primecert.gp < /dev/null: prints the steps of the certificates in NistP/Spec/Cert384.lean and Cert521.lean (CERT name, number,
\\ bound for trial division; S a x y q) and a point on each twist (TW).  PARI/GP 2.15.4 with seadata gives these steps.
default(parisizemax,2000000000);
\\ small steps by point counting on random curves; big steps from primecert
step(N)={my(a,b,E,m,f,q,P,x,y);
  while(1, a=random(N); b=random(N); if((4*a^3+27*b^2)%N==0,next);
    E=ellinit([a,b],N); m=ellcard(E); f=factor(m,2^20); q=f[#f~,1]; if(!ispseudoprime(q),next);
    if(q<N && (q-1)^2>4*N && q^3 < 64*N^2, P=ellmul(E,random(E),m/q); if(#P==2 && P[2]!=0, return([a,lift(P[1]),lift(P[2]),q]))))};
chain(N)={my(L=List(),c,s);
  while(N>2^64, c=primecert(N);
    for(i=1,#c, my(n=c[i][1],t=c[i][2],ss=c[i][3],a=c[i][4],P=c[i][5],m=n+1-t,q=m/ss,b=(P[2]^2-P[1]^3-a*P[1])%n,E=ellinit([a,b],n),Q=ellmul(E,P,ss));
      if((q-1)^2<=4*n, s=step(n); listput(L,s); N=s[4]; break);
      listput(L,[a%n,lift(Q[1]),lift(Q[2]),q]); N=q));
  while(N>40000, s=step(N); listput(L,s); N=s[4]);
  [Vec(L),sqrtint(N)]};
out(name,N)={my(c=chain(N)); print("CERT ",name," ",N," ",c[2]); for(i=1,#c[1],my(s=c[1][i]); printf("S 0x%x 0x%x 0x%x 0x%x\n",s[1],s[2],s[3],s[4]))};
setrand(1);
p5=2^521-1; n5=0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409;
b5=0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00;
p3=2^384-2^128-2^96+2^32-1; n3=0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973;
b3=0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef;
out("n521",n5); out("n384",n3); out("t384",2*p3+2-n3); out("t521",(2*p5+2-n5)/(5*7*69697531*635884237));
tw(p,b)={for(x=0,100, my(r=Mod(x^3-3*x-b,p)); if(issquare(r), printf("TW %d 0x%x\n",x,lift(sqrt(r))); break))};
tw(p5,b5); tw(p3,b3);
