\\ derive.gp: read after setting lam, b0, ex (signed exponents), lf (prime factors of l).  Prints one JSON object.
t=b0+sum(i=1,#ex,sign(ex[i])*Y^abs(ex[i]));
rel(f,d)={my(g=lift(Mod(f*subst(f,Y,-Y),Y^d+1))); sum(i=0,d/2-1,polcoef(g,2*i,Y)*Y^i)};
cof(f,d)=if(d==1,1,lift(Mod(subst(f,Y,-Y)*subst(cof(rel(f,d),d/2),Y,Y^2),Y^d+1)));
p=polresultant(Y^256+1,t,Y); l=prod(i=1,#lf,lf[i]); g=(p-1)/l; if(l*g!=p-1,error("l"));
sm=factor(g,2^20); C=sm[#sm~,1]; sm=sm[1..#sm~-1,]; s=g/C;
if(!isprime(p)||!isprime(C)||!vecmin(apply(isprime,lf))||vecmin(lf)<2^20||l<2^lam||g<2^(2*lam)||s>=2^24||(l*s)^3<=p,error("shape"));
h=gcd(Mod(1,p)*t,Mod(1,p)*(Y^256+1)); if(poldegree(h)!=1,error("gcd")); y0=lift(-polcoef(h,0)/polcoef(h,1));
q(x)=Str("\"",x,"\"");
vec(f,d)=Str("[",strjoin(vector(d,i,Str(polcoef(f,i-1,Y))),","),"]");
vecs(f,d)=Str("[",strjoin(vector(d,i,q(polcoef(f,i-1,Y))),","),"]");
r3(x)=Strprintf("%.3f",x);
ring(f,d)={my(tp=cof(f,d),y=lift(Mod(y0,p)^(256/d)),em=vector(d,j,abs(subst(f,Y,exp(I*Pi*(2*j-1)/d)))));
 if(lift(Mod(f*tp,Y^d+1))!=p||subst(f,Y,Mod(y,p))!=0||Mod(y,p)^d!=-1,error("ring"));
 Str(q(d),":{\"t\":",vec(f,d),",\"l2_squared\":",norml2(Vec(f)),",\"l2\":",r3(sqrt(norml2(Vec(f)))),",\"l1\":",normlp(Vec(f),1),",\"s1\":",r3(vecmax(em)),",\"smin\":",r3(vecmin(em)),",\"y0\":",q(y),",\"t_prime\":",vecs(tp,d),"}")};
gen=2; F=concat(concat(sm[,1]~,lf),[C]); while(vecmin(apply(r->Mod(gen,p)^((p-1)/r)!=1,F))==0,gen++);
t128=rel(t,256); t64=rel(t128,128); t32=rel(t64,64);
print("{\"lambda\":",lam,",\"b0\":",b0,",\"signed_exponents\":",ex,",\"p\":",q(p),",\"p_hex\":",q(Strprintf("%x",p)),",\"log2_p\":",r3(log(p)/log(2)),",\"l\":",q(l),",\"log2_l\":",r3(log(l)/log(2)),",\"l_factors\":[",strjoin(apply(q,vecsort(lf)),","),"],\"g\":",q(g),",\"log2_g\":",r3(log(g)/log(2)),",\"g_small_factors\":[",strjoin(vector(#sm~,i,Str("[",sm[i,1],",",sm[i,2],"]")),","),"],\"g_small\":",s,",\"g_large_prime\":",q(C),",\"log2_g_large_prime\":",r3(log(C)/log(2)),",\"least_primitive_root\":",gen,",\"rings\":{",ring(t,256),",",ring(t128,128),",",ring(t64,64),",",ring(t32,32),"}}");
