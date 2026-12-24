// asm mulx/adx field ops for p = 2^254 + c (inputs < p for + -, a < 2^255 and a*b < p*2^256 for *)
#pragma once
static const u64 FC[5]={P0,P1,P3,PI,0};
#define CSUB(a,b,c,d,x,y,z,w) "mov " a "," x "\n mov " b "," y "\n mov " c "," z "\n mov " d "," w "\n sub %[p0]," x "\n sbb %[p1]," y "\n sbb $0," z "\n sbb %[p3]," w "\n cmovnc " x "," a "\n cmovnc " y "," b "\n cmovnc " z "," c "\n cmovnc " w "," d "\n"
static inline __attribute__((always_inline)) F operator+(const F&a,const F&b){F r=a;u64 x,y,z,w;asm("add %[b0],%0\n adc %[b1],%1\n adc %[b2],%2\n adc %[b3],%3\n" CSUB("%0","%1","%2","%3","%4","%5","%6","%7")
 :"+&r"(r.l[0]),"+&r"(r.l[1]),"+&r"(r.l[2]),"+&r"(r.l[3]),"=&r"(x),"=&r"(y),"=&r"(z),"=&r"(w):[b0]"rm"(b.l[0]),[b1]"rm"(b.l[1]),[b2]"rm"(b.l[2]),[b3]"rm"(b.l[3]),[p0]"m"(FC[0]),[p1]"m"(FC[1]),[p3]"m"(FC[2]):"cc");return r;}
static inline __attribute__((always_inline)) F operator-(const F&a,const F&b){F r=a;u64 x,y,z;asm("sub %[b0],%0\n sbb %[b1],%1\n sbb %[b2],%2\n sbb %[b3],%3\n sbb %4,%4\n mov %4,%5\n mov %4,%6\n and %[p0],%4\n and %[p1],%5\n and %[p3],%6\n add %4,%0\n adc %5,%1\n adc $0,%2\n adc %6,%3\n"
 :"+&r"(r.l[0]),"+&r"(r.l[1]),"+&r"(r.l[2]),"+&r"(r.l[3]),"=&r"(x),"=&r"(y),"=&r"(z):[b0]"rm"(b.l[0]),[b1]"rm"(b.l[1]),[b2]"rm"(b.l[2]),[b3]"rm"(b.l[3]),[p0]"m"(FC[0]),[p1]"m"(FC[1]),[p3]"m"(FC[2]):"cc");return r;}
#define ROW0(t0,t1,t2,t3,t4) "mov 0(%[b]),%%rdx\n mulx 0(%[a])," t0 "," t1 "\n mulx 8(%[a]),%[l]," t2 "\n add %[l]," t1 "\n mulx 16(%[a]),%[l]," t3 "\n adc %[l]," t2 "\n mulx 24(%[a]),%[l]," t4 "\n adc %[l]," t3 "\n adc $0," t4 "\n"
#define ROW(o,t0,t1,t2,t3,t4) "mov " o "(%[b]),%%rdx\n xor %k[l],%k[l]\n mulx 0(%[a]),%[l],%[h]\n adox %[l]," t0 "\n adcx %[h]," t1 "\n mulx 8(%[a]),%[l],%[h]\n adox %[l]," t1 "\n adcx %[h]," t2 "\n mulx 16(%[a]),%[l],%[h]\n adox %[l]," t2 "\n adcx %[h]," t3 "\n mulx 24(%[a]),%[l]," t4 "\n adox %[l]," t3 "\n mov $0,%k[l]\n adcx %[l]," t4 "\n adox %[l]," t4 "\n"
#define RED(t0,t1,t2,t3,t4) "mov " t0 ",%%rdx\n imul %[pi],%%rdx\n mulx %[p0],%[l],%[h]\n add %[l]," t0 "\n mulx %[p1],%[l]," t0 "\n adc %[h],%[l]\n adc $0," t0 "\n mov %%rdx,%[h]\n shl $62,%[h]\n shr $2,%%rdx\n add %[l]," t1 "\n adc " t0 "," t2 "\n adc %[h]," t3 "\n adc %%rdx," t4 "\n"
static inline F operator*(const F&a,const F&b){u64 t0,t1,t2,t3,t4,l,h;
 asm(ROW0("%0","%1","%2","%3","%4") RED("%0","%1","%2","%3","%4") ROW("8","%1","%2","%3","%4","%0") RED("%1","%2","%3","%4","%0") ROW("16","%2","%3","%4","%0","%1") RED("%2","%3","%4","%0","%1") ROW("24","%3","%4","%0","%1","%2") RED("%3","%4","%0","%1","%2") CSUB("%4","%0","%1","%2","%3","%[l]","%[h]","%%rdx")
 :"=&r"(t0),"=&r"(t1),"=&r"(t2),"=&r"(t3),"=&r"(t4),[l]"=&r"(l),[h]"=&r"(h):[a]"r"(&a),[b]"r"(&b),"m"(a),"m"(b),[p0]"m"(FC[0]),[p1]"m"(FC[1]),[p3]"m"(FC[2]),[pi]"m"(FC[3]):"rdx","cc");F r={{t4,t0,t1,t2}};return r;}
static inline F sqr(const F&a){return a*a;}
struct Acc{u64 t[9];Acc(){memset(t,0,72);} // lazy sum of products
 inline void mac(const F&a,const F&b){u64 t0,t1,t2,t3,t4,l,h,m0,m1,m2;
  asm(ROW0("%0","%1","%2","%3","%4") "mov %0,%[m0]\n" ROW("8","%1","%2","%3","%4","%0") "mov %1,%[m1]\n" ROW("16","%2","%3","%4","%0","%1") "mov %2,%[m2]\n" ROW("24","%3","%4","%0","%1","%2")
  :"=&r"(t0),"=&r"(t1),"=&r"(t2),"=&r"(t3),"=&r"(t4),[l]"=&r"(l),[h]"=&r"(h),[m0]"=&rm"(m0),[m1]"=&rm"(m1),[m2]"=&rm"(m2):[a]"r"(&a),[b]"r"(&b),"m"(a),"m"(b):"rdx","cc");
  asm("add 0(%[s]),%0\n mov %0,0(%[s])\n adc 8(%[s]),%1\n mov %1,8(%[s])\n adc 16(%[s]),%2\n mov %2,16(%[s])\n adc 24(%[s]),%3\n mov %3,24(%[s])\n adc 32(%[s]),%4\n mov %4,32(%[s])\n adc 40(%[s]),%5\n mov %5,40(%[s])\n adc 48(%[s]),%6\n mov %6,48(%[s])\n adc 56(%[s]),%7\n mov %7,56(%[s])\n adcq $0,64(%[s])\n"
  :"+r"(m0),"+r"(m1),"+r"(m2),"+r"(t3),"+r"(t4),"+r"(t0),"+r"(t1),"+r"(t2),"+m"(t):[s]"r"(t):"cc");}
 F red()const{static const F one={{1,0,0,0}};F lo={{t[0],t[1],t[2],t[3]}},h={{t[4],t[5],t[6],t[7]&(P3-1)}},m;u64 x=t[7]>>62|t[8]<<2;u128 c=(u128)x*P0;m.l[0]=c;c=(c>>64)+(u128)x*P1;m.l[1]=c;m.l[2]=c>>64;m.l[3]=0;return one*lo+h-m;}};
