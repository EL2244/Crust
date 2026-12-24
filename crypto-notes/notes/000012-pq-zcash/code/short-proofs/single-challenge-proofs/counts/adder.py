# exhaustive test of the three-input adder gate: the count of mismatches with (a+b+c) mod 2^n
import itertools
for n in (1,2,3,4):
  bad=0
  for a,b,c,o in itertools.product(range(1<<n),repeat=4):
    M=(1<<n)-1; s=a^b^c; j=(((a&b)^(a&c)^(b&c))<<1)&M; ci=o^s^j
    g=(((o^j)&(o^s))^ci^(ci>>1))&(M>>1)
    ok=(g==0 and ci&1==0)
    bad+= ok!=(o==(a+b+c)&M)
  print('bits',n,'mismatches',bad)
  assert bad==0
