# check.py honest DIR SO g [hidden] | vector DIR FILE i | link DIR FILE | aes DIR SO : records through a laid circuit; prints the number of false checks
import sys,os,json,random,ctypes as c
k,d=sys.argv[1],os.path.abspath(sys.argv[2]);e=c.CDLL(d+'/libwitness.so');o=(c.c_uint64*3)();assert e.e_open(d.encode(),o);W=(c.c_uint64*o[2])();random.seed(1);R=random.randbytes;B=c.create_string_buffer;H=bytes.fromhex;on=b'\1'+bytes(7)
run=lambda x:e.e_wit(x.ljust(72+o[1],b'\0'),W,0)
if k=='honest':
  so=c.CDLL(os.path.abspath(sys.argv[3]));r=b''
  for i in range(int(sys.argv[4])):sd,m,pk,s=R(32),R(32),B(32),B(o[1]);assert so.ls_hsign(sd+sd[::-1],R(160),m,pk,s) if sys.argv[5:] else (so.ls_key(sd,pk),so.ls_sign(sd,m,s))[1];r+=on+m+pk.raw+s.raw
  print('honest rows, false checks',run(r))
elif k=='vector':x=json.load(open(sys.argv[3]))[int(sys.argv[4])];print('vector fmt',x['fmt'],'net',x['net'][:8],'false checks',run(on+H(x['m'])+(H(x['w']+x['u']+x['c']+x['sig']) if 'w' in x else H(x['pk']+x['sig']))))
elif k=='link':
  x=json.load(open(sys.argv[3]))[0];r=on+H(x['m']+x['pk']+x['s']+x['g']+x['mu']);eq=lambda r:run(r)==0 and bytes(W)[24:56]==H(x['w'])
  print('link word equals the vector',eq(r),'; equal after one changed byte',sum(eq(r[:i]+bytes([r[i]^1])+r[i+1:]) for i in range(40,len(r))),'of',len(r)-40)
else:
  so=c.CDLL(os.path.abspath(sys.argv[3]));b=B(8*521);r=[]
  for i in range(20):so.ls_boxes(R(32),b);r.append(bytes(72)+b.raw)
  print('honest witnesses, false checks',sum(map(run,r)));n=0
  for i in range(72,72+8*521,8):y=r[1][i:i+8];n+=run(r[0][:i]+(y if y!=r[0][i:i+8] else bytes([y[0]^2])+y[1:])+r[0][i+8:])==0
  print('one word changed, accepted',n,'of 521')
