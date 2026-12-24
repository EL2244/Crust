# honest.py DIR SO g : g honest signatures through the laid rows; prints the number of false checks
import sys,ctypes as c,os
d,so,g=sys.argv[1],c.CDLL(os.path.abspath(sys.argv[2])),int(sys.argv[3]);e=c.CDLL(d+'/libwitness.so');o=(c.c_uint64*3)();assert e.e_open(d.encode(),o);SL=o[1];W=(c.c_uint64*o[2])();r=b''
for i in range(g):
  sd,m=os.urandom(32),os.urandom(32);pk=c.create_string_buffer(32);s=c.create_string_buffer(SL);assert so.ls_hsign(sd+sd[::-1],os.urandom(192),m,pk,s) if os.environ.get('HID') else (so.ls_key(sd,pk),so.ls_sign(sd,m,s))[1];r+=(1).to_bytes(8,'little')+m+pk.raw+s.raw
print('bad',e.e_wit(r,W,0))
