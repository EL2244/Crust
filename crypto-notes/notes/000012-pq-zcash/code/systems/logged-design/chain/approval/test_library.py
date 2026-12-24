# test_library.py file.jsonl : the exports of libap.so against check.py
from check import *;import ctypes as c
v=json.loads(open(sys.argv[1]).readline());H=bytes.fromhex;w=H(v['wire']);l=c.CDLL('./libap.so');b=c.create_string_buffer;l.ap_init(H(v['pid'])+bytes(32),H(v['hm']));o,e=b(80000),b(30000)
print(l.ap_coef(H(v['x']),v['g'],H(v['stub']),o),l.ap_expand(H(v['x']),v['g'],H(v['stub']),w[32:144],w[:32]+w[144:],c.c_size_t(len(w)-112),e))
y=Ty(v['par'],H(v['pid']),H(v['hm']),v['b']);T=y.tests(y.derive(H(v['x']),v['g'],H(v['stub'])));B=y.expand(T,w);t=lambda n,a,k:B[n][a:a+k].tobytes()
print('coef',o.raw[:69120]==y.w.tobytes(),o.raw[71312:71760]==T[6][:,:7].tobytes(),'body',e.raw.startswith(b''.join(t('c%d'%i,0,16+y.nr) for i in range(y.l))+t('rt',56,2048)+t('m2',16,T[8]+104)+t('m3',16,8*y.A)))
I=H(v['in']);Y,p,s=b(48),b(112),b(180);l.ap_vk(I[32:64],Y);l.ap_lk(I[64:96],Y,p);n=l.ap_prove(I[:32],I[128:224],I[32:64],I[64:96],I[96:128],v['g'],s,o);print('prove',n,p.raw==w[32:144],s.raw==H(v['stub']),o.raw[:n]==w[:32]+w[144:])
