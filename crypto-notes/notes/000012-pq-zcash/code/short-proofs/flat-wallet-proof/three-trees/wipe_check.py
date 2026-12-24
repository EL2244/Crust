# wipe_check.py prover circuit pin witnesses program : memory of the resident prover after two proofs; what differs, and whether seed or witness words remain
import sys,subprocess,os,bisect,collections,struct,tempfile
pv,c,s,w,pg=sys.argv[1:6]; h=struct.unpack('4Q',open(c,'rb').read(32)); n=8*(h[2]-h[1])*h[3]; W=open(w,'rb').read(); T=tempfile.mkdtemp()
p=subprocess.Popen([pv,pg,s],stdin=-1,stdout=-1,text=True)
while not p.stdout.readline().startswith('ready'): pass
def run(i):
    k=b''
    if i>=0: k=os.urandom(32); open(T+'/w','wb').write(W[i*n:i*n+n]); open(T+'/k','wb').write(k); p.stdin.write(f'r {T}/w {T}/o {T}/k\n'); p.stdin.flush(); r=p.stdout.readline(); assert r[0]=='0'
    m=open('/proc/%d/mem'%p.pid,'rb',0); o={}
    for l in open('/proc/%d/maps'%p.pid):
        f=l.split(); a,b=[int(x,16) for x in f[0].split('-')]
        if f[1][:2]=='rw': m.seek(a); o[a]=(m.read(b-a),f[5] if len(f)>5 else 'anon%dK'%((b-a)>>10))
    return o,k
Z,_=run(-1); run(2); A,_=run(0); B,k=run(1)
base=int(open('/proc/%d/maps'%p.pid).readline().split('-')[0],16); S=sorted((int(l.split()[0],16)+base,l.split()[-1]) for l in subprocess.run(['nm','-C',pv],capture_output=True,text=True).stdout.split('\n') if l[:1]=='0' and l.split()[1] in 'bBdD'); K=[x[0] for x in S]; D=collections.Counter()
for a,(x,nm) in B.items():
    y=A.get(a,(b'',))[0]
    for o in range(0,len(x),4096):
        if x[o:o+4096]!=y[o:o+4096]:
            for q in range(o,o+4096,16):
                if x[q:q+16]!=y[q:q+16]: D[S[bisect.bisect(K,a+q)-1][1][-28:] if K[0]<=a+q<K[-1] else nm]+=16
print('bytes that differ:',dict(D))
rec=open(T+'/o','rb').read(); w0=set(struct.unpack('%dQ'%(n//8),W[:n])); nd=set(x for x in struct.unpack('%dQ'%(n//8),W[n:2*n]) if x>>40 and x not in w0)-set(struct.unpack('8Q',rec[:64])); nd|=set(struct.unpack('4Q',k)); hit=0; C=set(v for x,_ in Z.values() if len(x)<1<<27 for v in struct.unpack('%dQ'%(len(x)//8),x)) # words present before any proof (constants of the circuit)
for a,(x,nm) in B.items():
    for o in range(0,len(x),1<<20):
        t=x[o:o+(1<<20)]
        if t.count(0)<len(t):
            z=nd&set(struct.unpack('%dQ'%(len(t)//8),t)); hit+=len(z-C)
            if z-C: print(nm,[hex(v) for v in z-C][:4])
print('secret words searched',len(nd),'found',hit); p.stdin.close()
