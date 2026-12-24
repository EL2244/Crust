# verify.py file.jsonl [flips] [libapproval.so]: Derive, Unpack and Check from their definitions (tower arithmetic, inverses, library hashes)
import sys,os;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../../../systems/logged-design/chain/approval')
from check import *
def inv(a):
    r=mul(a,a);x=r
    for _ in range(126):x=mul(x,x);r=mul(r,x)
    return r
def prod(a):
    while len(a)>1:a=np.concatenate([mul(a[:len(a)//2],a[len(a)//2:len(a)//2*2]),a[len(a)//2*2:]])
    return a[0]
dB=lambda I:EX[np.array([LG[OM[I[I!=i]^i]].sum()%65535 for i in I])]  # prod of (om i + om j), j != i
n,nw,gr,RT=rel(3,7);TJ=[0,8]*4+list(range(16));D=np.arange(n).reshape(4,-1);Zd=np.concatenate([dB(d) for d in D]);XI=np.arange(4096,4647);Td=dB(XI);NS=31<<51
def hh(w,d):d=d.ljust(-(-(len(d)+8)//136)*136-8,b'\0');hh.n+=len(d)//136+1;return TS.new(data=d+w.to_bytes(7,'little'),domain=31).read(64)
hh.n=0
def NB(z,m):
    N=np.ones(m,U)
    for b in range(6):k=np.arange(m)>>b&1>0;N[k]=bm(N[k],OM[z>>b])
    return N
def cop(Jn):
    op={(h,p>>h) for p in Jn for h in range(6)};return op,sorted([(h,y) for h in range(6) for y in range(1024>>h) if(h,y) not in op and(h==5 or(h+1,y>>1) in op)],key=lambda a:a[1]<<a[0])
class Rc:
  def __init__(s,pid,hm,m,g,stub,cap,bound):
    s.ty=G('ty s',u32(71,32,5,29,4,23,3,60,4,cap,bound)+pid[:32]+hm+pid[32:],0);s.cap=cap;mu=Ls(hm);s.m,s.g=m,g;s.d=d=[stub[60*i:60*i+60] for i in range(3)];lk=bytes(32);co=[]
    for i in range(3):q=GG('q a',(s.ty+m+lk+u32(i+1,g,0,0,0,0,0,0)+b''.join(y.ljust(64,b'\0') for y in d[:i+1]))[:-4],64*264);lk=q[32:64];co.append(q[64:])
    s.lk=lk;s.Ga=sy(co[0][:350]);r=Ls(co[0][350:398]);c=Ls(co[1][:928]);th,ep,s.ze=c[:3],c[3:27],c[27:];s.la=Ls(co[2][:464]);s.J=list(range(29));s.dr=bound+1
    for t in range(1,bound+1):
        x=int.from_bytes(q[64*(8+t):64*(9+t)],'little');j=list(dict.fromkeys(x>>10*i&1023 for i in range(51)))[:29]
        if len(j)==29 and len(cop(j)[1])<=cap:s.J=sorted(j);s.dr=t;break
    t=r
    for j in(64,32,16):t=t^fr(t,j)
    r[:,4]^=bm((t[:,0]^np.arange(1,4))&3,bi(256));f=r[:,None]^up(OM[:n]);K=inv(sc(f,Zd));Z=np.array([[prod(f[i,d]) for d in D] for i in range(3)]);s.zk=mul(K,Z[:,np.arange(n)//528]);f=r[:,None]^up(OM[XI]);T=np.array([prod(a) for a in f]);Ui=mul(inv(sc(f,Td)),T[:,None])
    rho=[T]
    for _ in range(6):rho.append(mul(rho[-1],r))
    s.rho=rho=np.array(rho).swapaxes(0,1);W=[r];N=np.tile(ONE,(3,24,1))
    for b in range(5):k=np.arange(24)>>b&1>0;N[:,k]=mul(N[:,k],W[b][:,None]);W.append(mul(W[b],W[b])^W[b])
    sm=lambda a:X(mul(a,th[:,None]));La=sm(K);Y=cj(La);s.de=np.array([mul(ep[t],cj(th)[TJ[t]]) for t in range(24)]).swapaxes(0,1);gw=np.zeros((nw+1,8),U);gw[:n]=X([mul(ep[8+j],cj(sc(La,GA[j%8]))[j]) for j in range(16)])
    fw=np.zeros((n+160,8),U);p=np.arange(n)//528;fw[:n]=sc(mul(ep[2*p],La)^mul(ep[2*p+1],Y[8])^mul(ep[15],Y[7])^mul(ep[23],Y[15]),C);tau=sc(KA[np.arange(16)//2],[C,C<<8]*8)
    for i,a,b in gr:y=X(mul(th,rho[:,i]));y=mul(y if a<0 else mul(y,mu[a]),tau);fw[n+16*b:n+16*b+16]^=mul(ep[8],y)^mul(ep[16],cj(y)[8])
    np.bitwise_xor.at(gw,RT[1],sc(fw[RT[0]],RT[2]));w=np.zeros((2192,8),U);w[:1088]=sc(gw[0:nw:2],0x121)^gw[1:nw:2];s.c0=sc(gw[nw],256);y=cj(sm(N));w[1088:1640]=np.concatenate([mul(ep[t],y[TJ[t]]) for t in range(24) if t!=8]);w[1640:2191]=mul(ep[8],sm(Ui));s.w0=w;s.mu=mu
    y=np.array([mul(s.de[:,8+j,None],cj(sc(s.zk,AL[j%8]))[j]) for j in range(16)]);s.wg=(sc(y[:,:,0::2],0x121)^y[:,:,1::2]).reshape(16,3,4,264,8).transpose(2,1,0,3,4)  # w^(p,s,j) on cells 264p..
    s.Lg=lagB(OM[:16],OM[np.array(s.J)+32])
  def cols(s,B):  # for each column: P_r(z) l_c(z) by cell; V + M0 + W_4 M1 + sum w0 P; the fit of R's bracket
    R=sy(B['m2'][:2070]).reshape(45,23);V=Ls(B['m3']);H=s.Ga[np.arange(23)[:,None]+np.arange(153)]
    for i,p in enumerate(s.J):c=sy(B['lf'][i][32:]);N=NB(p+32,61);e=bm(c[:137,None],s.Lg[i]).ravel();yield e,X(sc(V,N))^c[145:153]^bm(c[137:145],N[16])^X(sc(s.w0,e)),c[153:]^X(sc(R,N[:45]))^X(bm(H,c[:153]),1)
  def unpack(s,w):
    op,cp=cop(s.J)
    if len(w)!=13616+64*s.cap or any(w[13616+64*len(cp):]):return
    q=np.insert(Ls(w[2214:3318]).reshape(3,23,8),8,0,1);q[:,8]=X([fr(q[:,8+j],j) for j in range(16)])^X(mul(s.rho,Ls(w[32:144])),1);g=np.array(cj(q[:,0:8:2]^fr(q[:,1:8:2],8))).transpose(2,1,0,3)
    B=dict(key=w[:32],rk=w[32:144],m2=w[144:2214]+bytes(10)+q.tobytes()+g.tobytes(),m3=w[3318:3558]+(s.c0^X(mul(s.de,q),(0,1))).tobytes()+w[3558:4278],lf=[w[4278+322*i:][:322]+bytes(62) for i in range(29)]);wg=X(mul(s.wg,g[:,:,:,None]),(1,2)).reshape(-1,8)
    B['lf']=[l[:322]+(y^X(sc(wg,e[:1056]))).tobytes()+l[338:] for l,(e,y,_) in zip(B['lf'],s.cols(B))];B['lf']=[l[:338]+y.tobytes() for l,(_,_,y) in zip(B['lf'],s.cols(B))];return s.tree(B,w)
  def tree(s,B,w):
    op,cp=cop(s.J);t={a:w[13616+64*i:][:64] for i,a in enumerate(cp)}
    for h,y in sorted(op):t[h,y]=hh(29<<51|h,t[h-1,2*y]+t[h-1,2*y+1]) if h else hh(28<<51,B['lf'][s.J.index(y)])
    B['nd']=[t[h,p>>h&~1]+t[h,p>>h|1] for p in s.J for h in range(5)];B['subroots']=b''.join(t[5,y] for y in range(32));return B
  def check(s,B):
    bad=set();hh.n=0;t=lambda n,c:c and bad.add(n);t('fixed',any(B['m2'][2070:2080]))
    for i,p in enumerate(s.J):
        a=hh(28<<51,B['lf'][i])
        for h in range(5):x=B['nd'][5*i+h];t('link',a!=x[64*(p>>h&1):][:64]);a=hh(29<<51|h+1,x)
        t('link',a!=B['subroots'][64*(p>>5):][:64])
    c=hh(30<<51|s.g<<36|1<<32,B['key']+s.m+hh(NS|5<<40,B['rk']+B['subroots']));t('digest',c[:60]!=s.d[0])
    for i in(2,3):c=hh(30<<51|i<<32,c+hh(NS|6<<40|i,s.m+B['m%d'%i]));t('digest',c[:60]!=s.d[i-1])
    q=Ls(B['m2'][2080:3232]).reshape(3,24,8);g=Ls(B['m2'][3232:]).reshape(4,3,16,8);br=np.array([g[:,:,0]^(fr(g[:,:,j],j) if j else(q[:,0:8:2]^fr(q[:,1:8:2],8)).swapaxes(0,1)) for j in range(16)])
    t('T1',(X(mul(mul(s.ze[12:28,None,None],s.ze[:12].reshape(4,3,8)),br),(0,1,2))^X(mul(s.ze[28:],X([fr(q[:,8+j],j) for j in range(16)])^X(mul(s.rho,Ls(B['rk'])),1)))).any());t('T3',(s.c0^X(mul(s.de,q),(0,1))^Ls(B['m3'])[15]).any());x=a=0
    for l,(e,y,r) in zip(s.la,s.cols(B)):t('fit R',r.any());x=x^mul(l,y);a=a^sc(l,e[:1056])
    t("T4'",(x^X(mul(g,X(mul(s.wg,a.reshape(4,1,1,264,8)),3)),(0,1,2))).any());return sorted(bad)
if __name__=='__main__':
  H=bytes.fromhex;random.seed(1)
  for k,ln in enumerate(open(sys.argv[1])):
    v=json.loads(ln);I,w,pid=H(v['in']),H(v['wire']),H(v['pid']);y=Rc(pid,H(v['hm']),I[96:128],v['g'],H(v['stub']),v['cap'],v['bound']);B=y.unpack(w);bad=y.check(B);sd=H(v['seed'])+pid[:32]+I[192:224]
    Ek=lambda k,n:Ls(AES.new(k,1).encrypt(b''.join(bytes([j&1,0,0,0,j>>1&1,0,0,0,j>>2]+[0]*7) for j in range(n))));Y=Ek(G('zn',sd,0),3);Y[2,7]&=255;rk=b''.join((Ek(I[64:96],7)[j]^X(mul(y.mu[j:j+3],Y))).tobytes() for j in range(7))==B['rk']
    tk=G('tk',G('tn',sd,0)+(y.ty+I[32:228]).ljust(256,b'\0'),0);K=lambda a:TS.new(data=tk.ljust(128,b'\0')+(NS|8<<40|a).to_bytes(7,'little'),domain=31).read(128);rk&=K(8192)[:32]==B['key'] and all(K(4096+p//4)[32*(p&3):][:32]==l[:32] for p,l in zip(y.J,B['lf']))
    print('false prover %d'%v['bad'] if v['bad'] else 'honest prover','ty',y.ty==H(v['ty']),'rk, key, salts by libraries',rk,'draws',y.dr,v['draws'],'nc',len(cop(y.J)[1]),v['nc'],'wire taken',not bad,'C',v['ok'],bad,'calls',hh.n,*(('own body fails',y.check(y.tree(dict(B,m2=H(v['m2']),m3=H(v['m3']),lf=[H(v['lf'])[384*i:][:384] for i in range(29)]),w)),'C bits',v['body']) if v['bad'] else()),flush=1)
    if len(sys.argv)>2 and not k:
        a=b=0;m=int(sys.argv[2]);fl=lambda x,i:x[:i]+bytes([x[i]^1<<random.randrange(8)])+x[i+1:]
        for lo,hi in[(0,144),(144,2214),(2214,3318),(3318,4278),(4278,13616),(13616,len(w)),(len(w)-1,len(w))]*m:E=y.unpack(fl(w,random.randrange(lo,hi)));a+=bool(E) and not y.check(E)
        for nm,lo,hi in[('m2',0,2070),('m2',2080,3232),('m2',3232,6304),('m3',0,976),('lf',32,384)]*m:i=random.randrange(lo,hi);b+=not set(y.check(dict(B,**{nm:fl(B[nm],i) if nm!='lf' else [fl(B[nm][0],i)]+B[nm][1:]})))-{'link','digest'}
        print(' wire flips taken',a,'of',7*m,'; body flips passing the field tests',b,'of',5*m)
        if len(sys.argv)<4:continue
        import ctypes as c;l=c.CDLL(sys.argv[3]);b=c.create_string_buffer;l.ap_init(pid,H(v['hm']));o,e,s=b(150000),b(40000),b(180);A=I[96:128],v['g'],H(v['stub']);u=w[:32]+w[144:];da=np.array([sc(y.de[:,8+j],bp(AL[j%8],-j)) for j in range(16)]).swapaxes(0,1)
        print(' library coef',l.ap_coef(*A,o),o.raw.startswith(b''.join(x.tobytes() for x in(y.w0,y.de,y.c0,y.rho,y.ze,y.la,y.zk,da))+y.lk+y.Ga.tobytes()+np.array(y.J+[v['nc'],y.dr],U).tobytes()),'expand',l.ap_expand(*A,w[32:144],u,c.c_size_t(len(u)),e),e.raw.startswith(b''.join(B['lf']+B['nd'])+B['subroots']+B['m2']+B['m3']),'prove',l.ap_prove(I[:32],I[128:224],I[32:64],I[64:96],*A[:2],s,o),s.raw==A[2],o.raw[:len(u)]==u)
