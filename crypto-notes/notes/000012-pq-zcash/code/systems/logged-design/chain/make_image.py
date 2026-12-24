# make_image.py : the device image for branch 1 of the net, from device/, into build/img-<id>; LEAN=1: the lean map; AP=22: over the 22 kB prover. Needs what shared/cortex-emulator lists
from wallet import *
import sys,re,glob,subprocess as sp
sys.path[:0]=[HERE+'/../../../shared/cortex-emulator']; import emulator as em
SH=HERE+'/../../../signing/logged-device-reply/device'; S_,CK,SENT=('3 7 2112 64 4 37 26 4','576',34560) if AP==30 else('129 255','580',24360)      # parameters, bytes a chunk, bytes a reply
IN=HERE+'/build'; IMG='%s/img-%s'%(IN,G('im',BD[0],PAR,ev('LEAN'),AP,[open(f).read() for f in sorted(glob.glob(HERE+'/device/*.[ch]'))+[SH+'/prover.c']]).hex()[:12])
def mkimg():
    t=IMG+'.%d'%os.getpid(); sh=lambda c:sp.check_output(c,shell=1,text=1,cwd=t,env=dict(os.environ,CK=CK,PID=(P0+BD[0]).hex())); os.makedirs(t); P=lib(1); arr=lambda n,b:'static const u8 %s[]A8={%s};\n'%(n,','.join(map(str,b))); km=open(HERE+'/device/zetas.h').read()
    sh(f'cp {HERE}/approval/*.h {HERE}/device/*.* .; {sys.executable} kernels.py kernels.s; {sys.executable} keccak_lanes.py {em.HERE}/keccak_asm.h keccak_lanes.h; {f'cp {SH}/prover.c .; ' if AP==22 else ''}g++ -std=c++17 -O2 -mavx2 -mpclmul -msse4.1 -fno-strict-aliasing -w -o tables {SH if AP==22 else '.'}/tables.cpp; ./tables t {S_} > tables.h')
    Z_=struct.pack('<128H',*eval(re.search('ZT.128.=.(.*?)}',km)[1])); y=Z_[1:]; b=bytearray(800)
    for o,v in((1,hl('po',y[:130],77)[:62]),(65,hl('cm',y,LIM-3)[:31]),(97,h('ak',y[:33],y[9:72],1<<39)),(161,Gr('c.dvr',y[:203],97)),(261,Gr('c.k1',y[:79],19)),(281,Gr('c.kn',y[:96]))): b[o:o+len(v)]=v
    b[320:352]=P.gen(bytes(b[:32]),Z_[:32])[0]; b[360:392]=hashlib.sha3_512(b[1:601]).digest()[:32]; b[392:424]=hashlib.sha3_256(b[1:601]).digest()
    open(t+'/net.h','w').write('#define TX "%s"\nenum{LA=%d,RBW=%d,LBW=%d};'%(TX,LA,RB,LB)+arr('BR',BD[0])+arr('PAR',PAR)+arr('PD',ptree({})[1][0])+arr('K3',hashlib.shake_128(b[1:601]).digest(16))+re.search('static const u16 ZT.*',km)[0]+'\n')
    def ld(n,x): e=em.build(f'{t}/{n}.elf',[f'{t}/{n}.c',t+'/kernels.s'],f'-DKAT=12 -DLN_={ev("LEAN")} -I{t} '+'-DPB=1 -DHS=0 '*(AP==22 and ev('LEAN'))+x); sh(f'{sys.executable} stamp.py {e} etx'); return e
    os.environ['CK']=CK; em.host(em.HERE+'/emulator.c',t+'/emulator'); ka=','.join(map(str,struct.unpack('<4I',em.run(ld('prover',''),bytes(512))['out'][0x11000:0x11010])))
    e=ld('approve','-munaligned-access -DKATV='+ka); o=em.run(e,bytes(64)); ent,fl,_=em.image(e)
    [open(t+'/'+k,'wb').write(v) for k,v in dict(f=fl,bid=o['out'][0x11020:0x11040],ent=b'%d'%ent,ram=b'%d'%o['ram']).items()]; os.rename(t,IMG); print('image:','flash',o['flash'],'RAM',o['ram'])
os.path.exists(IMG) or mkimg()
