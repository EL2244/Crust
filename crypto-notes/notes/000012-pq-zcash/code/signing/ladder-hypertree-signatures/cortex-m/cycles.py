"""Emulates the kernels, checks outputs, and applies the Cortex-M4 TRM timing model with zero wait states:
ALU/MUL 1; LDR 2 (1 if it follows a load or store); STR 1; LDRD/STRD 3; LDM/STM/PUSH/POP 1+n; taken branch 1+2; UDIV 7."""
import subprocess,struct,os,sys,blake3,ast,tempfile,shlex
# labels.txt is the output of: cargo run --release --bin profiles dump (in ../reference)
here=os.path.dirname(os.path.abspath(__file__)); tmp=tempfile.TemporaryDirectory(); os.chdir(tmp.name)
sys.path.insert(0,here+'/../../../shared/cortex-emulator'); from core import Core,SP,LR
D=[ast.literal_eval("("+l.replace("] ","],",1).replace(" [[",",[[")+")") for l in open(here+"/labels.txt")]
Z=struct.pack("<8Q",0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179)
for opt in ("-O2","-Os"):
    subprocess.check_call(f"clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -mfloat-abi=soft {opt} -munaligned-access -fomit-frame-pointer -ffreestanding -fno-builtin -c {shlex.quote(here)}/kernels.c -o k.o && \"$(find \"$(rustc --print sysroot)\" -name rust-lld | head -1)\" -flavor gnu -Ttext=0x10000 -e b3 k.o -o k.elf && llvm-objcopy -O binary --only-section=.text k.elf k.bin",shell=True)
    sym={l.split()[2]:int(l.split()[0],16)&~1 for l in subprocess.check_output(["llvm-nm","k.elf"],text=True).splitlines() if len(l.split())==3}
    code=open("k.bin","rb").read(); RAM=0x20000000
    def run(f,bufs):
        u=Core(store=1,divide=7); u.map(0x10000,1<<16,'rx',code); u.count(0x10000); u.map(RAM,1<<19,'rw')
        for i,b in enumerate(bufs): u.write(RAM+i*0x10000,b); u.r[i]=RAM+i*0x10000
        u.r[SP]=RAM+(1<<19); u.r[LR]=0x8001; assert u.run(sym[f],0x8000)=='reached'
        return u.read(RAM,len(bufs[0])),u.steps,u.cycles,RAM+(1<<19)-u.lowest_sp
    k,m,t=os.urandom(32),os.urandom(64),(8<<54)|12345
    H=lambda t,k,m=Z:blake3.blake3(m,key=k).digest(64,seek=64*t)
    r=[]; cy={}
    for f,bu,ex in (("b3",[bytes(64),k,m,struct.pack("<Q",t)],H(t,k,m)),("b3l",[bytes(16),k,m,struct.pack("<Q",t)],H(t,k,m)[:16])):
        o=run(f,bu); assert o[0]==ex; r.append((f,o[1],o[2]))
    print(opt,"instr,cycles",r,"text",len(code))
    for (tk,pid,lv),pf in zip(D,([1]*59,[1,2]+[4]*11)):
        N=1+4+4*sum(pf[:-1]); o=run("ladder",[bytes(16),struct.pack("<4Q",*tk),struct.pack("<3IQ%dI"%(len(pf)+1),0,1,3,pid,len(pf),*pf)])
        assert list(struct.unpack("<2Q",o[0]))==lv[3]; cy["coded" if pf[-1]>1 else "uncoded"]=o[2]
        print("  ladder b=%d nodes %d instr %d cyc %d /node %.0f stack %d"%(pf[-1],N,o[1],o[2],o[2]/N,o[3]))
    for w in (3,4):
        i,idx,pid=9,201,os.urandom(8); W=4**w; ram=os.urandom(16*W); o=run("layer",[ram,k,struct.pack("<4I",6,w,i,idx)+pid]); cy[w]=o[2]/W
        pos=lambda i,v:sum((v>>2*d&3)<<2*((i-d-1)%w) for d in range(w)); kl=H(12<<54|4<<44|i,k)[:32]; st=b"".join(H(10<<54|c,kl) for c in range(70))
        for v in range(W):
            s=(v&(W//4-1))<<2|v>>(2*w-2); B=b"".join(ram[16*pos(i+1,(v<<2|c)&(W-1)):][:16] for c in range(4))
            assert o[0][16*pos(i,v):][:16]==H(8<<54|6<<49|i<<41|v<<31,st[17*s:17*s+17]+idx.to_bytes(7,"little")+pid,B)[:16]
        print("  bottom layer w=%d cyc/node %.0f stack %d"%(w,o[2]/W,o[3]))
    pid=os.urandom(11); o=run("skl",[bytes(16),k,struct.pack("<2I",0,3)+pid+bytes(1)+struct.pack("<I",146)])
    kl=H(12<<54|3<<44|3,k)[:32]; st=b"".join(H(10<<54|c,kl) for c in range(40)); B=Z
    for p in range(146,-1,-1): B=H(8<<54|p<<40,(st[17*(146-p):][:17] if p else bytes(17))+struct.pack("<I",3)+pid[8:]+pid[:8],B)[:16]+B[:48]
    assert o[0]==B[:16]; cy["skip"]=o[2]
    print("  skip ladder 147 nodes instr %d cyc %d /node %.0f stack %d"%(o[1],o[2],o[2]/147,o[3]))
    # two passes: ladders, bottom nodes, and one full compression per selector node (a third per ladder), search try and 64 tagged bytes
    for lad,tries,hs,w,L,g0,by in (("coded",752,[10]+[5]*10,4,75,8,37564),("coded",752,[10]+[6]*6+[5]*3,4,66,10,34192),("coded",752,[12]+[8]*5+[7],4,86,10,26811),("skip",746,[10,7,7]+[6]*6,4,74,10,27626),("uncoded",1024,[9]+[5]*11,3,89,8,53117)):
        n=sum(2**h for h in hs[1:]); sign=(n+1)*cy[lad]+sum(4**min(j,w) for j in range(1,L+1))*cy[w]+(n/3+len(hs)*tries+2**g0+by/64)*r[0][2]
        print("  %s %s: sign %.0fM setup %.0fM"%(lad,hs,2*sign/1e6,2*2**hs[0]*(cy[lad]+(1/3+1/4)*r[0][2])/1e6))
