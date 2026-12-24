"""Emulates the kernels, checks outputs, and applies the Cortex-M4 TRM timing model with zero wait states to every build:
ALU/MUL 1; LDR 2 (1 if it follows a load or store); STR 1; LDRD/STRD 3; LDM/STM/PUSH/POP 1+n; taken branch 1+2; UDIV 7."""
import subprocess,struct,hashlib,os,shlex,tempfile,sys,blake3
here=os.path.dirname(os.path.abspath(__file__)); src=here+"/kernels.c"; tmp=tempfile.TemporaryDirectory(); os.chdir(tmp.name)
sys.path.insert(0,here+'/../../../cortex-emulator'); from core import Core,SP,LR
for opt in ("-O2","-O3","-Os"):
    subprocess.check_call(f"clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -mfloat-abi=soft {opt} -munaligned-access -fomit-frame-pointer -ffreestanding -fno-builtin -c {shlex.quote(src)} -o k.o && \"$(find \"$(rustc --print sysroot)\" -name rust-lld)\" -flavor gnu -Ttext=0x10000 -e b3 k.o -o k.elf && llvm-objcopy -O binary --only-section=.text k.elf k.bin",shell=True)
    sym={l.split()[2]:int(l.split()[0],16)&~1 for l in subprocess.check_output(["llvm-nm","k.elf"],text=True).splitlines() if len(l.split())==3}
    code=open("k.bin","rb").read(); RAM=0x20000000
    def run(f,bufs):
        u=Core(store=1,divide=7); u.map(0x10000,1<<16,'rx',code); u.count(0x10000); u.map(RAM,1<<19,'rw')
        for i,b in enumerate(bufs): u.write(RAM+i*0x10000,b); u.r[i]=RAM+i*0x10000
        u.r[SP]=RAM+(1<<19); u.r[LR]=0x8001; assert u.run(sym[f],0x8000)=='reached'
        return u.read(RAM,len(bufs[0])),u.steps,u.cycles,RAM+(1<<19)-u.lowest_sp
    k,m,t=os.urandom(32),os.urandom(64),(8<<54)|12345
    H=lambda t,k,m:blake3.blake3(m,key=k).digest(64,seek=64*t)
    o=run("b3",[bytes(64),k,m,struct.pack("<Q",t)]); assert o[0]==H(t,k,m); print(opt,"blake3 instr,cycles,stack",o[1:])
    iv=[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19]
    pr=[p for p in range(2,312) if all(p%d for d in range(2,p))]
    def cb(n):
        x=round(n**(1/3))
        while x**3>n:x-=1
        while (x+1)**3<=n:x+=1
        return x
    o=run("sha",[bytes(32),struct.pack("<8I",*iv),m[:55]+b"\x80"+struct.pack(">Q",440),struct.pack("<64I",*[cb(p<<96)&0xffffffff for p in pr])]); assert struct.pack(">8I",*struct.unpack("<8I",o[0]))==hashlib.sha256(m[:55]).digest(); print(opt,"sha256",o[1:])
    a,b,c=os.urandom(32),os.urandom(32),os.urandom(32); o=run("fma255",[bytes(32),a,b,c]); I=lambda x:int.from_bytes(x,"little"); assert (I(o[0])-I(a)*I(b)-I(c))%(2**255-19)==0; print(opt,"fma255",o[1:])
    w,h,i,inst,pid=4,4,9,201,os.urandom(8); ram=os.urandom(16*256); o=run("layer",[ram,k,struct.pack("<4I",w,h,i,inst)+pid])
    pos=lambda i,v:sum((v>>2*d&3)<<2*((i-d-1)%w) for d in range(w))
    for v in range(256):
        s=(v&63)<<2|v>>6; x=H(10<<54|i<<44|inst<<20|s//3,k,bytes(64))[21*(s%3):][:21]+bytes(3)
        B=b"".join(ram[16*pos(i+1,(v<<2|c)&255):][:16] for c in range(4)); assert o[0][16*pos(i,v):][:16]==H(8<<54|(h+i)<<44|inst<<20|v,x+pid,B)[:16]
    print(opt,"layer of 256 nodes",o[1:],"cycles/node",o[2]/256,"text bytes b3",sym["sha"]-sym["b3"])
