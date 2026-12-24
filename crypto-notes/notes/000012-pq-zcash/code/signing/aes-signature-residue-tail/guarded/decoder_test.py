# single instructions on this core model against QEMU's Cortex-M4, which runs as a program (shared/cortex-emulator/conformance.py)
import ctypes as ct,random,struct,collections,os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../../../shared/cortex-emulator');import conformance as cf
G=ct.CDLL('build/step.so');g=random.Random(1);code=[]
for k in range(150000):
  a=g.randrange(0xe800) if k%3==0 else g.randrange(0xe800,65536);b=g.randrange(65536)
  if not(a>>8 in(0xbf,0xb6) or a>>8==0xf3 and b>>15 and not b&0x5000 and a&0x80 or a>>8==0xf7 and b>>15 or cf.apart([a,b])):code.append([a,b][:1+(a>=0xe800)])
cases=[cf.state(g,c) for c in code];kind=[cf.WHY[r[0]] for r in cf.run(cf.build(),cases)];keep=[i for i,k in enumerate(kind) if k not in('limit','call')]
C=collections.Counter();X=collections.defaultdict(list)
for i,t in zip(keep,cf.run(cf.reference(),[cases[i] for i in keep])):
  w=struct.unpack('<50I',cases[i][:200]);q=(ct.c_uint*17)(*w[:15],0,w[15]);m=ct.create_string_buffer(cf.memory(w[49]),4096);s=G.step(*(code[i]+[0xbe00])[:2],q,m);trap=t[16]==cf.CODE
  c='not modelled' if s==2 else 'both trap' if s and trap else 'we trap' if s else 'they trap' if trap else 'same' if (*q[:16],q[16]>>28,cf.digest(m.raw))==(*t[1:17],t[17]>>28,t[51]) else 'different'
  if c=='we trap' and code[i][0]>>10==0x3b and code[i][1]>>9&7==5:c='FPU, which this core lacks'
  if c=='they trap' and t[0]==11 and m.raw==cf.memory(w[49]):c='load from flash that only this model maps'
  if c=='different' and q[13]&3 and q[13]&~3==t[14]:c='low bits of sp kept'
  c+=', unpredictable'*(kind[i]=='unpredictable' and c in('we trap','they trap','different','low bits of sp kept'));C[c]+=1;X[c].append(' '.join('%04x'%h for h in code[i]))
print(sorted(C.items()));[print(k,v[::len(v)//12+1],file=sys.stderr) for k,v in X.items()]
