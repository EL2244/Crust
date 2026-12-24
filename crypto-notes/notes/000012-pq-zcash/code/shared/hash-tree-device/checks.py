# Each check of the verifiers is needed. The page's C signer is altered so that its signatures break one rule, and they go to its verifier, to that verifier without the check, and to trees.py.
import re; from trees import *; os.chdir(HERE)
def program(s,name,*changes):
  t=open(HERE+'/../../signing/'+{128:'stateless',192:'recursive'}[s]+'-hash-signer/signer.c').read()
  for old,new in changes: assert t.count(old)==1,old; t=t.replace(old,new)
  os.makedirs('build',exist_ok=True); open('build/%s.c'%name,'w').write(t); subprocess.check_call(['gcc','-O2','-w','build/%s.c'%name,'-o','build/'+name]); return 'build/'+name
accepted=lambda x:re.search(r'accepted (\d+ of \d+)',subprocess.check_output([x,'sign','4'],text=True))[1]
D='digits(digest(&k->h, alpha, l, root, c), a)'; LOW='+(1<<20)'
CASES=[(128,'digits with another sum',[('!%s || !windowed(a)'%D,'l == 5 ? %s : !%s || !windowed(a)'%(D,D))],('if (!digits(digest(&h, alpha, l, v, c), a)) return 0;','digits(digest(&h, alpha, l, v, c), a);')),
  (128,'digits outside the windows, which are allowed',[('!windowed(a)','windowed(a) == (l == 5)')],None),
  (192,'a negative slack digit',[('if(digits(y,a)&&window(a))break;','if(l==5?!digits(y,a)&&a[76]<0&&!(a[76]=0):digits(y,a)&&window(a))break;')],('if(!digits(y,a))return 0;','digits(y,a);')),
  (192,'digits outside the windows, which are allowed',[('digits(y,a)&&window(a)','digits(y,a)&&window(a)!=(l==5)')],None),
  (192,'test bits that are not 0',[('if(!bitsD(d,A*K,Z))break;','if(bitsD(d,A*K,Z))break;')],('if(bitsD(d,A*K,Z))return 0;','')),
  (192,'a low half in the counter word of the message',[('8+((W)(t%256)<<32)','8+((W)(t%256)<<32)'+LOW),('*o++=(W)(t%256)<<32;','*o++=((W)(t%256)<<32)'+LOW+';')],('s+=8;if(cw<<32)return 0;','s+=8;')),
  (192,'a low half in the counter word of a layer',[('ad(4,l,0)+(g<<32)','ad(4,l,0)+(g<<32)'+LOW),('*o++=g<<32;','*o++=(g<<32)%s;'%LOW)],('cw=*s++;if(cw<<32)return 0;','cw=*s++;'))]
for s,name,sign,check in CASES:
  x=program(s,'odd',*sign); line='%d, %s: accepted %s'%(s,name,accepted(x))
  if check: line+=', without the check '+accepted(program(s,'cut',*sign,check))
  if 'low half' not in name:   # four bytes on the wire hold no low half
    vk,g=(bytes.fromhex(l) for l in subprocess.check_output([x,'vector','11'*32,'22'*32],text=True).split()); line+='; by trees.py %s'%Set(s).verify(vk,b'\x22'*32,g)
  print(line)
# The firmware against Lean's signer, on the vectors that Lean ran
chain=bytes.fromhex(open(HERE+'/../../signing/stateless-hash-signer/circuit/check.out').read().split()[1]); vk,g,_=open(HERE+'/../../../lean/runs/StatelessVector.out').read().split()
e=build(128,2,extra=ledger(128,chain),name='lean'); seed,msg=bytes(range(32)),bytes(range(32,64))
print("128, the firmware's key and signature equal those of Lean's signer:",em.run(e,request(0,seed))['out'][:32].hex()==vk and em.run(e,request(2,seed,msg))['out'][:16736].hex()==g)
w=[int(x,16).to_bytes(8,'little') for x in open(HERE+'/../../signing/recursive-hash-signer/words.out').readline().split()]; chain,seed,msg,vk=(b''.join(w[i:i+4]) for i in range(0,16,4))
q=24+26*27; g=b''.join(w[16:23])+w[23][4:]+b''.join(w[24:q])
for h in Set(192).h[::-1]: g+=w[q][4:]+b''.join(w[q+1:q+1+3*(77+h)]); q+=1+3*(77+h)
e=build(192,2); print("192, they equal the first vector of words.out, which Lean's signer reproduces:",chain==TEST and em.run(e,request(0,seed))['out'][:32]==vk and em.run(e,request(2,seed,msg))['out'][:29436]==g)
