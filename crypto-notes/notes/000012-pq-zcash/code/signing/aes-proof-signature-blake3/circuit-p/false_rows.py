# false_rows.py DIR SO FORGER [CUT] : false records in the last row of the laid text. Without CUT each false record must be refused and the two honest ones must pass; with CUT (checks left out of DIR) the records aimed at them must pass
import sys,os,struct,random,ctypes as C
d=os.path.abspath(sys.argv[1]);S,TS=[C.CDLL(os.path.abspath(y)) for y in sys.argv[2:4]];ctl=''.join(sys.argv[4:]);os.environ['FULLC']=d+'/coefficients';os.environ['LIEF']=d+'/lies'
e=C.CDLL(d+'/libwitness.so');o=(C.c_uint64*3)();assert e.e_open(d.encode(),o);W=(C.c_uint64*o[2])();g,PL=o[0],o[1];random.seed(1);R=random.randbytes;B=lambda:C.create_string_buffer(1<<16);u=lambda x:struct.pack('<Q',x)
def sign(s,f):o=B();assert S.ls_sign(s,f,o);return o.raw[:PL]
def false():o=B();S.ls_false(sd,f0,o,77,1);return o.raw[:PL]
def test(at,x,how):o=B();TS.ls_test(sd,f0,o,at,x,how);return u(1)+f0+u0+o.raw[:PL]
def lie(l):v=[y.split() for y in open(d+'/ops.txt.v')];open(d+'/lies','w').write(''.join('%d %x\n'%(int([y for y in v if y[1:]==[t]][i][0]),x) for t,i,x in l))
sd,f0,k=R(32),R(32),B();S.ls_key(sd,k);u0=k.raw[:32];p0=sign(sd,f0);good=lambda on:u(on)+f0+u0+p0
fl=lambda o:lambda:good(1)[:72+o]+bytes([p0[o]^1])+good(1)[73+o:]; g1=lambda:good(1)
TT=[('false witness, columns as committed','col',lambda:test(77,1,0),2,[]),('false key byte, columns as committed','col',lambda:test(490,4,0),2,[]),('false witness, top as committed','vtop',lambda:test(77,1,4),2,[]),('and the public weight fitted','final',lambda:test(77,1,4),9,[('hint',-2,0)]),
('last round unground','grind',lambda:test(18<<16,0,1),2,[]),('second round unground','grind',lambda:test(1<<16,0,1),2,[]),('long nonce','nonce',lambda:test(0,0,8),2,[]),('repeated column','distinct',lambda:test(0,0,2),2,[]),('sibling word','cap',g1,1,[('sib',-3,1)]),('appendix unground','agrind',g1,4,[]),('column message','final',g1,1,[('acol',-1,1)]),('descent message','final',g1,1,[('adesc',-1,1)]),('sum message','final',g1,1,[('asum',3,1)]),
('row weight','col,final',g1,1,[('hint',-5,1)]),('top coefficient','vtop,col',g1,1,[('vtop',-1,1)]),('leaf word','cap,col',g1,1,[('leaf',-1,1)]),('index bit','field,cap,col',g1,1,[('bit',-10,1)]),('path bit = 2','-',g1,1,[('bit',-10,2)]),('cap bit = 2','bit,field,cap,range,col',g1,1,[('bit',-4,2)]),('long appendix nonce','anonce,agrind',g1,1,[('anonce',0,1<<40)]),
('false witness, plain','-',lambda:u(1)+f0+u0+false(),2,[]),('signature on another label','-',lambda:u(1)+f0+u0+sign(sd,R(32)),2,[]),("thief's signature under the victim's key",'-',lambda:u(1)+f0+u0+sign(R(32),f0),2,[]),('bit 2','-',lambda:good(2),2,[])]+[('byte %d'%o,'-',fl(o),2,[]) for o in(5,40,1200,1500,2500,PL-900)]+[('honest, columns as committed','-',lambda:test(0,0,4),2,[]),('honest','-',g1,2,[])]
res=[]
for s,c,x,m,l in TT:
  if ctl in('',c):lie(l);y=e.e_wit(good(0)*(g-1)+x(),W,m);res.append((y==0)==(bool(ctl) or s[:6]=='honest'));print('ok ' if res[-1] else 'BAD','control:'*bool(ctl),s,'[%s]'%c,'refused' if y else 'passes')
if not res:sys.exit('no record aims at '+ctl)
if not all(res):sys.exit('a record had the wrong outcome')
