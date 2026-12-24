# Writes the constants of one format as a C header: shape, word program, bases of the field.
import os,sys,json,struct
ROW=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../row'); sys.path.insert(0,ROW)
import prove,relation,rowfile,compiler as cc
FORMATS={'shake-134':(prove.Keccak,'chain-ledger',rowfile.SHAPE_134,rowfile.chain_id()),'shake':(prove.Keccak,'chain-ledger',rowfile.SHAPE,rowfile.chain_id()),'blake':(prove.Blake3,'blind-ledger',[6,28,5,41,5,8,4],rowfile.chain_id()),'blake-short':(prove.Blake3,'blind-ledger',[7,24,4,49,6,10,4],rowfile.chain_id())}
PINNED={'blake':bytes.fromhex('a8665021def9d54b8140be23bc7e2944449b22284386bd1d8ef72ff331f518c5')}   # cidH in PinnedRow.lean
def select(name):
  """Sets the ledger of a format and returns (format, program, shape, format constant)."""
  fmt,prog,sh,relation.CHAIN=FORMATS[name]; cwd=os.getcwd(); os.chdir(ROW); prove.VB.load(prog); prove.VK.load(prog)
  c=rowfile.cid(rowfile.row_file(prog,sh,relation.CHAIN)) if fmt is prove.Keccak else PINNED.get(name) or relation.cid(prog,sh,prove.VB.HH); os.chdir(cwd); return fmt,prog,sh,c
def bases(name):
  """val: the element named by each bit of a symbol; unval: the symbol of each bit of an element."""
  V=FORMATS[name][0].V; val=[V.ti(FORMATS[name][0].val((1<<b).to_bytes(16,'little'))) for b in range(128)]; s,r=V.solver(val); assert r==128
  return val,[s(1<<l) for l in range(128)],s
def header(name):
  fmt,prog,sh,cid=select(name); V=fmt.V; P=prove.VB.load(prog); val,unv,s=bases(name)
  el=lambda a:'{{%s}}'%','.join(hex(a>>32*i&0xffffffff) for i in range(4)); arr=lambda t,n,l:'static const %s %s[%d]={%s};\n'%(t,n,len(l),','.join(map(str,l)))
  o='// written by tables.py %s\n#define SHAKE %d\nenum{LGS=%d,NQ=%d,NROW=%d,NM=%d,RHO=%d,GQ=%d,GX=%d,'%(name,fmt is prove.Keccak,*sh)
  nks=1+max(k for i,k in P['terms'] if i<P['NW']); o+='NW=%d,NR=%d,NPI=%d,NCON=%d,NKS=%d,LR=%d};\n'%(P['NW'],P['NR'],P['NPI'],P['NC'],nks,V.lg(sh[2]))
  kinds=[]   # flags | rotation << 4 | move << 9; move 0: both halves rotate right, 1: high to low, 2: low to high, 3: high only
  for kd in P['kinds']:
    assert all(x[3:]==[cc.L63^1<<31,cc.F] for x in kd); ap=lambda w:sum(cc.rol(w,r)&m for _,r,m,_,_ in kd); r32=lambda x,r:(x>>r|x<<32-r)&cc.LO
    forms=[(r<<4,lambda w,r=r:r32(w&cc.LO,r)|r32(w>>32,r)<<32) for r in range(32)]+[(512,lambda w:w>>32),(1024,lambda w:w<<32&cc.F),(1536,lambda w:w&cc.HI)]
    kinds.append(kd[0][0]|next(c for c,f in forms if all(f(1<<l)==ap(1<<l) for l in range(64))))
  assert all(k&15 in(13,14,15) and k>>9<2 for k in kinds[:nks])
  o+=arr('u16','KIND',kinds)+arr('u8','TERMS',P['hd'])+arr('u16','TERM',[i|k<<9 for i,k in P['terms']])+arr('u32','CON',[hex(c>>32*h&cc.LO) for c in P['consts'] for h in(0,1)])
  o+='#if defined(KEY_PROOF) && !defined(__arm__)\nconst u32 CHAINID[8]={%s};\n#endif\n'%','.join(map(str,struct.unpack('<8I',relation.CHAIN)))+arr('u32','CID',struct.unpack('<8I',cid))+arr('u32','CVK',relation.cv0(relation.TK))+arr('u32','CVB',relation.cv0(relation.TB_))
  o+=arr('F','VAL',[el(a) for a in val])+arr('F','UNVAL',[el(a) for a in unv])+'static const F TAU6=%s;\n'%el(V.ti(V.TA6))
  o+=arr('F','TF',[el(V.ti(V.TF[i][k])) for i in range(7) for k in range(1<<i)])
  # product by a Cantor basis element on the 16 bit planes of a symbol: byte 4 p + n holds nibble n of row p, times 4
  mb=[]
  for i in range(12):
    col=[s(V.ti(V.mul(V.B[i],V.fi(val[8*p])))) for p in range(16)]; assert all(c&~int('01'*16,16)==0 for c in col)
    row=[sum((col[p]>>8*q&1)<<p for p in range(16)) for q in range(16)]; mb+=[hex(sum((r>>4*n&15)*4<<8*n for n in range(4))) for r in row]
  return o+arr('u32','CANTOR',mb)
if __name__=='__main__': sys.stdout.write(header(sys.argv[1]))
