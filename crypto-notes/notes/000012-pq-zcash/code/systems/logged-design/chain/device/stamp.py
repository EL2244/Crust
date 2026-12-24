# stamp.py elf endsym : store the library BLAKE3-256 of flash[0, endsym) at BIDV (which lies past endsym)
import sys,struct,subprocess as sp;from blake3 import blake3
e=sys.argv[1];y={l.split()[2]:int(l.split()[0],16) for l in sp.check_output(['llvm-nm',e],text=True).splitlines()};d=bytearray(open(e,'rb').read())
if 'BIDV' in y:
  ph=struct.unpack_from('<I',d,28)[0];o=next(x[1]-x[2] for i in range(struct.unpack_from('<H',d,44)[0]) for x in[struct.unpack_from('<6I',d,ph+32*i)] if x[0]==1 and x[2]>>24==8);assert y['BIDV']>=y[sys.argv[2]];d[o+y['BIDV']:o+y['BIDV']+32]=blake3(d[o+0x08000000:o+y[sys.argv[2]]]).digest();open(e,'wb').write(d)
