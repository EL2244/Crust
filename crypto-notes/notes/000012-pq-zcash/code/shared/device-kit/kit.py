# Builds a signer with the kit. bare(out, sources, flags) links it with bare.c; request(...) is the input that bare.c reads.
import os,sys,struct
KIT=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,KIT+'/../cortex-emulator')
import emulator as em, faults
BASE=[KIT+'/device.c',KIT+'/blake3.s']
def link(out,sources,flags=''): return em.build(out,list(sources)+BASE,'-I%s -I%s %s'%(KIT,em.HERE,flags))
def bare(out,sources,flags=''): return link(out,list(sources)+[KIT+'/bare.c'],flags)
def request(mode,seed,msg=bytes(32),noise=bytes(32),image=bytes(32),aux=b''): return struct.pack('<II',mode,len(aux))+seed+msg+noise+image+aux
