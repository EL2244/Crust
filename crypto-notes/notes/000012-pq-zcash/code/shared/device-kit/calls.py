# Cycles of one call of BLAKE3 and of Keccak on the emulator.
import os,hashlib; os.chdir(os.path.dirname(os.path.abspath(__file__)))
from kit import *; from blake3 import blake3; from Crypto.Hash import TurboSHAKE256
x=bytes(range(64)); c={}
for b in ('blake3.s','blake3_fpu.s'):
  for kr,want in ((24,hashlib.shake_256(x).digest(32)),(12,TurboSHAKE256.new(data=x).read(32))):
    r=em.run(em.build('build/calls.elf',['calls.c','device.c',b],'-I%s -DKR=%d'%(em.HERE,kr)),x); m=dict(r['marks'])
    assert r['out'][:64]==blake3(x).digest()+want; c[b],c[kr],c[kr,'node']=m[2]-m[1],m[4]-m[3],m[6]-m[5]
print('BLAKE3 compression: %d cycles, or %d with FPU registers'%(c['blake3.s'],c['blake3_fpu.s']))
for kr in (24,12): print('Keccak-p[1600], %d rounds: %d cycles, %.1f or %.1f compressions; hash of 64 bytes to 32: %d cycles, %.1f or %.1f compressions'%(kr,c[kr],c[kr]/c['blake3.s'],c[kr]/c['blake3_fpu.s'],c[kr,'node'],c[kr,'node']/c['blake3.s'],c[kr,'node']/c['blake3_fpu.s']))
