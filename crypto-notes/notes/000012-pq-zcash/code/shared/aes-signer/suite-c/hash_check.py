# Compares the lines of './test hash' with keyed BLAKE3 output
import sys,blake3
n=k=0
for l in sys.stdin:
    a,key,b,o=l.split();n+=1;k+=blake3.blake3(bytes.fromhex(b),key=bytes.fromhex(key)).digest(length=128,seek=64*int(a)).hex()==o
print('keyed BLAKE3 XOF match',k,'/',n)
