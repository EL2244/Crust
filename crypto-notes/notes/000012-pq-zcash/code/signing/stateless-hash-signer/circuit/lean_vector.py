# Reads the key, signature and verdict that Lean's signer printed, and puts them in the form of check.out.
import os,blake3
vk,sig,ok=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../lean/runs/StatelessVector.out')).read().split()
print('vk',vk); print('BLAKE3 of the signature',blake3.blake3(bytes.fromhex(sig)).hexdigest()); print('accepted',ok)
