# TurboSHAKE256 from pycryptodome, on n bytes of the pattern 00 01 .. FA: the first 8 output bytes as a little-endian
# number.
from Crypto.Hash import TurboSHAKE256

for n in (0, 1, 17, 134, 135, 136, 137, 271, 272, 273, 407, 408):
    out = TurboSHAKE256.new(data=bytes(i % 251 for i in range(n)), domain=0x1F).read(8)
    print(n, int.from_bytes(out, "little"))
