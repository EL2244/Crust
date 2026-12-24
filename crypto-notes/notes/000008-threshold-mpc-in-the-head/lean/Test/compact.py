"""Prints compact.txt: for each known answer of the one-tree sets, digests of the compact table and of the released
values, from the programs in ../../code. The released values are listed from the left of the tree.

    python3 compact.py > compact.txt
"""
import hashlib
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "code"))
import schemes
from schemes import field
from test_schemes import Drbg, known_answers

for name in ("mqom-gf16-fast-ot", "mqom-gf16-short-ot", "mqom-gf2-shorter-ot"):
    scheme = schemes.load(name, compact=True)
    for entry in known_answers(name):
        rng = Drbg(entry["seed"])
        sk, pk = scheme.gen(rng)
        root, salt = field.vector(rng(16)), rng(16)
        pub, a, x = scheme.pre_from(sk, salt, root)
        ch = scheme.sel(scheme.last_hash(scheme.inp(pk, scheme.stored(pub), a), scheme.digest(entry["msg"])))
        nodes = scheme.covers(ch)[0]
        order = sorted(range(len(nodes)), key=lambda k: nodes[k] << (32 - nodes[k].bit_length()))
        z = scheme.phi(ch, x)[order]
        print(pk.hex(), *(hashlib.shake_128(v.tobytes()).hexdigest(32) for v in (x, z)))
