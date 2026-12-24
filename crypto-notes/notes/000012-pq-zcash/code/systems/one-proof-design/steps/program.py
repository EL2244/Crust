"""Reads a program file (programs.h of proof-node)."""
import struct
from array import array
NAMES = 'C H inb nu sp ns nx nview nphi natom nform nent ncoef npub nword nop nin ncall nclm nfac voff rank'.split()
STEP = {1: 4, 2: 5, 4: 5, 5: 6, 6: 9, 7: 4}


class Program:
    def __init__(s, path):
        s.b = b = bytearray(open(path, 'rb').read())
        h = struct.unpack('<64I', b[:256])
        s.__dict__.update(zip(NAMES, h))
        s.cls, s.gb, s.pad, s.at, o = h[22:36], h[36:44], h[44:], {}, 256
        for n, z in (('view', 2048 * s.nview), ('coef', 16 * s.ncoef), ('phi', 8 * s.nphi), ('atom', 12 * s.natom), ('fo', 4 * s.nform + 4),
                     ('ent', 8 * s.nent), ('A', 4 * s.ns), ('B', 4 * s.ns), ('Cf', 4 * s.ns), ('X', 4 * s.nx), ('op', 4 * s.nop),
                     ('loc', 4 * s.nword), ('ct', 4096 * s.C), ('clm', 40 * s.nclm), ('fac', 12 * s.nfac), ('ty', 4096)):
            s.at[n] = o
            setattr(s, n, array('I', b[o:o + z]))
            o += z + 63 & -64

    def big(s, name, i):   # a field element of the views or coefficients
        return int.from_bytes(s.b[s.at[name] + 16 * i:s.at[name] + 16 * i + 16], 'little')

    def form(s, f):
        """[(word, view, coefficient)]"""
        return [(s.atom[3 * a + 2], s.phi[2 * s.atom[3 * a + 1] + 1], s.big('coef', c))
                for a, c in zip(s.ent[2 * s.fo[f]:2 * s.fo[f + 1]:2], s.ent[2 * s.fo[f] + 1:2 * s.fo[f + 1]:2])]

    def ops(s):
        """(position, operation)"""
        i = 0
        while s.op[i]:
            yield i, s.op[i:i + STEP[s.op[i]]]
            i += STEP[s.op[i]]
