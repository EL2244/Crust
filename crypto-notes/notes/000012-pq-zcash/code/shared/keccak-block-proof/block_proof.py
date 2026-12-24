# block_proof.py : libblock.so for the toy chains. BLOCK names a folder with libblock.so, the type's program and tables, and ENTRY the level list.
import ctypes as C, os
class BlockProof:
    def __init__(s, folder, entries):
        s.L = C.CDLL(folder + '/libblock.so'); s.L.bp_prove.restype = C.c_long; s.memo = {}; s.made = s.bytes = s.checked = 0
        assert s.L.bp_open((folder + '/tables').encode(), (folder + '/program.bin').encode(), entries.encode()) == 0
    @staticmethod
    def args(l):      # l holds (statement, form, stub, ..)
        a = lambda i: (C.c_char_p * len(l))(*[x[i] + bytes(64) for x in l])
        return len(l), a(0), a(1), (C.c_long * len(l))(*[len(x[1]) for x in l]), a(2), a
    def prove(s, l):      # the fourth entry is the body; an empty string if Derive refuses a payment
        *a, f = s.args(l); o = C.create_string_buffer(1 << 20); n = s.L.bp_prove(*a, f(3), o, C.c_long(1 << 20)); s.made += 1; s.bytes += n; return o.raw[:n]
    def verify(s, l, proof):      # the state after the last round, or None
        k = (tuple(x[:3] for x in l), proof)
        if k not in s.memo: o = C.create_string_buffer(32); s.checked += 1; ok = s.L.bp_verify(*s.args(l)[:5], proof, C.c_long(len(proof)), o); s.memo[k] = o.raw if ok else None
        return s.memo[k]
def load(): return BlockProof(os.environ['BLOCK'], os.environ['ENTRY']) if os.environ.get('BLOCK') else None
