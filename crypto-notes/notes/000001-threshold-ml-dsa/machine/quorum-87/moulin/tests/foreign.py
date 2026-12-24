"""foreign.py OUT (TREE BUILD)...: descriptions and stored shares of other programs (TREE: their folder moulin, BUILD: lib.so and coord.so of it) given to this code, and the
reverse; also the own strings with the head bytes of the other program. No start may answer, and neither hear nor the coordinator's code for disputes, batches and phases takes a foreign stored share."""
import sys, os, importlib.util
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); import world
def make(m, out): W = m.World(m.CBack(out, inplace=True), m.Coord(out + '/coord.so'), seed=b'foreign'); W.committee(1, 3, 1, 5); W.committee(2, 3, 1, 5); W.fp = W.keygen(1); W.h = 13 if W.description(1)[9] > 128 else 12; return W
def starts(W, b, head=None):
    """the starts on descriptions and stored shares of W, run by the programs b, with the three bytes head after the numbers; the names of those that pass"""
    A, n, keep = [0, 1, 2, 3, 4], W.fp[:64], (W.b, b.sizes, W.description, W.files[1, 0][0]); rs = n + bytes([0, 0, 0, 5] + A) + W.fp[64:-W.h]; W.b = b; b.sizes = lambda *a: (1 << 25, 1 << 28)
    if head: W.description = lambda d: keep[2](d)[:8] + head + keep[2](d)[11:]; x = keep[3][0]; W.files[1, 0][0] = (x[:8 - W.h] + head + x[11 - W.h:], keep[3][1])
    l = [('keygen', (1, 0), 1, b''), ('leave', (1, 0), 2, rs), ('join', (2, 0), 1, rs)] + [('batch', (1, 0), 1, n + bytes([K, k, w, 5] + A) + t) for K in (16, 32) for k, w in ((0, 0), (1, 5), (2, 4)) for t in (b'', bytes([3, 0, 1, 2]))]
    r = sorted({e for e, p, o, x in l if W.start(p, e, o, x)[1]}); W.b, b.sizes, W.description, W.files[1, 0][0] = keep; return r
def phasecoord(V, fp, head=None):
    """the code for disputes (a row, a claim with each first byte), batches and phases of V on the public part fp of a stored share: the names of those that open"""
    C, l, r = world.C, V.r.l, []; z = C.c_uint64(); fp = fp[:-5] + head + fp[-2:] if head else fp; n = 8192 if len(fp) > 8000 else 6144
    def go(f, e, a, b, *x):
        p, s = C.create_string_buffer(a), C.create_string_buffer(b + 1); f.restype = C.c_void_p
        world.libc.free(f(e, p, C.c_uint64(a), s, C.c_uint64(b), *[u for y in (x + (b'',) * 4)[:4] for u in (y, C.c_uint64(len(y)))], C.byref(z))); return p.raw[0]
    r += ['row'] * go(l.core, 5, 1 << 20, 0, b'\0', fp) + [x for x in range(8) if go(l.core, 5, 1 << 20, 0, bytes([x]) + fp[:64] + b'\0\1' + bytes(64) + b'\2' + bytes(256), fp)]
    r += ['ledger'] * go(l.batchcoord, 0, 1 << 19, 0, fp[:64] + bytes([32, 2, 5, 5, 0, 1, 2, 3, 4]), fp)
    return r + [w for w, m in (('phase', b'\0\0m'), ('empty', b'')) if go(l.core, 0, 1 << 20, 1 << 25, world.mask(range(5)) * 2 + b'\0\0\0\4', m, fp[64:-13 - n * 3 // 4] + fp[-13:-1] + bytes(128 + n) + bytes(range(5)), bytes(n * 21 // 8 - 5376 if n > 8000 else 11520))]
assert len(sys.argv) % 2 == 0, 'TREE BUILD'
bad = 0; mine = make(world, sys.argv[1]); row = lambda W, V=None: (V or mine).b.proc().start('hear', W.fp[:64] + bytes(2), *W.files[1, 0][0], b'')[0]
got = {x: phasecoord(mine, mine.fp, bytes([3, x, 5])) for x in range(256)}; ok = not any(got[x] for x in range(192)) and [x for x in got if {'ledger', 'phase'} & set(got[x])] == [193, 194] and 'empty' not in got[193]
bad += not ok; print('ok  ' if ok else 'FAIL', 'the code for disputes, batches and phases takes no byte below 192 for f; a dispute opens at', [x for x in got if got[x]][::63], flush=True)
for tree, out in zip(sys.argv[2::2], sys.argv[3::2]):
    sp = importlib.util.spec_from_file_location('other', tree + '/tests/world.py'); m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); old = make(m, out); a, b = mine.description(1)[8:11], old.description(1)[8:11]
    r = [starts(mine, mine.b), starts(old, old.b), starts(old, mine.b), starts(mine, old.b), starts(mine, mine.b, b), starts(old, old.b, a), starts(old, mine.b, a), starts(mine, old.b, b)]
    own = phasecoord(mine, mine.fp); r += [phasecoord(mine, old.fp), phasecoord(mine, mine.fp, b)] + ([phasecoord(old, mine.fp), phasecoord(old, old.fp, a), phasecoord(old, old.fp)] if old.h == 13 else [])
    if a == b: r[4] = r[5] = r[9] = r[11] = []      # the program at another parameter set has the same heads
    ok = len(r[0]) == len(r[1]) == 4 and not any(r[2:8]) and row(mine) and not row(old) and not (old.h == 13 and row(mine, old))
    ok = ok and own == ['row', 5, 'ledger', 'phase'] and not r[8] + r[9] and (old.h < 13 or set(r[10] + r[11]) <= {'row', 0} and len(r[12]) > 3); bad += not ok; print('ok  ' if ok else 'FAIL', os.path.basename(out), r, flush=True)
print(bad, 'failures'); sys.exit(bad)
