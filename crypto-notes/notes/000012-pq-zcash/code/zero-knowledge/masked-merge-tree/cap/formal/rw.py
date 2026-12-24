# rw.py NODE FILE...: the check (Rw) on tables that cap_tables wrote, against the node tables NODE
import sys, threading
from tables import Tables
from equations import Equations, Refused, need
import rw_static, rw_late
CHALLENGES = ('c.1.', 's.', 'lag.', 'pow.', 'tilde.', 'fold.', 'sent.', 'ex.', 'ey.')
def check(path):
    T = Tables(path); E = Equations(T); n = E.calls(); need(E.degree <= 8, 'a weight has degree above 8')
    reads = lambda r: any(v.startswith(CHALLENGES) for v in r)
    pattern_reads = [any(reads(r) for _, r, _ in terms) for _, terms in E.forms]
    late = {l: v for l, v in E.eq.items() if any(reads(r) or f is not None and pattern_reads[f] for _, f, r, _ in v) or any(reads(r) for r, _ in E.constant.get(l, []))}
    hint = lambda p: p[0] == 'words' and p[1][0] == 0 and p[1][1] < 32
    slot = {l: v for l, v in E.eq.items() if l not in late and any(p[0] in ('slot', 'wide') or hint(p) for p, *_ in v)}
    rest = {l: v for l, v in E.eq.items() if l not in late and l not in slot}
    classes, bits = rw_static.Static(E).run(rest); sizes = rw_late.run(E, late, slot)
    return 'shape (%d, %d): %d equations, weights of degree at most %d; %d static outside the calls and the slot, in %d kinds of row, with %d equations on bits; %d late; %s' % (T.contents, T.cards - 1, n, E.degree, len(rest), classes, bits, len(late), sizes)
def main():
    rw_late.NODE = Tables(sys.argv[1])
    for path in sys.argv[2:]:
        try: print(check(path), flush=True)
        except Refused as e: print('refused:', e, flush=True)
        except MemoryError: print('refused: the equations on bits do not split into small parts', flush=True)
threading.stack_size(1 << 29); t = threading.Thread(target=main); t.start(); t.join()
