# walk with memos, on terms: does a true Scan list a plan's note in a foreign form that the walk lets pass?
import itertools


def run(mut):
    bad = tot = 0
    for chg_open, out_open in itertools.product([0, 1], [0, 1]):
        A, cm, psi, ret, rpsi = 'A', 'cm', 'psi', 'ret', 'rpsi'
        chg = lambda v: ('chg', v)
        shown = {A, cm, psi, ret, rpsi, chg(1), 'nf0', 'nf1'}
        opn = ({cm, ret} if out_open else set()) | ({chg(v) for v in range(3)} if chg_open else set())
        known = sorted(shown | opn | {'x1', 'x2'}, key=str)
        hd = lambda t: t in shown and t not in opn
        for a, p0, p1, c, fee, fld, ent in itertools.product(known, known, known, known, range(3), [0, 1], [0, 1]):
            ws = [p0, p1, c] + ([] if mut == 'no descriptor' else [a])
            if any(map(hd, ws)) or (mut != 'no open cm' and any(t in opn and t in (cm, ret) for t in ws)):
                continue
            tot += 1
            lists = (fld and a == A and (c == chg(2 - fee) or (p0, p1) == (ret, rpsi))) or (
                ent and (p0, p1) == (cm, psi)
            )
            used = (fld and a == A) or (ent and p0 == cm)
            bad += bool(lists or used)
    return tot, bad


for m in ['none', 'no descriptor', 'no open cm']:
    print(m, 'foreign forms passed, with a listing or a used pad:', run(m))
