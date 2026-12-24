# exhaustive check of the block rules, hints uncommitted (hashes, trees and the point test ideal)
# item = (id, a, b, place) place in 0,1,2(overflow),3(probe only); class of a probe: 'r' receipt or a group number
# python3 block_rules.py STRIDE GROUPS WORKERS MUTATION...  (None = all rules; a name drops that clause)
import itertools, sys
from multiprocessing import Pool


def pay(y, u, tb):
    return (1 << (tb + 1)) + ((y % (1 << tb)) << 1) + u


def blocks(ids, st, e, mut, tb, maxb, G):
    T = 1 << (tb + 1)
    cell = lambda i, z, l: (z, l, ids[i][l][1], ids[i][l][0])
    row = lambda i, z, l: ids[i][l][0] + z
    P = lambda i, l: pay(ids[i][l][1], ids[i][2], tb)
    items = [(i, a, e, pl) for i in range(len(ids)) for a in range(e + 1) for pl in (0, 1, 2)] + [
        (i, a, b, 3) for i in range(len(ids)) for b in range(e) for a in range(b + 1)
    ]
    for k in range(1, maxb + 1):
        for B in itertools.combinations_with_replacement(items, k):
            sto = [x[0] for x in B if x[3] < 3]
            if mut != 'distinct_values' and len(set(sto)) < len(sto):
                continue
            pc = [cell(x[0], e, x[3]) for x in B if x[3] < 2]
            if mut != 'distinct_cells' and len(set(pc)) < len(pc):
                continue
            pr = [(n, z, l) for n, x in enumerate(B) for z in range(x[1], x[2] + 1) for l in (0, 1)]
            occ = {
                q: [
                    j for (zz, j, ll) in st if zz == q[1] and ll == q[2] and cell(j, zz, ll) == cell(B[q[0]][0], zz, ll)
                ]
                for q in pr
            }
            opts = [
                list(range(G)) + (['r'] if any(j != B[q[0]][0] or mut == 'receipt_differs' for j in occ[q]) else [])
                for q in pr
            ]
            iz = sorted({q[:2] for q in pr})
            can = [q for q in iz if (q[1], B[q[0]][0], 2) not in st or mut == 'gap_path']
            for ch in itertools.product(*opts):
                cl = dict(zip(pr, ch))
                # placed on a receipt probe: invalid, and the item alone shows it
                if any(x[3] < 2 and cl[(n, e, x[3])] == 'r' for n, x in enumerate(B)):
                    continue
                if any(
                    x[3] == 2
                    and not all(
                        cl[(n, e, l)] == 'r'
                        or cell(x[0], e, l) in pc
                        or mut == 'overflow_busy'
                        or (mut == 'overflow_both' and l == 1)
                        for l in (0, 1)
                    )
                    for n, x in enumerate(B)
                ):
                    continue
                if mut != 'gap_path' and any(x[3] == 2 and (e, x[0], 2) in st for x in B):
                    continue  # insertion path
                key = lambda q: (cl[q], row(B[q[0]][0], q[1], q[2]))
                gp = [q for q in pr if cl[q] != 'r']
                D = {}
                for q in gp:
                    for j in occ[q]:
                        D[key(q)] = D.get(key(q), 0) + P(j, q[2])
                look = lambda q: cl[q] == 'r' or D.get(key(q), 0) >> 1 == P(B[q[0]][0], q[2]) >> 1
                g1 = mut == 'one_term' or all(T <= v < 2 * T for v in D.values())
                g2 = mut == 'no_match' or all(D.get(key(q), 0) != P(B[q[0]][0], q[2]) for q in gp)
                g3 = mut == 'placed_free' or all(not look((n, e, x[3])) for n, x in enumerate(B) if x[3] < 2)
                need = {q for q in iz if look(q + (0,)) and look(q + (1,))}
                # fraud proofs, from leaves only
                hits = [(q, j) for q in gp for j in occ[q]]
                f1 = any(q != q2 and key(q) == key(q2) for q, _ in hits for q2, _ in hits)
                f2 = any(key(q) == key(q2) and P(j, q[2]) == P(B[q2[0]][0], q2[2]) for q, j in hits for q2 in gp)
                sh = lambda q2: cl[q2] == 'r' or any(
                    key(q) == key(q2) and P(j, q[2]) >> 1 == P(B[q2[0]][0], q2[2]) >> 1 for q, j in hits
                )
                f3 = any(x[3] < 2 and sh((n, e, x[3])) for n, x in enumerate(B))
                shown = {q for q in iz if sh(q + (0,)) and sh(q + (1,))}
                rep = len(set(sto)) < len(sto) or any(j == x[0] and x[1] <= z <= x[2] for x in B for (z, j, _) in st)
                rel = [q for q in can if q in need | shown]
                for m in range(len(rel) + 1):
                    for fl in itertools.combinations(rel, m):
                        fl = set(fl)
                        valid = g1 and g2 and g3 and (mut == 'flagged' or need <= fl)
                        fraud = f1 or f2 or f3 or not shown <= fl
                        yield valid, fraud, rep, B, tuple(sorted(list(st) + [(e, x[0], x[3]) for x in B if x[3] < 3]))


def run(a):
    ids, mut, tb, G = a
    seen = set()
    fr = [((), 0)]
    n = 0
    while fr:
        s = fr.pop()
        if s in seen:
            continue
        seen.add(s)
        st, e = s
        if e < 1:
            fr.append((st, e + 1))
        if len(st) >= 4:
            continue
        ok = set()
        mb = 3 if (not st and e == 0) else 2
        for valid, fraud, rep, B, ns in blocks(ids, st, e, mut, tb, mb, G):
            n += 1
            if mut is None and valid == fraud:
                return ('FRAUDGAP', n)
            if not valid:
                continue
            if rep:
                return ('UNSAFE', n)
            cs = [(z, l, ids[j][l]) for (z, j, l) in ns if l < 2]
            if len(set(cs)) < len(cs):
                return ('MULTI', n)
            if any(l == 2 and not all((z, ll, ids[j][ll]) in cs for ll in (0, 1)) for (z, j, l) in ns):
                return ('OINV', n)
            ok.add(tuple(sorted((x[0], x[1], x[2], x[3] == 3) for x in B)))
            fr.append((ns, e))
        if mut is None:
            it = [(i, a, e, False) for i in range(len(ids)) for a in range(e + 1)] + [
                (i, a, b, True) for i in range(len(ids)) for b in range(e) for a in range(b + 1)
            ]
            for k in range(1, mb + 1):
                for B in itertools.combinations_with_replacement(it, k):
                    sto = [x[0] for x in B if not x[3]]
                    if (
                        len(set(sto)) == len(sto)
                        and not any(j == x[0] and x[1] <= z <= x[2] for x in B for (z, j, _) in st)
                        and tuple(sorted(B)) not in ok
                    ):
                        return ('BLOCKED', n)
    return ('safe', n)


if __name__ == '__main__':
    if len(sys.argv) < 5:
        sys.exit('usage: block_rules.py STRIDE GROUPS JOBS None|CLAUSE..')
    one = [((x0, y0), (x1, 0), u) for x0 in range(2) for y0 in range(2) for x1 in range(2) for u in range(2)]
    tri = list(itertools.combinations_with_replacement(one, 3))
    G = int(sys.argv[2])
    with Pool(int(sys.argv[3])) as Pl:
        for mut in [None if a == 'None' else a for a in sys.argv[4:]]:
            r = Pl.map(run, [(t, mut, tb, G) for t in tri[:: int(sys.argv[1])] for tb in (0, 1)], 2)
            c = {}
            for x, _ in r:
                c[x] = c.get(x, 0) + 1
            print('groups', G, 'stride', sys.argv[1], 'mutation', mut, c, sum(n for _, n in r), flush=True)
