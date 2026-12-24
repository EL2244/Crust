# Authority under stocked row keys; free-term model (names only; ideal signatures; a test, not a proof).
import itertools as I, random
from multiprocessing import Pool

RG = [(0, 1), (0, 2), (1, 2)]


def run(M, acc, P=2, cap=260):
    # acc: name -> (t,[member..]); member 'x*' corrupt. V victim, W second roster of the same members, A thief; b batch, omega window
    hon = lambda X: [m for m in acc[X][1] if m[0] != "x"]
    key = lambda m, X, cid, b, omega: (
        "k",
        m,
        None if "key_avk" in M else X,
        None if "key_cid" in M else cid,
        b,
        None if "key_window" in M else omega,
    )
    bad = ("k", "bad")
    certs = set()  # refills are free (no press): worst case
    for X in "VW":
        for m in hon(X):
            for cid in (0, 1):
                for b in (0, 1):
                    lv = [(key(m, X, cid, b, omega), omega) for omega in (1, 2)] + (
                        [(bad, 2)] if "hostroot" in M or (cid == 0 and "ct_cid" in M) else []
                    )  # cid 0 = another branch, under which a fault gave the thief a certified row key
                    for k, omega in lv:
                        certs.add((m, None if "ct_avk" in M else X, None if "ct_cid" in M else cid, b, k, omega))
    keys = [bad] + sorted({c[4] for c in certs if c[4] != bad and c[4][3] in (1, None)}, key=str)
    gs = [(X, omega) for X in "VWA" for omega in (1, 2)]
    bodies = [
        (ds, mm) for c in (1, 2) for ds in I.product(gs, repeat=c) for mm in (0, 1) if any(d[0] != "A" for d in ds)
    ]
    tx = lambda p, k: (p if "tx_memo" not in M else p[0], None if "tx_kd" in M else k)
    reqs = []
    for p in bodies:
        c = len(p[0])
        for X in "VW":
            for m in hon(X):
                for lo, hi in RG:
                    if hi > c or not (all(p[0][j][0] == X for j in range(lo, hi)) or "dcell" in M):
                        continue
                    for k in keys:
                        reqs.append(("h", m, X, p, lo, hi, k, None))
                    if (lo, hi) == (0, c) or "whole" in M:
                        for b in (0, 1):
                            for omega in (1, 2):
                                if not (all(p[0][j][1] == omega for j in range(lo, hi)) or "dev_window" in M):
                                    continue
                                own = key(m, X, 1, b, omega)
                                for k in (keys if "dev_kd" in M else [own]):
                                    reqs.append(("r", m, X, p, lo, hi, k, own))
    random.seed(5)
    R = [r for r in reqs if r[0] == "r"]
    th = ok = 0
    sets = [()] + [(r,) for r in random.sample(R, min(len(R), cap))] + [(r,) for r in random.sample(reqs, cap // 2)]
    if P > 1:
        for r in random.sample(R, min(len(R), cap)):
            same = [q for q in reqs if q[3] == r[3] and q[6] == r[6] and q != r]
            sets.append((r, random.choice(same) if same else random.choice(reqs)))
            sets.append((r, random.choice(R)))
    for S in sets:
        logs = set()
        sig = set()
        rows = set()
        for kind, m, X, p, lo, hi, k, own in S:
            logs.add((m, X, p, k, lo, hi))
            if kind == "h":
                sig.add((m, None if "msg_tx" in M else tx(p, k), lo, hi))
            else:
                rows.add((own, None if "row_tx" in M else tx(p, k)))

        def cnt(p, k, j):
            X, omega = p[0][j]
            t, pl = acc[X]
            best = 0
            ln = {
                q
                for q, m in enumerate(pl)
                for c in certs
                if c[0] == m
                and c[1] in (X, None)
                and c[2] in (1, None)
                and (c[4] == k or "tie" in M or ("tie_first" in M and j > 0))  # every group's link opens D_0
                and (c[5] == omega or "leaf_window" in M)
            }
            for lo, hi in RG:
                if not lo <= j < hi and "lohi" not in M and not ("lohi_gated" in M and ln):
                    continue
                sg = {
                    q
                    for q, m in enumerate(pl)
                    if m[0] == "x" or (m, None if "msg_tx" in M else tx(p, k), lo, hi) in sig
                }
                best = max(best, len(sg) + len(ln) if "distinct" in M else len(sg | ln))
            return best >= t

        for p in bodies:
            for k in keys:
                row = k == bad or (k, None if "row_tx" in M else tx(p, k)) in rows or "norow" in M
                if not row:
                    continue
                c = len(p[0])
                if not all(p[0][j][0] == "A" or cnt(p, k, j) for j in range(c)):
                    continue
                met = all(
                    p[0][j][0] == "A"
                    or sum(
                        1
                        for m in acc[p[0][j][0]][1]
                        if m[0] == "x"
                        or any(
                            l[0] == m
                            and l[1] == p[0][j][0]
                            and l[2] == p
                            and l[3] == k
                            and l[4] <= j < l[5]
                            and all(p[0][z][0] == l[1] for z in range(l[4], l[5]))
                            for l in logs
                        )
                    )
                    >= acc[p[0][j][0]][0]
                    for j in range(c)
                )
                if met:
                    ok += 1
                else:
                    th += 1
    return th, ok, len(sets)


W = [
    {"V": (1, ["a"]), "W": (1, ["b"]), "A": (1, ["x"])},
    {"V": (2, ["a", "b"]), "W": (2, ["a", "x1"]), "A": (1, ["x"])},
    {"V": (2, ["a", "x1", "b"]), "W": (2, ["x2", "a"]), "A": (1, ["x"])},
    {"V": (3, ["a", "x1", "b"]), "W": (2, ["b", "a"]), "A": (1, ["x"])},
]
mut = [
    "",
    "key_avk",
    "ct_avk",
    "key_avk+ct_avk",
    "key_cid",
    "ct_cid",
    "key_window",
    "leaf_window",
    "dev_window",
    "hostroot",
    "tx_memo",
    "tx_kd",
    "msg_tx",
    "row_tx",
    "dcell",
    "whole",
    "dev_kd",
    "lohi",
    "lohi_gated",
    "tie",
    "tie_first",
    "distinct",
    "norow",
]


def job(m):
    return m or "none", tuple(map(sum, zip(*[run(set(m.split("+")), a, cap=(120 if not m else 40)) for a in W])))


if __name__ == "__main__":
    print("clause struck: (thefts, accepted, press sets)")
    with Pool() as p:
        for m, o in p.imap(job, mut):
            print(m, o, flush=True)
