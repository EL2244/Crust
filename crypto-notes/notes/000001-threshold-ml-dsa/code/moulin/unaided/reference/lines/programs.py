"""programs.txt of moulin-unaided."""
import numpy as np
from moulin import layout as L, lin, params, program as G
from moulin.encoding import G as stream, pack
from moulin.field import P, mul
from .tapes import Tape, long, nums

N = 16384
# Table 6: the entries of each round with their counts. An entry with no count takes what the others leave of its round.
LESS = {r: [(21, None)] for r in range(5, 10)}
TESTS = {10: [(23, 6)], 11: [(24, 2)], **{r: [(26, None)] for r in range(12, 17)}, 17: [(27, 5895), (28, 2)]}
ON_S, ON_GAMMA = [(6, 8960), (7, 4096), (8, 2816)], [(15, 2946), (16, 127)]
ENTRIES = {
    "key": {**LESS, **TESTS, 3: [(1, 30984)], 4: [(2, 6), (3, 22497), (4, 5632), (14, 132)], 5: [(5, 5632), (21, None)],
            6: ON_S + [(21, None)], 7: ON_GAMMA + [(21, None)]},
    "wide": {**LESS, **TESTS, 3: [(1, 30984 + 12544)], 4: [(2, 6), (3, 22497)] + ON_S + [(14, 132)], 5: ON_GAMMA + [(21, None)]},
    "batch4": {**LESS, 3: [(1, 62716 * 4)],
               4: [(3, 8835 + 3315 * 4), (9, 2946), (10, 2946), (11, 2816 * 4), (12, 5632 * 4), (13, 128 * 4), ("13 then", 426 * 4), (14, 320 * 4)],
               5: [(17, 2946), (18, 2816 * 4), (21, None), (22, 24 * 4)], 6: [(19, 2816 * 4), (21, None), (22, 210 * 4)],
               7: [(20, 256 * 4), (21, None)], 10: [(23, 2 * 4)], 11: [(25, 3), ("25 then", 120 * 3)]},
    "reshare": {3: [(1, 0)], 4: [(2, 6), (3, 29673), (6, 8960), (9, 2946), (10, 2946)], 5: [(17, 2946)]},
}
SET = {"key": [("sources", 30720, 1), ("sources", 30764, P - 1)],
       "batch4": [(("sources", 1), 676, 1), (("sources", 2), 676, 1), (("sources", 2), 720, 1)]}


def lines():
    out = []
    put = lambda name, text: out.append((name, text))
    cv = np.array([stream("toss", Tape("rid").read(64), 4, Tape("sum").read(64), i, 0).uniform(5895, P) for i in range(1, L.C9 + 1)])
    put("cv", long(pack(cv, P)))
    for kind, B, make in (("key", L.build("key"), lambda cx: G.keygen(cx, cv)), ("wide", L.build("key", 0, True), lambda cx: G.keygen(cx, cv, G.WIDE)),
                          ("batch4", L.build("batch", 4), lambda cx: G.batch(cx, 4, params.SMALL)), ("reshare", L.build("reshare"), lambda cx: G.reshare(cx, cv))):
        x = Tape("program %s slots" % kind).uniform(B.nc * N, P).reshape(B.nc, N)
        for run, at, val in SET.get(kind, []):
            w = B.run_at[run][at:at + 44]
            x[w[:, 0], w[:, 1]] = val
        sh = np.concatenate([x, [mul(x[a], x[b]) for a, b in B.pairs]])
        cx = G.Ctx(B, np.concatenate([sh[B.nc + pi][o] for pi, o in enumerate(B.opened)]))
        rounds, gen, vals, memo = {3: list(cx.log)}, make(cx), None, {}
        try:
            while True:
                fields = gen.send(vals)
                vals = lin.evaluate(fields, sh.ravel(), True, memo)
                rounds[3 + len(rounds)] = list(zip(fields, vals))
        except StopIteration:
            pass
        om = Tape("program %s weights" % kind).uniform(sum(len(v) for r in rounds.values() for _, v in r), P)
        at, W, tot = 0, np.zeros((1, sh.size), dtype=np.int64), 0
        for rno, fs in rounds.items():
            for f, (e, v) in enumerate(fs):
                b = pack(v, P)
                put("%s round %d field %d" % (kind, rno, f), long(b) + " " + b[:16].hex())
                W = (W + lin.adjoint([(e, om[None, at:at + len(v)])], sh.size, 1)) % P
                tot = (tot + int(mul(om[at:at + len(v)], (v - e.const) % P).astype(object).sum())) % P
                at += len(v)
            values, k = np.concatenate([v for _, v in fs]), 0
            rest = len(values) - sum(n or 0 for _, n in ENTRIES[kind][rno])
            for entry, n in ENTRIES[kind][rno]:
                part = values[k:k + (rest if n is None else n)]
                k += len(part)
                put("%s round %d entry %s" % (kind, rno, entry), long(pack(part, P)))
                if entry == 23:
                    put("%s bits of entry 23" % kind, nums(part))
            assert k == len(values), "the entries fill the round"
            put("%s weights to round %d" % (kind, rno), long(pack(W, P)))
        for j, w in enumerate(W.reshape(-1, N)):
            put("%s weights %s %d" % ((kind, "ciphertext", j) if j < B.nc else (kind, "pair", j - B.nc)), long(pack(w, P)))
        put(kind + " tot", str(tot))
    return out
