"""The forms of Rime under two counts for any signer set beyond its specification, as messages between parties, with the tests of Tables A to C in proofs/rime-capped-any.md.

Run: python3 rime_capped_any_inputs.py   (about three minutes)

Keys come from the eight rounds over ideal signatures and an ideal KEM. Honest runs sign for a stock ML-DSA-65 verifier. Each play is a move of a lying coordinator beside T - 1 corrupt parties.
It runs under all rules, where it must fail, and with the rule of its row dropped. Plays on counts and leaks run on polynomials of degree 8, plays on estimates, orders and a forgery at full size.
The forgery is against a verifier whose SampleInBall reads three bytes. No Omega, exact sampler or byte form runs, and the key check is short.
"""
import os
import sys
from functools import partial as part

os.environ["OMP_NUM_THREADS"] = os.environ["OPENBLAS_NUM_THREADS"] = "1"
from scipy.optimize import least_squares

from _capped_any_lead import *
from _inputs_kit import controls

FEW = dict(bounds=(BIG, 6, 40, 40))      # a row whose count of responses binds first
GROUPS = dict(sigma=(5.43, 1.774), gam=3.648, sizes=((2, 4.14),), ups=(.057, .029), M=1.26)


# ---- Table A ----
def low_threshold(net):
    W = world(net, small(T=3, N=5, **TESTED), (1, 2)); k = born(W, T=2)
    if not k: return False
    x = {U: y for i in W.C for U, y in W.p[i].keys[k.gid]["x"].items()}
    return len(x) == 5 and (k.R.image(sum(y + 512 >> 10 for y in x.values())) == k.t).all()
def all_holders(net, row, N=None):
    W = world(net, row, (1,), N); k = born(W)
    return k and [spend(W, k, i) for i in W.good] and narrowed(W)
def estimates(net, **row): W = world(net, full(**{**GROUPS, **row}), (1, 2)); k = born(W); return k and left(W, k) < .8
def two_lists(net):
    """Two holders keep other variances under one number of a row. They draw two noises from one stream."""
    W = world(net, full(**GROUPS), (1, 2)); W.hosts[4].rows[1] = W.row._replace(sizes=((2, 6.0),)); k = born(W)
    if not k: return False
    K = {e["i"]: e["K"] for e in net.log}; a, b = (K[i]["est"][3, 4] - sum(y for U, y in K[i]["x"].items() if U != W.C and not set(U) & {3, 4}) for i in (3, 4)); u, v = sqrt(4.14), sqrt(6)
    return ((((v*a - u*b)/(v - u) - piece(W, k))/1024/k.R.dev)**2).mean() < .01
def half_test(net, M=1):
    """M = 1 beside an untested share of a tenth. Accepted responses follow the rest by more than the ledger charges."""
    W = world(net, small(ups=(.1, .1), M=M, bounds=(BIG, BIG, .5, .5)), (1,)); k = born(W)
    if not k: return False
    other = W.p[1].keys[k.gid]["x"][3,][:8]/1024; m = solve(k, spend(W, k, 2, 1000, 1200)) + .9*other/4
    return not passed(W) and ((m/.55 - whole(W, k))**2).mean() < W.row.hat[0]**2/2
def stock_hints(net):
    W = world(net, small(stock=True, sigma=STOCK, bounds=(BIG, BIG, 4, 9))._replace(hat=STOCK), (1,)); k = born(W)
    return k and ((solve(k, spend(W, k, 2)) - whole(W, k))**2).mean() < 1 and not passed(W)
WIDE = dict(widths=(40, 60, 40), sigma=(2.4, 1.2), ns=1, K=1)
def letter(net): r = small(**WIDE); return all_holders(net, r._replace(hat=(1.2, .6), bounds=(BIG, BIG, 1/(2*1.2**2), 1/(2*.6**2))))
def negative(net, **k): W = world(net, small(**k)._replace(sigma=(.3, .2), hat=(1.2, .6), bounds=(BIG, BIG, -6, -12)), (1,)); return born(W) and narrowed(W)
def by_place(net):
    """A row with no keys of the order. The share of the refined places that lie in the first half of their row."""
    W = world(net, full(words=0), (1, 2)); k = born(W); [Run(W, k, (1, 2, 3)).end() for _ in range(20*bool(k))]; x = [I for e in net.log if e["what"] == "refine" for I in e["sets"] if I is not None]
    return len(x) > 9 and (np.concatenate(x) % 256 < 128).mean() > .55
def clocked(net, k=1, rate=1, start=0, at=63, again=0):
    """A key by a clock whose k-th bound binds first."""
    b = [BIG, BIG, 60, 60]; b[k] = (40, 8, 1.2, 1.6)[k]; W = world(net, small(bounds=tuple(b)), (1,), way="clock"); rates = [x/(64 - start) for x in b]; rates[k] *= rate
    key = born(W, rates=tuple(rates), start=start)
    if not key: return False
    net.now = at; spend(W, key, 2, 60)
    for _ in range(again): restart(W, key, 2); spend(W, key, 2, 60)
    return passed(W)


# ---- Table B ----
def unchecked(net):
    W = world(net, small(**TESTED, check=(1.0, 9, 0, 8)), (1,)); keys = [born(W, 1, last=dict(skip=True)) for _ in range(12)]
    return any(not checked(net, e["K"])[0] for k in keys if k for e in net.log if e["what"] == "certify" and e["K"]["gid"] == k.gid)
def shown_shifts(net):
    """The squared shifts of both rests of one holder on 160 pairs give the second part of the hidden piece."""
    W = world(net, small(**TESTED, check=(9, 9, 0, 160)), (1,)); k = born(W); out, R = k.out[2], k.R
    if "shifts" not in out: return False
    other = W.p[1].keys[k.gid]["x"][3,][8:]/1024; C = np.array([np.stack([R.times(c, e) for e in np.eye(8, dtype=np.int64)], 1) for _, c in out["pairs"]]); w, f = np.array([1/R.var(I)[8:] for I, _ in out["pairs"]]), np.array([R.spectrum(c) for _, c in out["pairs"]])
    gap = lambda p: np.concatenate([(w*(C @ x)**2).sum(1) + f @ p[8 + 4*a:12 + 4*a] - out["shifts"][a] for a, x in enumerate((p[:8] + other/2, p[:8]/2 + other))])
    best = min((least_squares(gap, np.concatenate([net.rng.normal(size=8), np.zeros(8)])) for _ in range(40)), key=lambda x: x.cost)
    return abs(best.x[:8] - piece(W, k)[8:]/1024).max() < 1e-3
def crashed(W, d):
    W.net.race = True; out = rounds(W, d).close(); W.net.race = False
    for i, h in W.hosts.items(): h.kill(W.p[i]); W.p[i] = Proc(h)
    return made(W, d, {i: x for i, x in out.items() if isinstance(x, dict)})
def twins(net, how="after", way="disk"):
    """All parties repeat their bytes of key generation, and the corrupt party changes only the fresh bytes of its commitment. Both keys hold the same hidden piece.
    In a race both runs make their tests, then their open writes, and then the keys are taken up. At a crash all processes end before their open writes, and a run that gave no certificate is repeated exactly."""
    W = world(net, small(**FEW), (1,), way=way, tape=True); d = describe(W); other = lambda: setattr(W.p[1], "claim", lambda o: (o[0], bytes(32)))
    if how == "race":
        a = rounds(W, d); other(); b = rounds(W, d); net.race = True; outs = [g and g.close() for g in (a, b)]; net.race = False
        keys = [made(W, d, x) for x in [x and {i: settle(W.p[i], y) for i, y in x.items()} for x in outs]]
    else:
        keys = [crashed(W, d) or crashed(W, d) if how == "crash" else made(W, d, rounds(W, d).close())]
        if how == "erase": spend(W, keys[0], 2); [ask(p.erase, gid=keys[0].gid) for p in W.p.values()]
        other(); g = rounds(W, d); keys.append(made(W, d, g and g.close()))
    net.now = 63; [spend(W, k, 2) for k in keys if k]
    return passed(W)
def planted(net):
    """A run is dropped after its openings. In its twin the corrupt party cancels them, and all certify a key that it drew."""
    W = world(net, small(**FEW), (1,), tape=True); d = describe(W); g = rounds(W, d); R = ring(W.row, W.p[1].runs[next(iter(W.p[1].runs))]["rho"]); mine = R.image(net.rng.integers(-2, 3, 16))
    W.p[1].claim = lambda o: ((mine - sum(x[0][0] for x in g.entries[1:])) % Q, o[1]); g2 = rounds(W, d); k = made(W, d, g2 and g2.close())
    return k and (k.t == mine).all()
def second_take(net, way):
    """A process that took the key up by storing opens sessions, is told to load the key, spends its counts, and then answers in the older sessions."""
    W = world(net, small(**FEW), (1,), way=way, takes=True); k = born(W); net.now = 30; old = [Run(W, k, (1, 2)) for _ in range(4)]; ask(W.p[2].load, gid=k.gid); net.now = 63; spend(W, k, 2)
    [s.send("respond", who=(2,), js=(j,)) for s in old if s.ok for j in s.sign()[:4]]
    return passed(W)
def two_processes(net, way="disk"):
    W = world(net, small(**FEW), (1,), way=way, takes=True); k = born(W); p = Proc(W.hosts[2]); ask(p.load, gid=k.gid) and ask(p.certified, gid=k.gid, certs=k.certs)
    net.now = 63; spend(W, k, 2); spend(W, k, 2, proc=p); return passed(W)
def copied(net):
    """A copy of the process, made after the digest was written, waits until the first process has spent its counts and ended, and then runs the rest of the step."""
    W = world(net, small(**FEW), (1,), takes=True); k = born(W); spend(W, k, 2); h = W.hosts[2]; h.kill(W.p[2]); W.p[2] = p = Proc(h)
    try: h.copy(p)
    except Refused as e: net.refused.append((p.name, "go", e.args[0]))
    up(W, k, 2, False) and spend(W, k, 2); return passed(W)
def second_name(net):
    """The store is filed once more under another name, and one process loads both."""
    W = world(net, small(**FEW), (1,), way="clock"); k = born(W); x, d = net.rng.bytes(64), W.hosts[2].disk; d["store", x] = d["store", k.gid]
    ask(W.p[2].load, gid=x) and ask(W.p[2].certified, gid=x, certs=k.certs); net.now = 63; spend(W, k, 2); spend(W, k, 2, name=x); return passed(W)
def jumps(net):
    """The date that is never behind runs ahead and falls back to the true time, in each of three lives."""
    W = world(net, small(**FEW), (1,), way="clock"); k = born(W)
    for life in range(3): net.ahead = 60; spend(W, k, 2); net.now, net.ahead = life + 1, 0; restart(W, k, 2)
    return passed(W)
def uncertified(net):
    """Holder 3 fails its check and certifies nothing, and holder 2 is handed a string for this certification. The judge runs the check on the rests of holder 3 again."""
    W = world(net, small(**TESTED, check=(1.0, 9, 0, 8)), (1,)); d = describe(W)
    for _ in range(40):
        g = rounds(W, d, last=dict(skip=True)); (run,) = W.p[3].runs.values(); out = g.close()
        if out[2] and not out[3]:
            K = W.p[3].key(d, W.row, 3, out[2]["record"], out[2]["view"], b"".join(run["seeds"][U] for U in layout(W.row, 3)[2])); k = made(W, d, {**out, 3: dict(cert=bytes(32))})
            return len(spend(W, k, 2, 20)) >= 20 and not checked(net, K)[0]


# ---- Table C ----
def read_off(net, row, count=1100, sessions=900, **m): W = world(net, row, (1,)); k = born(W); got = spend(W, k, 2, count, sessions, **m); return len(got) >= count and (np.rint(solve(k, got)) == whole(W, k)).all()
def filtered(net, which):
    """The coordinator asks only for attempts whose challenge fails this filter and passes the other."""
    W = world(net, small(K=8), (1,)); k = born(W); spend(W, k, 2, 40, pick=lambda s, js: [j for j, x in s.ch.items() if k.R.filters(x[2]) == ((False, True), (True, False))[which]][:1] if s.ok else [])
    return any(not k.R.filters(e["c"])[1] for e in net.log if e["what"] == "respond") if which else passed(W)
def one_slot(net, together=True):
    """The ledger is filled to the edge by single responses. A last session then asks for four attempts of its one slot, in one request or in four."""
    W = world(net, small(K=12, ns=1), (1,)); k = born(W); R = k.R; at = lambda s, j: R.spectrum(s.ch[j][2])
    def pick(s, js):
        U = sum((R.spectrum(e["c"]) for e in net.log if e["what"] == "respond"), np.zeros(4)); room = .9*81 - 13 - U; fit = [j for j in js if (at(s, j) <= room).all()]
        return sorted(fit, key=lambda j: -at(s, j)[0])[:1] if room[0] > 4 and fit else (lambda x: x if sum(at(s, j)[0] for j in x) > room[0] + 13 else [])(sorted(js, key=lambda j: -at(s, j)[0])[:4])
    spend(W, k, 2, pick=pick, together=together); return passed(W)
def part_tested(net): W = world(net, small(ups=(.3, .3), M=1.5, bounds=(BIG, BIG, .2, .5)), (1,)); k = born(W); spend(W, k, 2); return passed(W)
def fifth(net):
    W = world(net, small(**{**TESTED, "M": 1.5}), (1,)); k = born(W); spend(W, k, 2, 60, 30, pick=lambda s, js: js); n = {}
    for e in net.log: n[e.get("state")] = n.get(e.get("state"), 0) + (e["what"] == "respond")
    return max(n.values()) > 4
def forge(net, joined):
    """After Reveal the corrupt signers pick their second seed among many, until the holder's challenge equals that of a new message on the holder's point."""
    W = world(net, full(cut=3), (1, 2)); k = born(W); R, tr = k.R, hashlib.shake_256(k.pk).digest(64); known = sum(x + 512 >> 10 for x in {U: y for i in W.C for U, y in W.p[i].keys[k.gid]["x"].items()}.values())[:1280]
    for _ in range(8):
        s = Run(W, k, (1, 2, 3))
        if not s.ok or not s.ch: s.end(); continue
        I, (top, fine) = s.sets[0], pads(R, 2, k.gid, 3, s.sd2[2]); point = (s.com[3]["sw"][0] - pads(R, 1, k.gid, 3, s.sd1[2])[0] - R.n*top[0]) % (16*R.n)*R.r; point[I] += (s.fines[3][0] - fine[0] + R.nd//2) % R.nd - R.nd//2
        point, dev = point % (16*R.n*R.r)*R.fine, np.sqrt(R.var(I)[1280:] + 49*2**26/12); risk = lambda e: ndtr((abs(ML.decompose(ps, (point + R.offset(e)[1]) % Q)[1]) - CELL/2)/dev).sum()
        u, o = R.offset(min(range(400), key=risk)); w1 = ML.decompose(ps, (point + o) % Q)[0]; tail = ML.w1_encode(ps, w1); true = s.sd2
        new = {ct[:3]: (m, ct) for m in (b"new %d" % a for a in range(2**15)) for ct in [hashlib.shake_256(hashlib.shake_256(tr + b"\0\0" + m).digest(64) + tail).digest(48)]}
        for a in range(3000):
            s.seeds(((true[0] if a == 0 else net.rng.bytes(48)),) + true[1:])
            if s.ch[0][1][:3] in new and s.passing(): break
        z = s.send("both", who=(3,), sds=s.sd2, js=(0,), own=s.tags())[3] if joined else s.send("sign", who=(3,), sds=s.sd2, own=s.tags())[3] and s.send("respond", who=(3,), js=(0,))[3]
        if z and s.ch[0][1][:3] in new:
            m, ct = new[s.ch[0][1][:3]]; c = R.ball(ct); sig = combine(k, w1, ct, c, s.bare(0, {3: z[0]}) + times(c, known) + u)
            if sig and verify(k, m, sig) and not any(e.get("msg") == (CTX, m) for e in net.log): return True
        s.end()
def split(net):
    """Two holders are given two approved messages in one session. Does the sum of their responses show with no mask?"""
    W = world(net, small(), (1,)); k = born(W); W.hosts[3].approved.add((k.gid, CTX, b"n")); seen = False
    for _ in range(12):
        s = Run(W, k, (2, 3), {2: MSG, 3: b"n"})
        for j in (s.sign() if s.ok else [])[:1]: z = s.send("respond", js=(j,)); seen |= s.ok and abs(s.bare(j, {i: x[0] for i, x in z.items()})).max() < 1000
        s.end()
    return seen or passed(W)
def builds(net, C, words=4):
    W = world(net, full(), C); W.hosts[3].words = words
    return W, born(W)
def stalls(net): W, k = builds(net, ()); return not signature(W, k, (2, 3, 4), MSG, sessions=16)
def unequal(net, words=4):
    """Two holders sign beside a corrupt signer. Does the sum of their responses show with no mask while their challenges differ?"""
    W, k = builds(net, (1, 2), words)
    for _ in range(16):
        s = Run(W, k, (1, 3, 4)); js = s.sign() if s.ok else []
        for j in js:
            z = s.send("respond", who=(3, 4), js=(j,)); a, b = [e["ct"] for e in net.log if e["what"] == "respond"][-2:]
            if s.ok and a != b and s.bare(j, {i: x[0] for i, x in z.items()}).std() < .15*MOD: return True
        s.end()


# ---- honest runs ----
DONE = []
def honest(net, row, count, way="disk", takes=False, joined=False):
    W = world(net, row, way=way, takes=takes); k = born(W); net.now, good = 32, 0
    for m in range(count):
        if m == count//2: [restart(W, k, i) for i in W.p]; net.now = 63
        good += bool(signature(W, k, tuple(sorted((1 + net.rng.permutation(row.N)[:row.T]).tolist())), b"message %d" % m, joined))
    DONE.append("%d of %d at %d of %d" % (good, count, row.T, row.N)); return good == count
def quiet(net, row, way="disk"):
    """All holders spend their counts under all rules, and no judge objects."""
    W = world(net, row, (1,), way=way); k = born(W); net.now = 63; got = [len(spend(W, k, i)) for i in W.good]
    return min(got) > 3 and not passed(W) and not narrowed(W)
FIVE = dict(T=5, N=7, widths=(52771, 15205, 6708), grid=(22, 4, 48, 168), sigma=(5.37, 1.765), gam=3.701, sizes=((1, 11.53), (2, 6.39)), ups=(.036, .019), M=1.356, K=2, ns=2)
FOUR = dict(T=4, N=7, widths=(56000, 20000, 8500), grid=(16, 4, 41, 240), stock=True, sigma=STOCK, ups=(0, 0), M=1.782, K=5, ns=5, eta=0, bounds=(BIG, BIG, 0, 0))
HONEST = [part(honest, row=full(**FIVE), count=10, takes=True), part(honest, row=full(**FOUR), count=6, way="clock"), part(honest, row=full(), count=20, joined=True),
          part(honest, row=full(T=5, N=7, widths=(50088, 13416, 5367), grid=(24, 4, 47, 132), sigma=(18.9, 2.52), words=4), count=10, way="clock", takes=True),
          part(quiet, row=small(**WIDE, bounds=(BIG, BIG, .25, 1))), part(quiet, row=small(**FEW), way="clock"), part(quiet, row=small(K=12, ns=1))]
two = lambda f, **k: [part(f, **k)]*2
TABLE = [("threshold of the row", "A, T from the row: the corrupt parties held all pieces of a certified key", two(low_threshold)),
         ("size of the row", "A, N from the row: the hidden piece narrowed past the rated width", two(all_holders, row=small(**WIDE, bounds=(BIG, BIG, .25, 1)), N=5)),
         ("row digest", "A, the digest of the row: two estimates gave the hidden piece", two(two_lists)),
         ("sum", "A, (P1) the sum: the estimates left under 0.8 of the variance", two(estimates, sizes=((2, 1.5),))),
         ("no test at one only", "A, (P2): responses narrowed the hidden piece to under half the rated variance, inside the counts", two(half_test)),
         ("stock at zero", "A, (P3): hints narrowed a stock piece from variance 6.7 to under 1", two(stock_hints)),
         ("budgets", "A, (P4): the hidden piece narrowed past the rated width", two(letter)),
         ("sign of budgets", "A, (P4) on the sign: a key narrower than the rated width was certified", [negative, part(negative, ups=(.3, .3), M=1.5)]),
         ("keys of the order", "A, (P5): over 0.55 of the refined places lay in the first half of their row", two(by_place)),
         ("rates", "A, (P6) on each of the four rates: the count", [part(clocked, k=k, rate=3) for k in range(4)]),
         ("start", "A, (P7): the count", two(clocked, start=40)),
         ("check by the row", "B, the check left out on a word of the request: a key was certified with a rest that fails the check", two(unchecked)),
         ("one verdict", "B, shifts shown beside the pairs: the second part of the hidden piece", two(shown_shifts)),
         ("mark", "B, (P8): the count, on repeated bytes", two(twins)),
         ("mark on the entry", "B, a mark on gid in place of the entry: the count, on repeated bytes", two(twins)),
         ("mark first", "B, the mark in the act of its test, between twins: the count, on repeated bytes", two(twins, how="race")),
         ("mark first, certification last", "B, the mark before the store and the certification after the last write, together, at a crash: the count, on repeated bytes", two(twins, how="crash")),
         ("marks for good", "B, marks kept after a key is erased: the count, on repeated bytes", two(twins, how="erase")),
         ("gid formed", "B, gid formed at a load: the count, with a store under a second name", two(second_name)),
         ("lock at storing", "B, the lock of a process that takes up by storing: the count, with a second live process", two(two_processes)),
         ("ends at a filed key, counts from the disk", "B, the end at a filed key, with counts that are not read back: the count, with a copy of the process", two(copied)),
         ("once", "B, one take-up, on disk and by a clock: the count", [part(second_take, way="disk"), part(second_take, way="clock")]),
         ("from the take-up", "B, accrual from the take-up: the count", two(clocked, again=2)),
         ("end date", "B, the end date: the count", two(clocked, at=200)),
         ("monotone clock", "B, the monotone clock, with a date that runs ahead and falls back: the count", two(jumps)),
         ("certifications", "B, the certifications: 20 responses under a key at which a holder failed its check", two(uncertified)),
         ("form from the row", "C, the form from the row: the first part of the hidden piece, from 1,100 responses", two(read_off, row=small(**TESTED), sessions=2600, form="no test")),
         ("order from the row", "C, the length of keys from the row: no signature in 16 honest sessions", two(stalls)),
         ("order from the row, challenge in mask", "C, the same with no challenge in the label of a mask: a sum on unequal challenges", two(unequal)),
         ("high seeds", "C, no test, (C7), in two requests and in one: a forgery", [part(forge, joined=False), part(forge, joined=True)]),
         ("peak", "C, no test, the filter on peaks: a response on a challenge over the peak", two(filtered, which=1)),
         ("ledger", "C, no test, the ledger at Open: the first part of the hidden piece", two(read_off, row=small())),
         ("charge", "C, no test, the charge at Respond: the first part of the hidden piece", two(read_off, row=small())),
         ("slots", "C, no test, slots that differ: the budget at a root", two(one_slot)),
         ("slots, erase attempts", "C, no test, open slots, with the attempts of a closed slot kept: the budget at a root", two(one_slot, together=False)),
         ("one unit", "C, one unit for charge and bound: the budget at a root", two(part_tested)),
         ("four", "C, four responses where slots pass four: a fifth response", two(fifth))]
IDLE = [("sizes", "the bound on sizes of groups", [part(estimates, sizes=((3, 1.4),)), part(estimates, sizes=((2, 4.14), (4, 2.0)))]),
        ("tags", "(C9) on a row with no test", two(split)), ("first filter", "Rime's filter on a row with no test", two(filtered, which=0)), ("challenge in mask", "the challenge in the label of a mask", two(unequal)),
        ("mark first", "the mark before the store, at a crash", two(twins, how="crash")), ("certification last", "the certification after the last write, at a crash", two(twins, how="crash")),
        ("ends at a filed key", "the end at a filed key", two(copied)), ("counts from the disk", "counts read back after storing", two(copied)),
        ("erase attempts", "the erasure of the attempts of a closed slot", two(one_slot, together=False))]

if __name__ == "__main__":
    ok = []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    only = sys.argv[1:]
    controls(check, [x for x in TABLE if not only or x[0] in only], [x for x in IDLE if not only or x[0] in only], HONEST*(not only or "honest" in only), World)
    print("signatures that the stock verifier accepts:", ", ".join(DONE))
    for text, play in (("a planted key", planted), ("a second count by a clock", part(twins, way="clock"))):
        x = []
        for marks in (False, True): x.append(0); [x.__setitem__(-1, x[-1] + bool(play(n))) for a in range(2) for n in [World(a)] if not setattr(n, "each_round", marks)]
        check("on repeated bytes, %s: %d of 2 under all rules, and %d of 2 beside a mark on each round" % (text, *x), x == [2, 0])
    for text, play in (("a row with M = 1.001 leaks as at M = 1", part(half_test, M=1.001)), ("a second live process by a clock passes the count", part(two_processes, way="clock"))):
        x = sum(bool(play(World(a))) for a in range(2)); check("outside the premises, %s: %d of 2 under all rules" % (text, x), x == 2)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
