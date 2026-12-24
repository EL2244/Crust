#!/usr/bin/env python3
"""The main form of proofs/glaze-lasting-pool.md at the constants of its Table 3, with signatures for a stock ML-DSA-87 verifier.
Run: python3 lasting_whole_main.py   (from code/calc/variants; needs packages of ../requirements.txt, numba among them; about five minutes on one thread, 2 GB)

Random sets of 17 among 25 make coins from one dealt store, pass the final check and sign in the early order, with the tree.
Real: the messages of the session with tags, column tests and K1 to K8, the program, links, steering and responses.
Ideal or smaller: key and store are dealt, digits have 3 bits in place of 11, marks lie in memory, and commitments and proofs of scores are ideal.
Each move goes on from a copy of an honest session. Under all rules three parties judge it. Then one test is dropped, and all 17 parties run to the end.
The last lines play limits of section 9 under all rules: copies of a party, repeats of its bytes, 17 stores, faults and two builds. Where 16 parties cheat, the script reads their state and the messages of the honest one.
"""
import copy
import sys

import _lasting_whole as whole
from _lasting_whole import *
from _lasting_whole import _mldsa


class Main(Signer):
    @step("k", "group", "scores", "cells")
    def prove(s, k, group, scores, cells):
        """The step keeps its call before the tests on score, pick and window. With the rule dropped it also writes its next state before them. A refusal sends nothing."""
        later = {}
        s.takes = lambda b, then, **tests: later.update(tests)
        try:
            out = Signer.prove.__wrapped__(s, k, group, scores, cells)
        finally:
            del s.takes
        s.state[k // s.K] = "done" if s.keeps("a failure spends the block") else "proved"
        s.need(**later)
        s.state[k // s.K] = "proved"
        return out


whole.Signer = Main
w, tally, x = world("final", 6), Counter(), None
while tally["sessions"] < 5 or x.called is None:
    x = honest(w, ("main", 18, 2, 0), tally)
ok = report(w, tally, 3) & bytes_agree(x)
judge, cheat, lone, f, n = x.S[:3], x.S[-1], x.S[0], x.f, x.p[x.S[0]].n
bits, unit = bt(T), lambda y: obj(i % f.deg == 0 for i in range(y.p[lone].n))  # unit is the constant 1 in each sample


def fitted(p, cl):
    """The sums of the lanes are moved so that K7 passes."""
    ls = cl.reshape(3, 4) + small_dot(p.fd, p.ct2, 11).reshape(3, 4)
    ls[:, 0] += p.fl.dot(p.sum)
    out = cl.copy()
    out[::4] = (out[::4] + cen(p.tot - cen(ls, p.f.Q).dot(obj(p.f.r["radix"] ** e for e in range(4))), P)) % p.f.Q
    return out


def signed(k, z):
    """The judge: the true total of attempt k misses the window, and the stock verifier accepts the signature."""
    total = x.coin(k)[0] + sum(w[0].theta[x.p[lone].sid, j, k] for j in x.S)
    sig = z and x.sign(k, list(z.values()))
    return bool(sig) and not inside(total) and _mldsa.stock_verify(ps, w[2].pk, b"", x.msg, sig)


def theirs(y):
    """What 16 cheaters hold after Multiply: their phase, and their terms and pads in the product."""
    bad = [p for j, p in y.p.items() if j != lone]
    return sum(p.ph for p in bad), sum(p.ds + p.zs(p.n, "product", p.dg) for p in bad)


def fraction(y, got, by):
    """After a shift of each sample by the constant by: the fraction of 2 by ph / Q for the phase ph of the one honest signer, over Q 2^bits, within 1/32."""
    ph, terms = theirs(y)
    return (P * f.Q * got[lone] - ((2 * by * ph + by * by * unit(y) - terms) % f.Q << bits)) % (f.Q << bits)


def long_shift(judge):
    """Each sample moves by Q / 32, and the projections stay. It gives the number of coefficients of the honest phase that are read right modulo 16."""
    step = f.Q // 32 >> f.t
    y = x.uploaded.branch({"ct": lambda v: v + step * unit(x)}, judge)
    got = y.multiply()
    return got and int(sum((32 * fraction(y, got, step << f.t) + (f.Q << bits)) // (2 * f.Q << bits) % 16 == y.p[lone].ph % 16))


def false_slot(judge):
    y = x.saved.branch({"hidden": bump(x.p[lone].place["m", 1, 3], 1, P)}, judge)
    return y.program() and len(set(y.coin(1))) == 2


def false_leaf(judge):
    """A cheater's leaves hold its shares plus 3 nat, a constant that reads no toss and no coin. It sends the scores and the share of the link that fit these leaves."""
    y, by = x.saved.branch({}), round(3 * NAT)
    p, kept = y.p[cheat], w[0].nodes[x.p[lone].sid, cheat]
    p.e, p.scores = ({k: (v + by) % P for k, v in t.items()} for t in (p.e, p.scores))
    for k in y.o:
        y.o[k][cheat] = p.scores[k]
    w[0].nodes[p.sid, cheat] = p.e, kept[1]
    y.program()
    y.judge, k = judge, next(k for k in y.passing(0) if not inside(y.p[lone].known[k][MASKS] + sum(y.o[k].values()) - by))
    z = y.call(k, 0)
    w[0].nodes[p.sid, cheat] = kept
    return z and signed(k, z)


def after_refusal(_):
    """One honest signer refuses Prove on an attempt outside the window. The 16 cheaters read its share of the link from the kept sum, and the coordinator calls Answer."""
    y = x.ready.branch({})
    k = next(k for k in y.o if y.p[cheat].state[k // x.task[1]] == "scored" and not inside(y.p[cheat].known[k][MASKS] + sum(y.o[k].values())))
    for j, p in y.p.items():
        p.corrupt = j != lone
    got = {j: p.prove(k=k, group=0, scores=y.o[k], cells=y.cells[k]) for j, p in y.p.items()}
    links = {j: m["link"] for j, m in got.items() if j != lone}
    links[lone] = [(y.p[cheat].sums["l", k // 4, i] - sum(v[i] for v in links.values())) % P for i in range(LINK)]
    z = y.each("answer", hand=None, links=links)
    return got[lone] is None and z and signed(k, z)


def stream_of(p, seed):
    """From here on all draws of this party come from a stream of its own."""
    p.net = copy.copy(p.net)
    p.net.rng = np.random.default_rng(seed)
    return p


def moved_run(y, step, G=None):
    """y holds one honest signer and 16 cheaters after Upload. A cheater moves each of its samples by the constant step 2^cut.
    With no G it counts the move as noise. With G it commits to masks that cancel the move in K3 and K4. It gives the run, the product share of the honest signer and the move."""
    p, hand, move = y.p[cheat], y.up[cheat]["hand"], step * unit(y)
    if G is None:
        p.ph, p.ct = p.ph + (move << f.t), p.ct + (move << f.t)
    else:
        vals = (p.vals - np.append(G.astype(object).dot(move << f.t), obj([0] * 12))) % f.Q
        diff, more, tag, cov = p.commit(lone, f.rows(vals), [p.toward(lone, 1, ("cover", e))[0] for e in (0, 1)], "rows")
        p.fresh_rows, hand = {lone: (vals, f.rows(vals), tag, cov)}, {**hand, lone: (diff, more, p.tag(cheat, lone, 1, p.sid, diff, more))}
    y.up = {**y.up, cheat: dict(y.up[cheat], ct=y.up[cheat]["ct"] + move, hand=hand)}
    for j, c in y.p.items():
        c.corrupt = j != lone
    got = y.multiply()
    for j in y.S[1:] if got else ():
        y.p[j].multiply(hand={})
    return y, got, step << f.t


def phase_from(again):
    """again() gives a run after Upload, in which the honest signer holds the same masks, pieces of tosses and draws each time.
    In the second run a move by 2^cut passes as noise, and two product shares give the phase modulo P.
    The first run has shown the matrix G. So in three more runs a long move passes, and each run gives four more bits.
    It gives the first run, the phase modulo P, and the values <a, sk> that the whole phase gives."""
    runs = [moved_run(again(), step) for step in (0, 1)]
    runs += [moved_run(again(), f.Q // (2 * P << 4 * e) >> f.t, runs[0][0].p[cheat].gm) for e in (1, 2, 3)]
    (m0, ph, t0), (m1, _, t1) = [(got[lone], *theirs(y)) for y, got, _ in runs[:2]]
    y = runs[0][0]
    known = (2 * ph + (unit(y) << f.t) << f.t) - t1 + t0
    seen = (P * f.Q * (m1 - m0) - (P * (known * pow(P, -1, f.Q) % f.Q) << bits)) % (P * f.Q << bits)
    low = phase = -f.Q * ((2 * seen + (f.Q << bits)) // (2 * f.Q << bits)) * pow(2 << f.t, -1, P) % P
    for e, run in enumerate(runs[2:]):
        rest = fraction(*run) - (phase * f.Q << bits) // (P << 4 * e + 4)
        phase = phase + (P << 4 * e) * ((32 * rest + (f.Q << bits)) // (2 * f.Q << bits) % 16)
    near_key = (y.up[lone]["ct"] << f.t) + (1 << f.t - 1) + sum(p.pad + p.ax for j, p in y.p.items() if j != lone)  # <a, sk> plus the phase
    return y, low, (near_key - cen(phase, P << 12)) % f.Q


inner = lambda a, key: f.ring.back(f.ring.add(f.ring.mul(a, f.ring.to(f.cut(key))[:, None]), 2), f.Q).reshape(-1)


def copied():
    """The honest signer is copied after Upload, in a session of three samples. It gives the number of coefficients that are read right modulo P, and the number of equations on the lasting key that hold."""
    def again():
        y = x.uploaded.branch({}, [lone])
        stream_of(y.p[lone], 1)
        return y
    y, low, value = phase_from(again)
    return int(sum(low == y.p[lone].ph % P)), int(sum(value == inner(y.p[lone].a, x.disk.sk)))


def started(task, seed, old=None):
    """A new process of the honest signer starts on the bytes that seed stands for. With old, the cheaters send their nonces and their messages of Upload again."""
    if old is None:
        y = Run(w, x.S, task)
        stream_of(y.p[lone], seed)
        y.nonces = y.each("start", S=y.S, task=task)
        y.up = y.each("upload", nonces=y.nonces)
        return y.branch({}, [lone])
    y, p = old.branch({}, [lone]), stream_of(Main(w[0], lone, x.disk), seed)
    p.setup(x.grp, task)
    y.p[lone], p.only = p, [lone]
    y.up = {**old.up, lone: p.upload(nonces={**old.nonces, lone: p.start(S=y.S, task=task)})}
    return y


def at_roots(a, root_):
    """Values at the powers of a root of unity modulo Q, along the last axis."""
    if a.shape[-1] == 1:
        return a
    even, odd = (at_roots(a[..., i::2], root_ * root_ % f.Q) for i in (0, 1))
    odd = odd * obj(pow(root_, i, f.Q) for i in range(odd.shape[-1])) % f.Q
    return np.concatenate([(even + odd) % f.Q, (even - odd) % f.Q], -1)


def repeated():
    """The attack reads five starts of the honest signer on the same bytes, in a session of ten samples; old only supplies the nonces and uploads of the cheaters. Q is 1 modulo 2,048, so the ten equations in the ring are solved root by root. It gives the key."""
    task = "main", 19, 8, 0
    old = started(task, 2)
    y, _, value = phase_from(lambda: started(task, 2, old))
    psi = next(v for v in (pow(a, (f.Q - 1) // (2 * f.deg), f.Q) for a in range(2, 99)) if pow(v, f.deg, f.Q) == f.Q - 1)
    a = f.res(y.p[cheat].n * f.rank, "vec", x.disk.name, y.p[cheat].sid).reshape(-1, f.rank, f.deg)
    rows = list(at_roots(np.concatenate([a, f.cut(value)[:, None]], 1) * obj(pow(psi, i, f.Q) for i in range(f.deg)) % f.Q, psi * psi % f.Q))
    for c in range(f.rank):
        rows[c] = rows[c] * obj(pow(int(v), -1, f.Q) for v in rows[c][c]) % f.Q
        rows = [r if i == c else (r - r[c] * rows[c]) % f.Q for i, r in enumerate(rows)]
    back = at_roots(np.array([r[-1] for r in rows]), pow(psi, -2, f.Q)) * obj(pow(psi, -i, f.Q) for i in range(f.deg)) * pow(f.deg, -1, f.Q)
    return cen(back % f.Q, f.Q).reshape(-1)


def fresh_start():
    """The long move on new bytes, with masks that fit the matrix G of an earlier run."""
    G = moved_run(started(x.task, 3), 0)[0].p[cheat].gm
    return moved_run(started(x.task, 4), f.Q // (2 * P << 4) >> f.t, G)[1]


def opens(key):
    """The coins of the recorded session that a key opens right."""
    slots = f.ring.slots(cen(x.p[lone].sum - inner(x.p[lone].a, key), f.Q))
    return sum(all(slots[at] == x.true[at] for name, at in x.p[lone].place.items() if name[:2] == ("s", k)) for k in x.p[lone].coins)


def stores(count):
    """The shares of this many stores, under the weights of their own set."""
    return opens(sum(f.weight(x.S[:count], j) * f.ring.back(x.disk.share(j)[0][:, :f.rank], f.Q) for j in x.S[:count]).reshape(-1) % f.Q)


def moved_word(j, by):
    """The store of party j with one coefficient of its share moved. No tag on the store is read."""
    bad = copy.copy(x.disk)
    bad.co = [x.disk.co[0] + by * obj(i == 0 for i in range(len(x.disk.co[0])))] + x.disk.co[1:]
    bad.share = lambda i, moved=Disk.share(bad, j): moved if i == j else x.disk.share(i)
    return bad


def marks(part):
    """All follow the steps, and one value changes. share: a coefficient of the share of the prover. tags: a limb of its tags toward the first judge.
    keys, digits, punctured: a limb of the keys, a digit or a seed of a path that the first judge holds on this prover. weights: a limb of the weights on rows that this judge has kept.
    build: this judge reads the vector chi under another label. It gives, for each judge, whether it marks the prover, how many it marks in all, and whether it refuses the next start of this set."""
    y, bad, p = x.uploaded.branch({}, judge), copy.copy(x.disk), None
    bad.keys, bad.punctured = x.disk.keys, x.disk.punctured
    if part == "share":
        y = Run(w, x.S, x.task)
        y.p[cheat].disk = moved_word(cheat, 1)
        y.upload()
        y = y.branch({}, judge)
    elif part == "weights":
        def verify(*a):
            W = p.w[0][0].copy()
            W[0, 0, 0, 0] += 1
            p.w = [W], p.w[1]
            return Main.verify(p, *a)
        p = y.p[lone]
        p.verify = verify
    elif part == "build":
        g = y.p[lone].f = copy.copy(f)
        g.memo, g.res = {}, lambda count, *label: f.res(count, *label, *["other"] * (count == f.m))
    else:
        def read(j, h, *at):
            out = copy.deepcopy(getattr(x.disk, part)(j, h, *at))
            if (j, h) == (cheat, lone) and part == "punctured":
                out[0][(out[0].index(None) + 1) % len(out[0])] = bytes(15) + b"1"
            elif (j, h) == (cheat, lone):
                out.flat[0] = (out.flat[0] + 1) % (1 << DIGIT) if part == "digits" else out.flat[0] + 1
            return out
        setattr(bad, part, read)
        y.p[cheat if part == "tags" else lone].disk = bad
    y.multiply()
    return [(cheat in y.p[h].marks, len(y.p[h].marks), y.p[h].start(S=x.S, task=x.task) is None) for h in judge]


def changed_word(by=12345):
    """One coefficient of the share of the one honest signer has moved by a value that the 16 cheaters know. Its sample then misses by the dense ring element e.
    It gives the number of coefficients at which the product share shows 2 e ph / Q within 1/32."""
    y = Run(w, x.S, x.task)
    for j, p in y.p.items():
        p.disk, p.corrupt = (moved_word(lone, by), False) if j == lone else (x.disk, True)
    got, p = y.upload() and y.multiply(), y.p[cheat]
    times = lambda u, v: f.ring.back(f.ring.mul(f.ring.to(f.cut(u % f.Q)), f.ring.to(f.cut(v % f.Q))), f.Q).reshape(-1)
    e, (ph, terms) = f.weight(y.S, lone) * by * f.ring.back(p.a[:, :, 0], f.Q).reshape(-1), theirs(y)
    seen = P * f.Q * got[lone] - ((times(e, 2 * ph + e - 2 * p.sum) - terms) % f.Q << bits)
    return int(sum(32 * abs(cen(seen - (times(2 * e, y.p[lone].ph) << bits), f.Q << bits)) < f.Q << bits))


ok &= bool(x.saved.branch({}, judge).program())
print("ok  " if ok else "FAIL", "a copy with no change passes the final check")
release = "all 17 answer outside the window, and the stock verifier accepts"
for text, play, rule, gain, won, *seen in (
        ("a long shift of the sums of samples", long_shift, "K4", "the product share of one honest signer shows its phase modulo 16, at all %d coefficients" % n, lambda got: got == n),
        ("a false last opening", lambda who: void(x, who), "K7 class", release, lambda z: signed(1, z)),
        ("the same with fitted lanes", lambda who: void(x, who, more=[("cl", fitted)]), "K8", release, lambda z: signed(1, z)),
        ("a false hidden slot and no other lie", false_slot, "K7 class", "the pool is ready with a false coin", bool),
        ("a leaf with a shifted share", false_leaf, "link sum", release, bool),
        ("Answer after a refusal at the window", after_refusal, "a failure spends the block", release, bool, "window", "block state")):
    ok &= control(w, text, lambda: play(judge), seen or [rule])
    w[0].drop = {rule}
    good = won(play(None))
    w[0].drop = set()
    print("ok  " if good else "FAIL", "the same move without the rule '%s': %s" % (rule, gain), flush=True)
    ok &= good
print("a product share holds %d bits for each coefficient, %.1f more than its class modulo P; the phase of a signer has a deviation of 2^%.1f" % (bits, bits - log(P, 2), log(x.p[lone].ph.astype(float).std(), 2)))
read, held = copied()
print("ok  " if read == held == n else "FAIL", "limit, under all rules: two runs on copies of one honest signer show its phase modulo P at %d of %d coefficients, and five give %d exact equations on the %d coefficients of the lasting key" % (read, n, held, f.nx))
ok &= read == held == n
coins, key = len(x.p[lone].coins), repeated()
good = all(key == x.disk.sk) and opens(key) == coins
print("ok  " if good else "FAIL", "limit, under all rules: five starts of one honest signer on the same bytes, in a session of ten samples, give %d of the %d coefficients of the lasting key, which opens %d of the %d coins of a recorded session"
      % (sum(key == x.disk.sk), f.nx, opens(key), coins), flush=True)
ok &= good & control(w, "the long move after a start on new bytes", fresh_start, ["K4"])
for text, got, want in (("17 stores give the lasting key, which opens %%d of the %d coins of a recorded session" % coins, stores(T), coins), ("control, 16 stores open %d", stores(T - 1), 0),
                        ("a known change in a coefficient of a stored share passes all tests of its holder, and beside 16 cheaters the product share shows four bits of a dense multiple of the phase at %%d of %d coefficients" % n, changed_word(), n)):
    print("ok  " if got == want else "FAIL", "limit, under all rules: " * ("control" not in text) + text % got, flush=True)
    ok &= got == want
one, none = (True, 1, True), (False, 0, False)
for part, text, want in (("share", "a coefficient of the share of an honest prover", [one] * 3), ("tags", "a limb of its tags toward one verifier", [one, none, none]), ("keys", "a limb of the keys of one verifier", [one, none, none]),
                         ("digits", "a digit of one verifier", [one, none, none]), ("punctured", "a seed of a path of one verifier", [one, none, none]), ("weights", "a limb of the weights on rows at one verifier", [(True, 16, True), none, none]),
                         ("build", "the label of chi in the build of one verifier", [(True, 16, True), (False, 1, True), (False, 1, True)])):
    got = marks(part)
    print("ok  " if got == want else "FAIL", "limit, under all rules: with a change in %s, %d of 3 verifiers mark the prover; they hold %s marks, and %d refuse the next start of this set"
          % (text, sum(v[0] for v in got), ", ".join(str(v[1]) for v in got), sum(v[2] for v in got)), flush=True)
    ok &= got == want
print("all checks and controls hold" if ok else "FAILED")
sys.exit(0 if ok else 1)
