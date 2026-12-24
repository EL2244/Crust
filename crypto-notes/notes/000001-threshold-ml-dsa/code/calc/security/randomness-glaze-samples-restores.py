"""Glaze on samples: a disk that is restored after each failure shows all digits of a pair, and then a long shift passes the early test.

Run: python3 randomness-glaze-samples-restores.py      (needs the packages of ../requirements.txt; about six minutes on four cores)
Models: steps 0 to 6 of a session of proofs/glaze-lasting-samples.md on the parties of variants/_lasting_samples_full.py, at the constants of its Table 1:
20 columns, digits of 11 bits, samples, counters, two tosses and one verdict. The store is dealt. Two parties sign at T = 2, and the pool has two samples and no List.
Party 0 is honest. Each session is a new process on its disk, with fresh bytes. Party 1 and the coordinator are the adversary.
The duty: the list of marks never goes back. The event: after each failure the disk of party 0 returns to its state before the mark.
The move. At Upload party 1 gives one value a long noise and picks the counters so that one key is one more just if the digit of one column passes a threshold.
It forms its hash for one side of the threshold, and the reply to the early test tells the side. With all digits it forms the hash for a false claim, which covers a long shift of the sums.
Halving runs on whole sessions, which stop at K4. Single steps take too many sessions for that, so they run on the part that reads digits:
samples, counters, a toss of the verifier, the column test and one linear claim on the values. Four workers share the columns, and each search on a column knows no other digit.
Not played: the way from product shares on long shifts to the engine key, which variants/engine_carries_lasting_full.py runs.
Controls: the same search on a disk that keeps its marks, and the long shift with one wrong digit.
"""
from multiprocessing import get_context

from _glaze_samples_quick import *

Q, S, TASK = Q2 // P, [0, 1], ("late", 1, 1, 1)
STEP, UNIT = P // SHIFTS, 1 << CUT[Q]


class Honest(Holder):
    """A process on the disk of its party, with the tests on counts, ranges and listed samples."""

    def __init__(s, net, i):
        super().__init__(net, i, net.disk)
        s.marks = net.marks[i]
        s.setup(None, TASK)

    def listed(s): return None
    def carried(s, e): return None
    def tossed(s, got): pass
    def tag(s, j, h, *x): return Holder.tag(s, j, h, *x, *([s.ys["top"] if j == s.i else s.tops[j]] if x[0] == 1 else []))

    def formed(s, listed, handed, ctr): return len(listed) == 48 and len(handed) == 13 and ctr.shape == (COLS, 3) and below(np.append(listed, handed), 1 << 176 - CUT[Q]) and below(ctr, SHIFTS)

    @step("ct", "cm", "hand", "more")
    def toss1(s, ct, cm, hand, more):
        s.need(form=all(s.formed(more[j][1], x[0], x[1][0]) for j, x in hand.items()))
        return Holder.toss1.__wrapped__(s, ct, cm, hand, more)

    @step("hand")
    def multiply(s, hand):
        if s.net.whole:
            return Holder.multiply.__wrapped__(s, hand)
        s.turn(5)
        s.need(K4=s.verify(0, hand, s.chi.dot(s.zsum - s.z) - s.g.dot(s.sum - s.ct + s.pad), "early test"))
        return True

    # the part of a session that reads digits
    @step("nonce")
    def greet(s, nonce):
        s.need(unmarked=not s.marks)
        own = s.fresh(64)
        s.S, s.sid = S, H("sid", own, nonce)
        return own

    @step("listed", "handed", "ctr")
    def take(s, listed, handed, ctr):
        s.need(form=s.formed(listed, handed, ctr))
        s.key, s.piece = s.keyed_on(1, Q, [("y", 0, listed), ("handed", 0, handed)], [ctr]), s.fresh()
        s.dg = H(s.sid, listed, handed, ctr, s.piece)
        return s.piece

    @step("rho", "u", "x")
    def test(s, rho, u, x):
        k, (wf, cw) = s.net.samples, weights(s.f, s.dg)
        d = obj(k.digits(1, 0))
        s.marked({1: x == flow(64, "tags", s.dg, (s.key.dot(cw.T) - np.outer(d, u)) % Q, (k.g.dot(s.key).dot(wf) - k.g.dot(d) * rho) % Q)})
        return True


def weights(f, dg):
    wf, cw = np.append(f.res(49, dg), obj([0] * 12)), f.res(122, dg, "columns").reshape(2, 61)
    cw[:, 49:51] = np.eye(2, dtype=int)
    return wf, cw


class Cheater(Honest):
    """It reads its own secret and tags, and no digit. plan is (low ends, high ends, column, threshold, side)."""
    plan = digits = None
    shift = 0

    def bare(s, w, use):
        """Samples with no noise but their cut."""
        part = s.lab(1, use), 0, len(w)
        full = (s.net.samples.dots([part], s.net.samples.s(1)[None])[0] + P * w) % Q2
        return dict(part=part, top=full >> CUT[Q], w=w, noise=centre(full >> CUT[Q], Q) - full)

    def edge(s, xs):
        """Samples, counters and tags with one tag at an edge. If no value serves, the cheater leaves the session."""
        (lo, hi, c, at, upper), k, parts = s.plan, s.net.samples, [x["part"] for x in xs]
        (top, w, noise), lo, hi = (np.concatenate([x[n] for x in xs]) for n in ("top", "w", "noise")), np.array(lo), np.array(hi)
        N = k.dots(parts, k.tags(1, 0))
        pos, x, turn = (N % P).astype(float) / P, noise.astype(float) / P, order(np.arange(SHIFTS)) * (STEP / P)
        cell = lambda p, d, y: np.floor(p + d * y)
        still = lambda p, a, b, y: (cell(p - 1e-9, a, y) == cell(p + 1e-9, b, y)) & (cell(p + 1e-9, a, y) == cell(p - 1e-9, b, y))
        some, moves = pos[:, None, :] + turn[:48, None], np.array([m for m in range(-14, 15) if abs(m) > 3])
        calm, mine = still(some, lo[:, None, None], hi[:, None, None], x), still(pos[c] + turn[:, None], lo[c], hi[c], x)
        for v in s.net.rng.permutation(len(w)):
            near_, y = [i for i in range(v // CHUNK * CHUNK, min(len(w), v // CHUNK * CHUNK + CHUNK)) if i != v], x[v] + moves[:, None] * (UNIT / P)
            p = pos[c, v] + turn
            hit = mine[:, near_].all(1) & (cell(p, at - 1, y) != cell(p, at, y)) & still(p, lo[c], at - 1, y) & still(p, at, hi[c], y)
            for m, t in np.argwhere(hit)[:2]:
                good = calm.copy()
                good[:, :, v] = still(some[:, :, v], lo[:, None], hi[:, None], y[m])
                good = np.stack([good[:, :, a:a + CHUNK].all(2) for a in range(0, len(w), CHUNK)], 1)
                good[c, v // CHUNK] = True
                if good.any(2).all():
                    ctr = good.argmax(2)
                    ctr[c, v // CHUNK], top[v], noise[v] = t, top[v] + int(moves[m]), noise[v] + int(moves[m]) * UNIT
                    side = obj(lo)
                    side[c] = int(hi[c] if upper else lo[c])
                    return top, ctr, (N + spread([ctr], [len(w)], Q) + side[:, None] * noise) // P % Q
        raise Refused("left")

    def commit(s, h, rows, covers, use):
        if not s.plan:
            return Holder.commit(s, h, rows, covers, use)
        w = np.concatenate([obj(covers), s.f.res(2, s.fresh()), s.vals[s.f.m:]])
        s.ys, x = s.bare(s.y % Q, "y"), s.bare(w, "handed")
        top, ctr, tags = s.edge([s.ys, x])
        s.ys["top"], s.held[h] = top[:48], (np.append(s.y % Q, w), tags)
        return top[48:], [ctr], None, None

    @step("got")
    def early(s, got):
        out = Holder.early.__wrapped__(s, got)
        if s.digits is not None:
            k, move, (w, m) = s.net.samples, s.g[5] * s.shift, s.held[0]
            x = (out[0][0] - move) % Q, out[0][1]
            x = *x, flow(64, "tags", s.dg, m.dot(s.cw.T) % Q, (k.g.dot(m).dot(s.wf1) + s.lam * s.wl.dot(k.share_tags(1, 0)) + k.g.dot(obj(s.digits)) * move) % Q)
            out[0] = *x, s.tag(1, 0, "early", s.dg, *x)
        return out


def session(net, shift=0, **lie):
    """Steps 0 to 6. It gives the reply of party 0 to the early test, None for silence, or the word start or upload if the session stops there, and the process of party 0."""
    net.disk.f.memo.clear()
    ps = [Honest(net, 0), Cheater(net, 1)]
    ps[1].corrupt = True
    ps[1].__dict__.update(lie, shift=shift << net.disk.f.t)
    each = lambda name, **m: (lambda got: None if any(x is None for x in got) else dict(enumerate(got)))([getattr(p, name)(**{k: v(p.i) if callable(v) else v for k, v in m.items()}) for p in ps])
    echo = lambda got: lambda h: {j: (m[0], m[1], m[2].get(h)) for j, m in got.items()}
    if not (x := each("start", S=S, task=TASK)) or not (up := each("upload", nonces=x)):
        return "upload" if x else "start", ps[0]
    x = each("toss1", ct=bump(5, shift)(up[0]["ct"] + up[1]["ct"]), cm={j: m["cm"] for j, m in up.items()}, hand=lambda h: {1 - h: up[1 - h]["hand"][h]}, more={j: m["more"] for j, m in up.items()})
    x = x and each("project", got=echo(x))
    x = x and each("toss2", z=x[0] + x[1])
    x = x and each("early", got=echo(x))
    return x and ps[0].multiply(hand={1: x[1][0]}), ps[0]


def part(net, plan):
    """The part that reads digits, on values of the cheater's choice."""
    h, j, nonce = Honest(net, 0), Cheater(net, 1), net.rng.bytes(64)
    own = h.greet(nonce=nonce)
    if own is None:
        return "start", h
    j.S, j.sid, j.plan, w = S, H("sid", own, nonce), plan, j.f.res(61, net.rng.bytes(16))
    try:
        top, ctr, tags = j.edge([j.bare(w[:48], "y"), j.bare(w[48:], "handed")])
    except Refused:
        return "upload", h
    dg = H(j.sid, top[:48], top[48:], ctr, h.take(listed=top[:48], handed=top[48:], ctr=ctr))
    (wf, cw), g = weights(j.f, dg), net.samples.g
    return h.test(rho=wf.dot(w) % Q, u=cw.dot(w) % Q, x=flow(64, "tags", dg, tags.dot(cw.T) % Q, g.dot(tags).dot(wf) % Q)), h


def world():
    net = Net(7)
    net.room, net.marks, net.whole = {}, [set(), set()], False
    net.disk = Disk(Form("late 256"), net, 2, 2)
    net.samples = Quick(net.disk)
    return net


def search(job):
    """It reads replies and silence alone. It gives the ranges of these columns, the sessions, the restores, and whether party 0 has refused a start."""
    halve, columns_, restore = job
    NET.rng, lo, hi, runs, back = np.random.default_rng([halve, columns_[0]]), [-1024] * COLS, [1023] * COLS, 0, 0
    for c in columns_:
        while lo[c] < hi[c]:
            at = (lo[c] + hi[c] + 1) // 2 if halve else hi[c]
            plan = lo, hi, c, at, halve
            out, runs = (session(NET, plan=plan) if halve else part(NET, plan))[0], runs + 1
            if out == "upload":
                continue
            if out == "start":
                return lo, hi, runs, back, True
            lo[c], hi[c] = (at, hi[c]) if bool(out) == halve else (lo[c], at - 1)
            if not out and restore:
                NET.marks[0].clear()
                back += 1
    return lo, hi, runs, back, False


def long_shift(digits):
    """Whether the product share of party 0 leaves on a phase that is longer than 2^100."""
    NET.marks[0].clear()
    NET.whole = True
    out, p = session(NET, 1 << 60, digits=digits)
    NET.whole, f = False, p.f
    phase = cen(p.sum - f.ring.back(f.ring.add(f.ring.mul(p.a, f.ring.to(f.cut(NET.disk.sk))[:, None]), 2), Q).reshape(-1), Q)
    return isinstance(out, np.ndarray) and max(abs(phase)) > 2**100


if __name__ == "__main__":
    NET, ok = world(), []

    def check(good, text):
        ok.append(bool(good))
        print("ok  " if good else "FAIL", text, flush=True)
    true = list(NET.samples.digits(1, 0))
    check(NET.samples.agrees() and session(NET)[0] is True, "the fast products equal those of the shared model, and an honest session passes")
    with get_context("fork").Pool(4) as workers:
        for halve, text in ((True, "by halving, on whole sessions"), (False, "by single steps, on the part that reads digits")):
            got = workers.map(search, [(halve, [c], True) for c in range(COLS)], 1)
            read = [x[0][c] if x[0][c] == x[1][c] else None for c, x in enumerate(got)]
            count = (lambda d: (11 - bin(d + 1024).count("1"), 11)) if halve else (lambda d: (d > -1024, min(1024 - d, 2047)))
            (back, runs), due, mean = (sum(x[i] for x in got) for i in (3, 2)), np.sum([count(d) for d in true], 0), COLS * np.mean([count(d) for d in range(-1024, 1024)], 0)
            check(read == true and back == due[0] and 0 <= runs - due[1] < 5, "%s: %d restores in %d sessions read all 20 digits, where these digits ask for %d in %d, and the mean is %.0f in %.0f" % (text, back, runs, *due, *mean))
            found = read if halve else found
    for halve in (True, False):
        lo, hi, runs, _, why = search((halve, list(range(COLS)), False))
        bits = sum(11 - np.log2(b - a + 1) for a, b in zip(lo, hi))
        check(why and NET.refused[-1][2] == "unmarked" and bits <= 11, "control, marks that last, %s: session %d is refused at the mark, after %.0f of 220 bits" % ("halving" if halve else "single steps", runs, bits))
        NET.marks[0].clear()
    check(long_shift(found) and not NET.marks[0], "with the digits a false claim passes, and the product share leaves on a long shift")
    check(not long_shift([found[0] + 1] + found[1:]) and NET.marks[0] == {1}, "control, one wrong digit: refused at %s, with a mark" % NET.refused[-1][2])
    print("all checks pass" if all(ok) else "FAILED")
    sys.exit(0 if all(ok) else 1)
