"""Limits 6 and 7 of Yedoma on slots (proofs/exact-on-slots.md, section 7), played at full size on the toy of exact_slots_toy.py.

Run: python3 exact_slots_limits.py        (two to four minutes)
Runs are on real seeds, points, covers, pads and Verdict. Key generation, batches and the keys for covers are dealt, and the test of row A1 on the number of slots is made as a run starts.
A holder looks up the approval of its caller at the request, as in Table C of proofs/yedoma.md.
The moves read only the memory of the cheaters, messages and replies. The judges read the true key and ask OpenSSL's verifier.
"""
import sys

from _exact_slots_group import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
zeros = lambda told, log: told.update({k: 0 * e for k, e in told.items() if k[0] == "mark"})


class Holder(Runner):
    def go(s, prog):
        k = s.keys
        if k.kappa > min(k.N - 2 * k.f, k.f + 1) and "slots" not in s.drop: raise Stop("profile")
        run, reply = super().go(prog), None
        try:
            while True:
                msg = run.send(reply)
                if s.mem.get("once") and any(t.name[0] == "z" for t in getattr(msg, "places", ())): s.mem["approved"].discard(s.req["M"])      # its caller withdraws as it sends Release
                reply = yield msg
        except StopIteration as end: return end.value
        finally: run.close()


def start(g, req, who, mem, drop=()):
    out = {}
    for j in who: x = Holder(g.keys, j, req, drop); x.mem = mem[j]; out[j] = Process(x, x.go(signer(g.pub)))
    return out


def reduce(M, m):
    """Gauss and Jordan modulo a prime. Gives the matrix and its pivot columns."""
    M, at = M % m, []
    for i in range(M.shape[1]):
        r = len(at) + np.nonzero(M[len(at):, i])[0]
        if not len(r): continue
        k = len(at); M[[k, r[0]]] = M[[r[0], k]]; M[k] = M[k] * pow(int(M[k, i]), -1, m) % m
        x = M[:, i].copy(); x[k] = 0; M = (M - x[:, None] * M[k]) % m; at.append(i)
    return M, at
def solve(M, m):
    """The last column is the right side. None if there is no single solution."""
    n = M.shape[1] - 1; M, at = reduce(M, m)
    return M[:n, n] if at == list(range(n)) else None


# ---- limit 6: more than f + 1 slots
def word_at(g, b, j): return int(np.prod([j - t for t in g.keys.slots(3) + tuple(l for l in g.all if l not in b)], dtype=object)) % p      # the factor of the cover of set b at holder j
def split(g, a, gate, msg, drop):
    """The f cheaters and one honest holder approve. Two halves of the honest holders get two replies to Top, and made-up replies to Shift and Mark. Each cheater runs a copy on each view.
    Gives c - c' and the difference of what the two bundles of Fetch show at test slot 25, read without the covers that cheaters hold and with zeros in the slots of fill."""
    bad, good, k = g.all[:g.f], g.all[g.f:], g.keys; req = g.request([a], [gate], msg, S=bad + good[:1]); live = (25 % g.kappa if g.prof.spread else g.true[a].sb)
    honest = start(g, req, good, k.mem, drop); copies = [start(g, req, bad, {j: g.snapshot(j) for j in bad}, ("slots",)) for _ in (0, 1)]
    views = [copies[0] | {j: honest[j] for j in good[:len(good) // 2]}, copies[1] | {j: honest[j] for j in good[len(good) // 2:]}]
    try:
        if any(x.msg is None for x in honest.values()): return None
        to = answer(k, {j: x.msg for j, x in (copies[0] | honest).items()})[1]
        for v in views: [x.give(to[j]) for j, x in v.items()]
        top = answer(k, {j: x.msg for j, x in (copies[0] | honest).items()})[0]; other = {n: e.copy() for n, e in top.items()}; other["top", 0][0] ^= 1; shown = []
        for v, told in zip(views, (top, other)):
            [x.give(told) for x in v.values()]; step(k, v, {}); step(k, v, {}, zeros)
            one, m = v[1].party, {j: x.msg.bundles[N_] for j, x in v.items()}
            for b, key in k.covers.items():
                if min(b) > g.f: continue
                w = values(N_, len(m[1]), None, key, b, "cover", one.r, one.log["g", one.r]); m = {j: (x - word_at(g, b, j) * w) % p for j, x in m.items()}
            shown.append(decode(k, N_, m, [t for t in range(g.kappa) if t != live])[live][-24:])
        c = [v[1].party.mem[a].c for v in copies]
        return c[0] - c[1], (shown[0] - shown[1]) % p
    finally:
        for x in [*honest.values(), *copies[0].values(), *copies[1].values()]: x.close()
def moves(g, n, drop):
    atts, gates = g.batch(n, 1, slot=(0, 0))
    return [split(g, a, gates[0], b"message %d" % i, drop) for i, a in enumerate(atts)]
true = lambda g, got: sum(x is not None and bool((x[1] == times(x[0], g.s2, p).reshape(24, 64)[:, 0]).all()) for x in got)
def hidden(g):
    """The rank of the covers that no cheater holds, at the points of each half of the honest holders."""
    good = g.all[g.f:]
    return [(len(reduce(np.array([[word_at(g, b, j) for j in half] for b in g.keys.covers if min(b) > g.f]), p)[1]), len(half)) for half in (good[:len(good) // 2], good[len(good) // 2:])]
def forge(g, s2, msg):
    """s1 from t - s2, and then the loop of FIPS 204."""
    rhs = ntt(((g.t1 << 13) + g.pub.t0 - s2) % Q); s1 = [solve(np.concatenate([g.pub.A[:, :, i], rhs[:, i:i + 1]], 1), Q) for i in range(256)]
    if any(x is None for x in s1): return None
    s1, rng = centre(intt(np.array(s1).T)), np.random.default_rng(0)
    while True:
        y = rng.integers(-G1 + 1, G1 + 1, (5, 256)); w = g.mv(y); ct = challenge(message_rep(g.pub.pk, msg), high_bits(w)); c = sample_in_ball(ct)
        z, r = y + centre(times(c, s1, Q)), (w - times(c, s2, Q)) % Q; h = high_bits(r + times(c, g.pub.t0, Q)) != high_bits(r)
        if abs(centre(r - G * high_bits(r))).max() < G2 - BETA and abs(z).max() < G1 - BETA and h.sum() <= 55: return sig_encode(ct, z, h)

g = Slots(11, 3, 5, 1); got = moves(g, 70, ("slots",)); rows = [[] for _ in range(6)]
for c, d in got:
    M = times(c, np.eye(256, dtype=np.int64), p).T
    for h in range(24): rows[h // 4].append(np.r_[M[h % 4 * 64], d[h]])
s2 = [solve(np.array(r), p) for r in rows]; s2 = None if any(x is None for x in s2) else centre(np.array(s2), p)
say("five slots among 11, three corrupt", s2 is not None and (s2 == g.s2).all(), f"on two replies to Top one bundle of Fetch opens twice under one mask; {true(g, got)} of 70 attempts show 24 coefficients of (c - c')s2 each, which give all of s2")
say("  and with t the key", s2 is not None and g.verify(forge(g, s2, b"never approved"), b"never approved"), "OpenSSL accepts a signature on a message that no holder has approved")
got = moves(g, 2, ())
say("  control", got == [None] * 2, "under the bound on slots each honest holder refuses the profile and sends nothing")
for N, f, kappa, n, prof in ((11, 3, 4, 8, dict(spread=False)), (13, 4, 5, 2, {})):
    h = Slots(N, f, kappa, 2, **prof); got = moves(h, n, ())
    say("  control", None not in got and true(h, got) == 0 and any(r == n for r, n in hidden(h)), f"at the bound, on {kappa} slots among {N} with {f} corrupt and one live slot, the same move runs up to Fetch and {true(h, got)} of {n} attempts show these coefficients; rank of the hidden covers on the two halves, and their sizes: {hidden(h)}")
h = Slots(11, 3, 4, 2, spread=False)
for b in [b for b in h.keys.covers if min(b) > 3]: del h.keys.covers[b]
got = moves(h, 4, ())
say("  control", true(h, got) == 4, f"on four slots among 11 the move works once the hidden covers are gone: {true(h, got)} of 4 attempts")
say("  the reason", all(r < n for r, n in hidden(g)), f"on five slots among 11 the hidden covers have too small a rank on both halves: {hidden(g)}")


# ---- limit 7: one approval
g, msg = Slots(4, 1, 2, 3), b"one message"; atts, gates = g.batch(30, 30); ref = [g.stock(a, msg).sig for a in atts]
def world(once):
    """Holder 2 approves once, beside the cheater 1. Holders 3 and 4 help."""
    mem = {j: g.snapshot(j) for j in g.all}; mem[2]["once"] = once
    for j in (1, 2): mem[j]["approved"].add(msg)
    return mem
def begin(mem, i):
    kept = mem[1].get("kept")
    return start(g, g.request([atts[i]], [gates[i]], msg, S=(1, 2), approve=False, **(dict(kept=kept[0]) if kept else {})), g.all, mem)
def signed(runs): return [x for x in (g.signature(r[3].out) for r in runs if not isinstance(r[3].out, str)) if g.verify(x, msg)]
def finish(runs):
    while any([step(g.keys, r, {}) for r in runs]): pass
    return runs
mem = world(True); first = begin(mem, 0); step(g.keys, first, {}); sigs = signed(finish([first] + [begin(mem, i) for i in range(1, 30)]))
say("one approval, 30 runs side by side", 1 < len(set(sigs)) == len(sigs) and sigs == [x for x in ref if x] and msg not in mem[2]["approved"], f"on one round of approval OpenSSL accepts {len(sigs)} different signatures, those of the standard's passes, and the caller's withdrawal at the first Release comes too late")
mem = world(True); runs = [finish([begin(mem, i)])[0] for i in range(30)]; n = 1 + next(i for i, x in enumerate(ref) if x)
say("  control", len(signed(runs)) == 1 and all((r[2].out, r[3].out, r[4].out) == ("request", "approval", "approval") for r in runs[n:]), f"in turn, with the same withdrawal, run {n} gives one signature, and the approver refuses the other {30 - n} requests")
mem = world(False); sigs = signed([finish([begin(mem, i)])[0] for i in range(30)])
say("  with no withdrawal", sigs == [x for x in ref if x], f"runs in turn give the same {len(sigs)} signatures, with a new round of approval after each release")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
