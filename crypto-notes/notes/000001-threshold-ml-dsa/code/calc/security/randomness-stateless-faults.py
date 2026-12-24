"""Faults at the last openings of the stateless signer on the Gyre circuit (security/randomness-stateless.md, the row MPC of the table of faults; proofs/stateless.md, section 7).

Run:  python3 randomness-stateless-faults.py   (about three minutes)

Four parties sign at ML-DSA-65's sizes, with checks in a field of degree 16. All rules of proofs/stateless.md hold unless a line drops one. The coordinator records true attempts. Then one honest party loses
its memory, gets the true transcript with its cookie, and is asked again while a fault strikes one computation. The adversary knows the kind of the fault and not the bit that it flips, which it finds by a search.
For a label it searches among attempts that it has opened, so only the ten low bits of the number of the attempt serve this move.
Guards: a pad on the points of the response, from a sharing of zero of degree 2f whose label holds the view and the party's own challenge, and computing each answer twice.
The pad raises the degree of the response, which then opens on the points of all four parties. With no fault both computations agree, so this guard is on only for the request that a fault hits.
"The key" means that the s1 of the play equals the true one and signs a message that nobody approved for a stock verifier. _stateless_full.py says what is ideal.
"""
from _stateless_full import *


def true_point(r, j):
    """The point of j on the polynomial of psi and psi', without a pad. Under a pad it follows from the opened value and the points of the cheater."""
    if not r.n.pad:
        return r.vecs[14][j]["vec"]
    st, mine = r.state(), {c: response(r.n.p, r.fork(13).state(c)) for c in r.n.C}
    return at({0: np.append(st["psi"], st["psi2"])} | mine, j)


def by_challenge(r, j, sent, candidates):
    """The share of j from its answers under c and under another challenge. The second part of the answer tells which candidate is right."""
    p, c, pub = r.n.p, r.state()["c"], r.n.pub
    gap = (sent - r.vecs[14][j]["vec"]) % Q
    for d in candidates:
        s = (d != c).any() and eighth(r.n, d - c, gap)
        if s is not False and s is not None and np.array_equal(gap[p.nl:], -16 * p.turn(d - c, pub["t"] - p.A(pub["rho"], s)) % Q):
            return s


def hit(r, j, kind, detail, twice=False, lasting=False, k=13, do=("open",)):
    """One request that is asked again, with a fault. Gives the answer, or None for a refusal."""
    x, n = r.n.P[j], getattr(r.n, "n", r.n)
    x.arm(kind, detail, lasting)
    n.twice = twice
    o = r.again(j, k, *do)
    x.fault, n.twice = None, False
    x.restart()
    return o


def wrong_challenge(r, j, bit, **guard):
    o, st = hit(r, j, "challenge", bit, **guard), r.state()
    ct = challenge(r.ctx_()["mu"], st["w1"])
    return o and by_challenge(r, j, o["vec"], (r.n.p.ball(flipped(ct, b)) for b in range(384)))


def shared_fault(r, bits):
    """Under the pad, f + 1 honest points on one wrong challenge and those of the cheaters open a second response."""
    n, got = r.n, {j: hit(r, j, "challenge", b)["vec"] for j, b in bits.items()}
    st, C, x = r.fork(13).state(), r.ctx_(), r.n.P[r.c]
    for b in range(384):
        d = n.p.ball(flipped(challenge(C["mu"], st["w1"]), b))
        s = eighth(n, d - st["c"], at(got | {r.c: x.vector(C, dict(st, c=d))}, 0)[:n.p.nl] - r.state()["psi"])
        if s is not None and np.abs(centre(s)).max() <= 4:
            return s


def skipped(r, j, groups, **guard):
    """One fault for each group of polynomials. Gives the share, with zeros where no fault struck."""
    gap = zeros(r.n.p.nl)
    for g in groups:
        if not (o := hit(r, j, "skip", g, **guard)):
            return None
        gap += (r.vecs[14][j]["vec"] - o["vec"])[:r.n.p.nl]
    return eighth(r.n, r.state()["c"], gap % Q)


def wrong_label(r, j, bit, **guard):
    """One bit of the number of the attempt flips in the label of the inputs. The adversary opens the attempts at the bits 10, 1 and 0, and tries each."""
    o = hit(r, j, "label", bit, **guard)
    near = [u for b in (10, 1, 0) for u in [Path_(r.n, r.a ^ 1 << b)] if u.to(14)]
    return o and next((s for u in near for s in [from_label(r, u, j, o)] if s is not None), None)


def from_label(r, u, j, o):
    """If the label named attempt u, the answer puts the challenge of r on the inputs of u, under the roots of r.
    For each coefficient, a guess of c s1 in u gives the bits of xi in u, so the points of j on the inputs, so c s1 in r, which must be small too."""
    n, c0 = r.n, r.n.C[0]
    sent = (o["vec"] - r.vecs[14][j]["vec"] + true_point(r, j))[:n.p.nl] % Q      # with the pad taken off
    st, su, (w0, wc) = r.state(), u.state(), lag((0, c0), j)
    root = lambda x: roots()[x.o(1)[n.p.trits:][:23 * n.p.sy]].astype(np.int64).reshape(-1, 23)
    if not (root(r).all() and root(u).all()):
        return None
    over_r, mine = inv(root(r)), su["a"][:23 * n.p.sy].reshape(-1, 23)
    known = (sent - wc * 8 * n.p.turn(st["c"], n.record(c0)["s1"])) % Q
    guess, place, rows = np.arange(-BETA, BETA + 1), {s: k for k, s in enumerate(su["ky"])}, {i: [] for i in range(5)}
    turn = lambda c, k: np.where(np.arange(256) <= k, 1, -1) * c[(k - np.arange(256)) % 256]
    for k, s in enumerate(st["ky"]):
        if s in place:
            bits = (su["psi"][place[s]] - 8 * guess)[:, None] % Q >> np.arange(23) & 1
            a = (w0 * ((2 * bits - 1) * root(u)[s] % Q) + wc * mine[s]) % Q
            small_ = centre((known[k] - number((1 + a * over_r[s]) % Q * HALF % Q)) * pow(8 * w0, -1, Q) % Q)
            fit = np.flatnonzero(np.abs(small_) <= BETA)
            if len(fit) == 1:
                rows[k // 256].append((turn(st["c"], k % 256), small_[fit[0]]))
                rows[place[s] // 256].append((turn(su["c"], place[s] % 256), guess[fit[0]]))
    parts = [ml.solve(np.array([x for x, _ in rows[i]]), np.array([y for _, y in rows[i]]))[0] if len(rows[i]) >= 256 else None for i in range(5)]
    return np.concatenate(parts) if all(x is not None for x in parts) else None


def flipped_seed(r, j, B, bit, where, **guard):
    """One bit of a seed that the cheater holds too. The points of step 1 then move by 2 d a + d^2 and a known amount, for a known d."""
    n, c0 = r.n, r.n.C[0]
    x, count = n.P[j], len(r.o(1))
    if where == "store":
        rec = x.disk[n.key["kd"]][0]
        old, rec["seeds"] = rec["seeds"], rec["seeds"] | {B: flipped(rec["seeds"][B], bit)}
    o = hit(r, j, "held seed" if where == "memory" else None, (B, bit), k=0, do=("points", np.arange(count)), **guard)
    if where == "store":
        rec["seeds"] = old
    if not o:
        return None
    C, me, gap = r.ctx_(), n.P[c0], (o["points"] - r.pts[1][j]) % Q
    label, V, mine = me.names(C, "label", r.a), r.fork(0).state()["V"], r.fork(0).state()["a"][:count]
    for B2, k in C["seeds"].items():
        for b in range(256 * (j not in B2)):
            moved = lambda m, *l: (vals(flipped(k, b), m, l) - vals(k, m, l))[:count] * lag((0,) + B2, j)[0] % Q
            d, z = moved(n.p.inputs, "input", label), moved(count, "zero", V, 1) * j % Q
            a = at({j: (gap[:9] - z[:9] - d[:9] ** 2) % Q * inv(2 * d[:9]) % Q, c0: mine[:9]}, 0)
            if np.array_equal(a * a % Q, r.o(1)[:9]):
                return key_by_nonce(r, slot_bits(r, at({j: (gap - z - d * d) % Q * inv(2 * d) % Q, c0: mine}, 0)))


def ends_without(n, a):
    """Whether the honest parties 1 and 2 take psi and give a verdict or their points of the mask."""
    u = Path_(n, a, S=(1, 2, 4))
    u.rej = {j: {b: x.last[j]["rejected"] for b in range(a) for x in [Path_(n, b)] if x.end() == "rejected"} for j in (1, 2)}
    [x.restart() for x in n.P.values()]
    u.end()
    return all(u.last.get(j) for j in (1, 2))


def beside(r, share): return key_by_shares({1: share} | {c: r.n.record(c)["s1"] for c in r.n.C})
def is_share(n, j, s, cut=slice(None)): return s is not None and np.array_equal(s[cut] % Q, n.record(j)["s1"][cut])      # the judge


WHOLE, SHARE, ENDS = [range(5)], ("its share", "not its share"), ("the attempt ends", "psi does not open")
print("Beside one corrupt party, with no pad")
n = Full(1).born()
r = run(n)
report("control", "the request again, with no fault", n, n.wins(beside(r, by_challenge(r, 1, r.again(1, 13, "open")["vec"], (n.p.ball(flipped(challenge(r.ctx_()["mu"], r.state()["w1"]), b)) for b in range(384))))))
report("event", "one flipped bit in the hash that gives c", n, n.wins(beside(r, wrong_challenge(r, 1, 201))))
report("mend", "the same, computed twice", n, n.wins(beside(r, wrong_challenge(r, 1, 201, twice=True))))
report("event", "the same fault in both computations", n, n.wins(beside(r, wrong_challenge(r, 1, 201, twice=True, lasting=True))))
n.P[1].arm("program", None, True)
u = next(x for a in range(r.a + 1, 60) for x in [Path_(n, a)] if x.to(13) and (other_ball(challenge(x.ctx_()["mu"], x.state()["w1"])) != x.state()["c"]).any())
got = {j: u.ask(j, "open")["vec"] for j in n.all}
n.P[1].fault, u.vecs[14] = None, {1: dict(vec=at({j: got[j] for j in (2, 3)}, 1))}
report("event", "another program for SampleInBall at one party, on attempt %d, with no replay" % u.a, n, n.wins(beside(u, by_challenge(u, 1, got[1], [other_ball(challenge(u.ctx_()["mu"], u.state()["w1"]))]))))
report("mend", "one flipped bit in a stored seed that the cheater holds, with the digest", n, n.wins(flipped_seed(r, 1, (2,), 77, "store")))
report("event", "the same flip in the seed as it is held after the test of the digest", n, n.wins(flipped_seed(r, 1, (2,), 77, "memory")))
report("mend", "the same, loaded and computed twice", n, n.wins(flipped_seed(r, 1, (2,), 77, "memory", twice=True)))
report("event", "the same flip in both computations", n, n.wins(flipped_seed(r, 1, (2,), 77, "memory", twice=True, lasting=True)))
report("control", "the flip in memory, in the seed that the cheater lacks", n, n.wins(flipped_seed(r, 1, (4,), 77, "memory")))
report("event", "party 3 is silent", n, ends_without(n, r.a), ENDS)
n = Full(1, drop=["digest"]).born()
report("event", "the flip in the store, with the digest dropped", n, n.wins(flipped_seed(run(n), 1, (2,), 77, "store")))

print("Beside one corrupt party, with the pad")
n = Full(2, pad=True).born()
rej = {j: {} for j in n.all}
for a in range(60):
    u = Path_(n, a)
    u.rej = rej
    if (sig := u.end()) != "rejected":
        break
    [rej[j].update({a: u.last[j]["rejected"]}) for j in n.all]
report("event", "an honest run, attempt %d" % a, n, n.signed(M, sig), ("the stock verifier accepts", "refused"))
r = run(n)
report("control", "party 3 is silent", n, ends_without(n, r.a), ENDS)
report("mend", "one flipped bit in the hash that gives c", n, n.wins(beside(r, wrong_challenge(r, 1, 201))))
report("event", "the same flipped bit at two honest parties in turn", n, n.wins(shared_fault(r, {1: 201, 2: 201})))
report("control", "two different bits at these parties", n, n.wins(shared_fault(r, {1: 201, 2: 9})))
report("event", "the step that adds c s1 is skipped, one replay", n, n.wins(beside(r, skipped(r, 1, WHOLE))))
one_ = skipped(r, 1, [[2]])
report("event", "one of its five products is skipped, one replay", n, is_share(n, 1, one_, slice(512, 768)), ("that polynomial of its share", "nothing"))
report("control", "the same", n, n.wins(beside(r, one_)))
report("event", "each of the five in turn, five replays", n, n.wins(beside(r, skipped(r, 1, [[i] for i in range(5)]))))
report("mend", "the skipped step, computed twice", n, n.wins(beside(r, skipped(r, 1, WHOLE, twice=True))))
report("event", "the skipped step in both computations", n, n.wins(beside(r, skipped(r, 1, WHOLE, twice=True, lasting=True))))
report("event", "bit 0 of the number of the attempt flips in the label of the inputs", n, n.wins(wrong_label(r, 1, 0)))
report("control", "bit 10 flips, which names an attempt above the cap", n, n.wins(wrong_label(r, 1, 10)))
report("mend", "bit 0, computed twice", n, n.wins(wrong_label(r, 1, 0, twice=True)))
n = Full(2, drop=["pad reads c"], pad=True).born()
r = run(n)
report("event", "the flipped bit for c, under a pad that reads the view alone", n, n.wins(beside(r, wrong_challenge(r, 1, 201))))

print("With no corrupt party, and no pad")
n = Full(3).born(C=())
r = run(n)
got = {j: wrong_challenge(r, j, 17 * j) for j in (1, 2)}
report("event", "a fault for c at one party", n, is_share(n, 1, got[1]), SHARE)
report("control", "the same, with this share taken for the key", n, n.wins(got[1]))
report("event", "faults for c at two parties in turn", n, n.wins(key_by_shares(got)))
report("event", "the skipped step at two parties in turn", n, n.wins(key_by_shares({j: skipped(r, j, WHOLE) for j in (1, 3)})))
