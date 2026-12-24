"""Helped Moulin on outside helpers: the count of bytes, and plays on a toy of cross keys,
commit point, loading, tag test, hand-off and four rounds. The head of _majority_outside.py says what the toy keeps and what is ideal.

A play is a move of a lying coordinator beside two of three signers and one of three helpers, unless its line says otherwise.
It reads messages and the state of corrupt parties, and a judge compares its result with the true values. Each move runs
with the named rules dropped, where it must work, under all rules, where it must fail, and where a line joins rules also
with each of them alone. The last lines are limits and faults, which work under all rules, each beside a case that lacks its premise.

The chance p counts a void attempt (0.4% of all) as a loss, although no later step runs on one. So the counts that
take 1/p attempts after the batch are 0.4% high, as in majority-costs.py. They take a batch as ready, with no wait for the next.
The stored share counts only its values.

Run: python3 majority-outside.py   (a few minutes)
"""
import copy

import numpy as np

import _majority_model as m
from _majority_outside import *
from _majority_shamir import Report, inv

# ---------- bytes ----------
HELD = 2 * 2944 + 3 * m.E  # key, autocorrelation, random block, MAC key and tags, modulo P


def hand_off(attempts, signers, f, spread):
    """Products come from all 2f + 1 senders. Linear values do too, or from f + 1 of them in turn."""
    part = (f + 1) / (2 * f + 1) if spread else 1
    lin_p, lin_q = 4 + 128 + 1541 * attempts, 1536 + (2816 + 8 + 8 * signers) * attempts
    return m.deposit(attempts, signers) + part * (m.vp(lin_p) + m.vq(lin_q))


def helper(f, n, signers, attempts, spread=False, packing=None):
    holders = 2 * f + 1
    kappa, size = packing or m.packing(f, n, holders)
    mac = m.mac_values(attempts, signers)
    more = (mac[0] + HELD - 2816 + 7 * m.E, mac[1])
    rounds = m.packed_batch(f, kappa, size, holders, attempts, "rounder", more) if kappa > 1 else m.plain_batch(f, size, attempts, True, more)
    tags = m.TAG * (holders - 1)
    entry = sum(m.key_entry(f, holders)) + m.seal(holders, 2)
    after = m.vp(HELD + 2 * m.E) + 4 * tags + m.vp(5 * m.E) + m.seal(holders, 5) + m.seal(holders, 1, True)
    return m.total(rounds) - entry + after + m.TAG * signers + hand_off(attempts, signers, f, spread), kappa


def signer(f):
    """A nonce, the names of 2f + 1 cross keys, and the load."""
    return m.NONCE + 64 * (2 * f + 1) + m.vp(HELD)


print("1. kB sent for a later signature (batches of 32, p = 0.58)")
for t, n, f, helpers in ((3, 5, 1, 3), (3, 5, 2, 5), (17, 25, 3, 10), (17, 25, 8, 25), (17, 25, 12, 25), (67, 100, 8, 25), (67, 100, 33, 100)):
    per = 32 * m.STANDARD
    online = m.four_rounds(t, 1) / m.STANDARD
    (plain, kappa), (spread, _) = helper(f, helpers, t, 32), helper(f, helpers, t, 32, True)
    print(f"  {t} of {n}, {t - 1} corrupt; {helpers} helpers, {f} corrupt, packing {kappa}: signer {(signer(f) / per + online) / 1e3:.1f}"
          f" ({online / 1e3:.1f} after the message), helper {plain / per / 1e3:.0f} ({spread / per / 1e3:.0f} with linear values in turn)")
print(f"  loading {signer(1) / 1e3:.1f} kB a batch at h = 1 and {signer(8) / 1e3:.1f} kB at h = 8; stored share {(m.vp(HELD) + m.vq(2 * 1280 + 6 * m.E)) / 1e3:.1f} kB beside descriptions, keys and a ready batch")
print(f"  bytes at T = 3, h = 1, 4 attempts: signer {signer(1)} and {m.four_rounds(3, 1)} a phase, helper {helper(1, 3, 3, 4)[0]},"
      f" or {helper(1, 5, 3, 4, packing=(2, 5))[0]} with 5 helpers at packing 2")
for f in (8, 12, 33):
    streams = (2 * f + 1) * (6 * (1541 + 2788) + 3 * (2816 + 16 + 16 * 17))
    print(f"  a signer expands {streams / 1e6:.1f} MB of streams an attempt at T = 17 with {2 * f + 1} senders")
more = m.vp(5 * 2816) / m.STANDARD
print(f"  handing over the nonce with its MAC as well would add {more / 1e3:.0f} kB a signature at each sender")

# ---------- what the adversary computes ----------
SHIFT = WINDOW[0] + CELL  # a move of v that lifts a small noise into the window
TWIST = np.exp(1j * np.pi * np.arange(N) / N)


def fit(pairs):
    """The short vector s that best meets c s = r over all pairs (c, r)."""
    f = [[np.fft.fft(np.array(v, float) * TWIST) for v in pair] for pair in pairs]
    low = sum(abs(c)**2 for c, _ in f)
    return [int(x) for x in np.rint((np.fft.ifft(sum(c.conj() * r for c, r in f) / low) / TWIST).real)] if low.min() > 1e-9 else None


def rows(a, mod):
    """The matrix of the product with a."""
    return np.array([[a[(k - j) % N] * (1 if k >= j else -1) % mod for j in range(N)] for k in range(N)], np.int64)


def solve(a, b, mod):
    """Solves a square system modulo a prime or a power of 3."""
    a = np.column_stack([a, b]) % mod
    for c in range(len(a)):
        unit = [r for r in range(c, len(a)) if np.gcd(a[r, c], mod) == 1]
        if not unit:
            return None
        a[[c, unit[0]]] = a[[unit[0], c]]
        a[c] = a[c] * inv(int(a[c, c]), mod) % mod
        keep = a[c].copy()
        a = (a - np.outer(a[:, c], keep)) % mod
        a[c] = keep
    return centre([int(x) for x in a[:, -1]], mod)


def unmasked(w, order, load, keys):
    """The stored vector, from the load of holder 1 less the streams of these keys, and the shares of holders 2 and 3."""
    ends = [(key, w.context(order, load["nonce"]), a, 1) for a, key in keys.items()]
    return total([load["load"], w.sigma(ends, "load", w.size, P)] + [scale(weight([1, 2, 3], j, 0, P), w.holders[j - 1].share, P) for j in (2, 3)], P)


def point(w, order, nonces, message, keys):
    """The point of M at helper 1, from its message of step 2 and its cross keys."""
    ends = [(key, w.context(order, n), 1, j) for (j, key), n in zip(keys.items(), nonces)]
    return scale(inv(weight([1, 2, 3], 1, 0, P), P), sub(w.sigma(ends, "load", w.size, P), message["load"], P), P)


def with_own(w, run, points):
    """D plus the mask through these points and the point of helper 3."""
    return add(run["D"], at_vec(points | {3: w.machines[w.H][2].batches[run["b"]["th0"]]["M"]}, 0, P), P)


def from_dealers(w, run, keys):
    """s1 from D on a batch of five dealers, with the run keys of dealers 3 to 5. What dealers 1 and 2 add to four values
    of M in a row is d1 + 2^k d2, which two sums remove. The public key gives the other equations."""
    known = {i: at_vec(dealt(i, run["b"]["S"], 1, x, -(-w.size // 4)), 0, P) for i, x in keys.items()}
    r = [(run["D"][k] + sum(i**(k % 4) * known[i][k // 4] for i in known)) % P for k in range(w.at, w.at + 2 * N)]
    sums = np.zeros((N, 2 * N), np.int64)
    for k in range(N):
        sums[k, 4 * (k // 2) + k % 2:][:3] = 2, -3, 1
    seen = np.array(centre([int(sum(c * r[j] for j, c in enumerate(row) if c)) % P for row in sums.tolist()], P)) % q
    return solve(sums[:, :N] - sums[:, N:] @ rows(w.matrix(w.on[2]), q), seen - sums[:, N:] @ np.array(w.on[3]), q)


short = lambda z: max(abs(x) for x in centre(z, q)) < 2**19


def from_two(phases):
    """s1 from two responses on one attempt."""
    for a, b in phases:
        if a and b and short(a["z"]) and short(b["z"]):
            return fit([([x - y for x, y in zip(a["c"], b["c"])], centre(sub(a["z"], b["z"], q), q))])


# ---------- judges ----------
whole = lambda w, K: K == w.truth[w.on[1]]["K"]
first_part = lambda w, s: s == w.truth[w.on[1]]["s"][:N]


def accepts(w, f):
    """The accept bit that the true values give on the challenge of this phase."""
    x, key = w.truth[f["th0"]][f["i"]], w.truth[w.on[1]]
    on_u, on_gamma = factors(f["c"])
    return x["cell"] in admitted((dot(on_u, weighted(x["x"], key["s"])) + dot(on_gamma, key["gamma"]) + x["er"]) % P)


def opens(w, f):
    return bool(f) and f["z"] == add(w.truth[f["th0"]][f["i"]]["y"][:N], mul(f["c"], w.truth[w.on[1]]["s"][:N], q), q)


# ---------- plays ----------
def phases(w, batches=3, loading={}, **lies):
    """Phases on all attempts of batches of four, as far as the batches load."""
    for _ in range(batches):
        run = w.loaded(w.batch(4), **loading)
        yield from (w.sign(run, i, "m", **lies) for i in range(4 * bool(run)))


def honest(make):
    w = make()
    out = [(opens(w, f), accepts(w, f)) for f in phases(w, 2)]
    opened.extend(a for a, _ in out)
    return len(out) == 8 and all(a == b for a, b in out)


def early(make):
    """Loading on a batch that has not committed, then End. If the helpers wait, End comes after the commit point."""
    w = make()
    b = w.batch(1, commit=False)
    order = w.order(b)
    loads = w.loads(order)
    run = w.bind(b, order, loads) or w.bind(w.commit(b), order, loads)
    shown = w.machines[w.H][0].end(b["th0"])
    return whole(w, with_own(w, run, {1: mask_point(1, b["S"], 1, shown["keys"], b["sent"], w.size)} if shown else {}))


def not_passed(make):
    """A packed batch among five approved helpers. Helpers 1 to 3 send the echo committed, and honest helpers 4 and 5 get End."""
    w = make()
    five = w.committee([Helper(w, a == 3) for a in (1, 2, 3, 4, 5)])
    w.cross(w.holders, five)
    b, on = w.batch(1, five, 5, commit=False), w.machines[five]
    keys = {3: run_keys(on[2].roles[five][2], 3, b["S"], b["rid"])} | {i: on[i - 1].end(b["th0"])["keys"] for i in (4, 5)}
    order = w.order(w.commit(b))
    run = w.bind(b, order, w.loads(order))
    return bool(run) and first_part(w, from_dealers(w, run, keys))


def disclosed(make):
    """Holder 1 loads on a batch that has not committed, and End brings what the helpers disclose."""
    w = make()
    b = w.batch(1, commit=False)
    order = w.order(b)
    load, on = w.holders[0].load(order), w.machines[w.H]
    keys = {a: x["streams"].get(1, x["keys"][3]) for a in (1, 2) for x in [on[a - 1].end(b["th0"])]}
    return whole(w, unmasked(w, order, load, keys | {3: w.stream_key(on[2].cross[w.on[0], w.H, 1][0], b["th0"])}))


def few(make):
    """A made-up order that lists the corrupt helper alone."""
    w = make()
    order = w.order(dict(helpers=w.H, D=[3], ypub=[0], th0=bytes(32)))
    load = w.holders[0].load(order)
    return bool(load) and whole(w, unmasked(w, order, load, {3: w.machines[w.H][2].cross[w.on[0], w.H, 1][0]}))


def reflected(make):
    """One honest machine is helper 1 and holder 1. Each ciphertext and each tag of their exchange returns to its sender."""
    w = make(one_machine=True)
    helper, holder = w.machines[w.H][0], w.holders[0]
    cts = helper.cross_start(w.H, w.on, 1), holder.cross_start(w.H, 1)
    if not all([x.cross_store(x.cross_tag(ct)) for x, ct in zip((helper, holder), cts)]):
        w.cross([holder], w.H, [(2, 1), (3, 1)], False)
        cts = None
    b = w.batch(1)
    order = w.order(b)
    run = w.bind(b, order, w.loads(order), names=cts and {(1, 1): digest([cts[0]] * 2)})
    keys = {1: bytes(32)} | {j: w.holders[j - 1].cross[w.H, 1][0] for j in (2, 3)}
    return whole(w, with_own(w, run, {1: point(w, order, run["nonces"], run["sent"][1], keys)}))


def other_committee(size):
    """Helpers 1 and 2 also serve a committee of five with three cheaters, which no holder has approved. The order names
    the approved helpers and a batch of the other committee, in which this many parties deal."""
    def play(make):
        w = make()
        other = w.committee(w.machines[w.H] + [Helper(w, True), Helper(w, True)])
        b = w.batch(1, other, size)
        order = w.order(b, helpers=w.H)
        run = w.bind(b, order, w.loads(order))
        if not run:
            return False
        if size == 3:  # Two honest dealers leave both outputs of a dealing uniform, so only the cheater's point is left.
            return whole(w, with_own(w, run, {}))
        return first_part(w, from_dealers(w, run, {i: run_keys(w.machines[other][i - 1].roles[other][2], i, b["S"], b["rid"]) for i in (3, 4, 5)}))
    return play


def false_rho(make):
    """The helpers get an order with another rho, and so a random matrix A'. The judge asks whether A'z - W is c A's1 up to an
    error as small as the second part of the nonce. These are noisy samples of a second public key. The play finds no key in them."""
    w = make()
    b, rho = w.batch(6), w.rng.randbytes(32)
    order = w.order(b)
    run, A, s = w.hand(w.bind(b, order, w.loads(order), told=order | {"rho": rho})), w.matrix(rho), w.truth[w.on[1]]["s"]
    seen = [(f["c"], sub(mul(A, f["z"], q), f["W"], q)) for i in range(6 * bool(run)) for f in [w.sign(run, i, "m")] if short(f["z"])]
    return any(max(map(abs, centre(sub(r, mul(c, mul(A, s[:N], q), q), q), q))) < 2**17 for c, r in seen)


def chosen_matrix(make, factor=49000):
    """The request holds a matrix, which no message of the protocol does, and the helpers take it. For the matrix 49,000,
    49,000 z - W is 49,000 c s1 less the second part of the nonce."""
    w = make()
    seen = [f for f in phases(w, 2, dict(A=[factor] + [0] * (N - 1))) if short(f["z"])][:2]
    return len(seen) == 2 and first_part(w, fit([(f["c"], [x / factor for x in centre(sub(scale(factor, f["z"], q), f["W"], q), q)]) for f in seen]))


def foreign_order(make):
    """Helper 1 gets the true order and one on a key of the adversary's own holders, in either turn."""
    for true_first in (False, True):
        w = make()
        own = [Holder(w, j, True) for j in (1, 2, 3, 4)]
        on, b = w.key(own), w.batch(1)
        w.cross(own, w.H)
        order, foreign = w.order(b), w.order(b, on)
        run, loads = true_first and w.bind(b, order, w.loads(order)), w.loads(foreign, own)
        nonces = [x["nonce"] for x in loads]
        sent = w.machines[w.H][0].bind(foreign, nonces, {(1, j): x["names"][0] for j, x in enumerate(loads, 1)}, [[0] * N])
        run = run or w.bind(b, order, w.loads(order))
        if run and sent and whole(w, with_own(w, run, {1: point(w, foreign, nonces, sent, {j: own[j - 1].cross[w.H, 1][0] for j in (1, 2, 3)})})):
            return True
    return False


def twice(make):
    """Two loadings of one batch, side by side up to the last list, and then one message on each. If the helpers bind once,
    the coordinator asks for the hand-off again."""
    w = make()
    b = w.batch(6)
    order = w.order(b)
    runs = [w.hand(w.bind(b, order, w.loads(order)), range(4)) for _ in range(2)]
    runs = [w.hand(run or dict(runs[0]), [4]) for run in runs]
    return None not in runs and first_part(w, from_two((w.sign(runs[0], i, "m"), w.sign(runs[1], i, "n")) for i in range(6)))


def shifted_gamma(make):
    """A signer shifts the constant term of the autocorrelation in its load, which moves v by SHIFT on each challenge."""
    w = make()
    shift = [0] * w.size
    shift[w.at + 2 * N] = -SHIFT * inv(12 * TAU, P) % P
    return any(opens(w, f) and not accepts(w, f) for f in phases(w, 3, dict(shift=shift)))


def lie(rejected, **lies):
    def play(make):
        w = make()
        return any(opens(w, f) and not (rejected and accepts(w, f)) for f in phases(w, **lies))
    return play


def shifted_mac_key(wrong):
    """The play hands the adversary a guess of s and the autocorrelation, right or wrong in one place. It shifts the MAC key,
    and the tags by the guess. The judge asks whether Tags passes, which would test the guess."""
    def play(make):
        w = make()
        guess, e = w.rand(w.at, P) + w.truth[w.on[1]]["K"][w.at:w.blocks], w.rand(4, P)
        guess[w.at] += wrong
        return bool(w.loaded(w.batch(1), shift=[0] * w.blocks + e + ext_times(guess, e, P)))
    return play


def void(make):
    """The order counts the void attempt too. If the helpers refuse this, the request still names it."""
    w = make()
    b = w.batch(2, void=[1])
    runs = (w.hand(w.bind(b, order, w.loads(order))) for order in (w.order(b), w.order(b, K=1)))
    f = w.sign(next(run for run in runs if run), 1, "m")
    return bool(f) and f["v"] == dot(factors(f["c"])[1], w.truth[w.on[1]]["gamma"])


def scaled(*fault):
    """A fault in the weights of a dealing, in these fields, scales the dealt value by 10/9. Then z lies near a multiple of q/9
    that tells c s1 modulo 9. The toy lacks the tests of a dealing, which do not bind beside fewer than T honest holders."""
    def play(make):
        w = make(fault=fault)
        for f in phases(w, 2):
            if max(abs(9 * x / q - round(9 * x / q)) for x in f["z"]) < .45:
                return first_part(w, solve(rows(f["c"], 9), [-round(9 * x / q) * q for x in f["z"]], 9))
    return play


def again(make):
    """A second load on the order of a batch that has signed. The request names the first nonces, or the new ones."""
    w = make(helpers=())
    run = w.loaded(w.batch(6))
    first = [w.sign(run, i, "m") for i in range(6)]
    nonces = [x["nonce"] for x in [w.holders[0].load(run["order"])]] + run["nonces"][1:]
    return first_part(w, from_two((a, w.sign(run, i, "n") or w.sign(run, i, "n", nonces=nonces)) for i, a in enumerate(first)))


def copied(event):
    def play(make):
        w = make(helpers=())
        run = w.loaded(w.batch(6))
        twin = copy.copy(w.holders[0])
        twin.records = copy.deepcopy(twin.records) if event else twin.records
        return first_part(w, from_two((w.sign(run, i, "m"), w.sign(run, i, "n", holders=[twin] + w.holders[1:])) for i in range(6)))
    return play


def helpers_alone(cheaters, nonces):
    """No holder cheats. The helpers pool their points of M, or of the masks of the nonces beside a response."""
    def play(make):
        w = make(holders=(), helpers=cheaters)
        run = w.loaded(w.batch(6))
        kept = {a: w.machines[w.H][a - 1].batches[run["b"]["th0"]] for a in cheaters}
        if not nonces:
            return whole(w, add(run["D"], at_vec({a: x["M"] for a, x in kept.items()}, 0, P), P))
        f = next(f for i in range(6) for f in [w.sign(run, i, "m")] if short(f["z"]))
        y = add(at_vec({a: x["attempts"][f["i"]]["yhat"][:N] for a, x in kept.items()}, 0, q), run["ypub"][f["i"]][:N], q)
        return first_part(w, fit([(f["c"], centre(sub(f["z"], y, q), q))]))
    return play


def late_read(what):
    """Helper 1 has handed off and erased the batch. Then its stored pairwise keys or cross keys are read."""
    def play(make):
        w = make()
        run = w.loaded(w.batch(1))
        b, helper = run["b"], w.machines[w.H][0]
        assert not helper.batches
        points = {"pairwise": lambda: {1: mask_point(1, b["S"], 1, run_keys(helper.roles[w.H][2], 1, b["S"], b["rid"]), b["sent"], w.size)},
                  "cross": lambda: {1: point(w, run["order"], run["nonces"], run["sent"][1], {j: helper.cross[w.on[0], w.H, j][0] for j in (1, 2, 3)})},
                  None: dict}
        return whole(w, with_own(w, run, points[what]()))
    return play


def misled(event):
    """Holder 1 approves a committee of three with two cheaters, and honest holder 4 does not."""
    def play(make):
        w = make()
        bad = w.committee([Helper(w, False), Helper(w, True), Helper(w, True)])
        w.cross(w.holders[1:3], bad), w.cross(w.holders[:1], bad, approve=event)
        b = w.batch(1, bad)
        order = w.order(b)
        run = w.bind(b, order, w.loads(order))
        return bool(run) and whole(w, add(run["D"], at_vec({a: w.machines[bad][a - 1].batches[b["th0"]]["M"] for a in (2, 3)}, 0, P), P))
    return play


def spoils(what):
    """One false value in a load, a false name of a cross key from signer 2, or a false ready tag of helper 3."""
    def play(make):
        w = make()
        run = w.loaded(w.batch(1), shift=[0] * (w.size - 1) + [what == "load"], names={(1, 2): digest("false")} if what == "name" else None)
        if run and what == "ready":
            run["ready"][1] = xor(run["ready"][1], digest("false"))
        return not (run and w.sign(run, 0, "m"))
    return play


RULES = [("the own echo committed, the pass", "End after step 2 gives the key", early), ("the pass", "in a packed batch End at two helpers outside D gives s1", not_passed),
         ("cross keys never open", "End gives the key", disclosed),
         ("2h + 1 helpers", "a list of h helpers gives the key", few), ("numbers, keys apart", "reflected ciphertexts give the key", reflected),
         ("the committee of the order", "a packed batch of another committee gives s1", other_committee(5)),
         ("rho in the context, rho beside the cross keys", "W and z give c A's1 within 2^17 for a second matrix, and no key is found", false_rho),
         ("A comes from rho", "two responses give s1", chosen_matrix), ("one request", "an order on another key gives the key", foreign_order),
         ("one request, one hand-off", "two responses on one nonce give s1", twice), ("Tags", "a shifted autocorrelation opens a rejected attempt", shifted_gamma),
         ("no void attempt", "v opens with no mask", void), ("a new nonce", "two responses on one nonce give s1, with no helper", again),
         ("the block x_0", "Tags passes on a shifted MAC key, given the signing key, which the play hands over", shifted_mac_key(0)),
         ("each round once", "round 3 on two values opens a rejected attempt", lie(True, ask_twice=True)),
         ("the factor Z", "v less one opens a rejected attempt", lie(True, lie_v=-1)), ("Verdict", "z opens on a false W", lie(False, lie_W=q // 16))]
IDLE = [("the committee of the order", "an unpacked batch of that committee, which loads too, gives the key", other_committee(3)),
        ("the block x_0", "Tags passes on a guess of the key that is wrong in one place", shifted_mac_key(1)),
        ("", "after a dealing on true weights, z read modulo 9 gives s1", scaled()),
        ("", "a false v, moved as far as the shifted autocorrelation moves it, opens a rejected attempt", lie(True, lie_v=SHIFT))]
LIMITS = [("a copy of the honest signer's record gives s1, with no helper", copied(True), copied(False), "with no copy"),
          ("false weights modulo q in a dealing give s1 from one response", scaled(q), scaled(q, P), "false weights in both fields"),
          ("h + 1 helpers read the key from M and D", helpers_alone((2, 3), False), helpers_alone((3,), False), "h helpers"),
          ("h + 1 helpers read s1 from a nonce and its response", helpers_alone((2, 3), True), helpers_alone((3,), True), "h helpers"),
          ("a late read of a helper's pairwise keys gives the key", late_read("pairwise"), late_read(None), "with no read"),
          ("a late read of its cross keys gives the key", late_read("cross"), late_read(None), "with no read"),
          ("one holder's approval of helpers over their bound gives the key", misled(True), misled(False), "with no approval"),
          ("one false value in a load ends the batch", spoils("load"), spoils(None), "with none"),
          ("so does a false name of a cross key", spoils("name"), None, ""), ("so does a false ready tag", spoils("ready"), None, "")]
RUNS, seeds, opened = 5, iter(range(10**6)), []


def line(name, play, drop, expect):
    """Runs a play, and names the tests at honest parties that refused."""
    worlds = []
    hits = iter([play(lambda **how: worlds.append(Scene(next(seeds), drop, **how)) or worlds[-1]) for _ in range(RUNS)])
    refused = sorted(set().union(*(w.refused for w in worlds)))
    r.line(name + f" (refused by {', '.join(refused)})" * bool(refused), RUNS, lambda: next(hits), expect)


print("2. Plays: 3 of 4 holders, 3 helpers at h = 1")
r = Report()
line("honest runs of 8 attempts, where z opens exactly on those that the true values accept", honest, (), True)
print(f"     {sum(opened)} of these {len(opened)} attempts opened")
for rules, gain, play in RULES:
    drop = rules.split(", ")
    line(f"dropped [{rules}]: {gain}", play, drop, True)
    for one in drop * (len(drop) > 1):
        line(f"   dropped [{one}] alone", play, [one], False)
    line("   under all rules", play, (), False)
print("3. Moves that fail")
for rules, gain, play in IDLE:
    line(f"dropped [{rules}]: {gain}" if rules else f"under all rules: {gain}", play, rules.split(", "), False)
print("4. Limits and faults, under all rules")
for gain, play, control, name in LIMITS:
    line(gain, play, (), True)
    if control:
        line("   " + name, control, (), False)
r.end()
