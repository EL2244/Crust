#!/usr/bin/env python3
"""Open Rime: a committed coin that shows beside its response gives the share slowly. And what an opened accept coin shows.
Run: python3 attacks-rime-open-coin.py      (about five minutes on four cores; it needs a C compiler)

In the open form (ideas/test-split/rime-cheaters.md) at most one of nonce seed, coin seed and response leaves for an attempt.
Here this rule is dropped for coins, and the seed of each coin shows after Sign. Below the level Phi a signer nearly always responds, so these responses
keep most of their shift, and those above the level lean the other way. The coordinator sums the two kinds apart. Part 1 runs
the reference on bytes. The other parts run the model of _rime_model.py on keys of the reference, without the tests Short and
Spread. Narrow rows take Phi = 0.8 / M. The control is the same sum with no coin."""
from _rime_model import *


class Shows(open_form.OpenSigner):
    def sign(self, request):
        state = self.states[request[:64]]
        self.nonces = self.draws(state, range(self.P.drawn))[0]
        return super().sign(request), state.coin_seeds


def logged(f, *a):
    calls.append((a, f(*a)))
    return calls[-1][1]


print("1. On the reference, suite 9 at 2 of 3, twelve sessions")
key, S, calls, sides, gaps = born(9, 2, 3), (1, 2), [], [], []
g, P = key.g, key.P
signers = {i: Shows(key.shares[i]) for i in S}
with changed("outcome", logged):
    for s in range(12):
        co = open_form.OpenSession(g, {i: x.offer(fresh(f"offer/{s}/{i}", 48)) for i, x in signers.items()})
        co.take_commitments({i: signers[i].commit(b, fresh(f"next/{s}/{i}", 48)) for i, b in co.commit_requests({i: fresh(f"salt/{s}/{i}") for i in S}).items()})
        opened = {i: signers[i].reveal(b, yes) for i, b in co.reveal_requests(b"", b"message", fresh(f"audit/{s}")).items()}
        replies = {i: signers[i].sign(b) for i, b in co.sign_requests(opened).items()}
        co.finish({i: v for i, (v, _) in replies.items()})
        for a, z in co.m[1].z.items():
            k = co.live[a]
            digest, U = open_form.coin_of(g, 1, k, replies[1][1][k], co.ssid)
            assert digest == co.m[1].listed[2 * k + 1]
            sides.append(U < P.places[0].phi)
            gaps.append(-open_form.residue(g, 1, S, co.picks[a].c, z, co.m[1].tops[k]) - signers[1].nonces[k][1280:] - core.times(co.picks[a].c, integer_share(key, 1, S)[1280:] // 4))
print(f"party 1 sent {len(sides)} responses, {sum(sides)} with the coin below the level; from messages the coordinator forms their second parts within {np.abs(gaps).max()}")
rows = {p: printed(P, n) for n, p in enumerate(P.places)}
same = sum(lib.outcome(C.byref(rows[p]), E, Q, blur / 2**28, U / 2**64, (R + 1) / 2**64) == code for (p, E, Q, blur, U, R), code in calls)
print(f"the model and the reference give the same outcome in {same} of {len(calls)} calls")


def gain(f):
    """The squared slope, in the mean over responses. It takes the place of the squared bias in the rule."""
    return (f[12].rate * f[12].slope**2 + f[13].rate * f[13].slope**2) / f[11].rate


print("\n2. Mean of the second part as a multiple of c s, on the printed rows of suite 9, and sessions by the rule")
print("T of N, place | Phi, 1 / M | coin below the level: share of attempts, mean | above | control, no coin | sessions")
for T, N, count in ((2, 3, 1600000), (3, 5, 1600000), (5, 5, 1600000)):
    key, S = born(9, T, N), tuple(range(1, T + 1))
    for n, place in enumerate(key.P.places):
        w, x = printed(key.P, n), integer_share(key, S[n], S)
        assert same_exponent(key.P, x, w, n)
        f = slopes(10 * T + n, count, x, w)
        print(f"{T} of {N}, {n + 1} | {w.phi:.2f}, {1 / w.M:.2f} |", " | ".join(f"{f[k].rate:.2f}, {f[k].slope:.2f} +- {f[k].error:.2f}" for k in (12, 13, 11)),
              "|", bits(need(w.V + CELL) / gain(f) / (key.P.K * f[11].rate)), flush=True)

print("\n3. The whole attack, 3 of 5, on the third signer. A win is its piece, and beside two corrupt signers a forgery for a stock verifier.")
print("The adversary takes the two slopes from runs on a share of its own.")
print("setting | responses, as a share of the rule | error | by the rule | win at the surest 1,280 places | on five polynomials | control, no coin")
key, S = born(9, 3, 5), (1, 2, 3)
x, own = integer_share(key, 3, S), integer_share(born(9, 3, 5, "own"), 3, S)
for factor, steps in ((1, 3), (8, 5), (12, 2)):
    w = narrow(printed(key.P, 2), factor, own) if factor > 1 else printed(key.P, 2)
    w.phi = w.phi or 0.8 / w.M
    f = slopes(factor, 800000 if factor > 1 else 3200000, own, w)
    rule, total, count = need(w.V + w.R) / gain(f), 0, 0
    for step in range(steps):
        more = lone(10 * factor + step, int(rule / 4 * w.M), x, w, [OPEN, OPEN])
        total, count = total + more[0], count + more[1]
        weights = np.array([f[12].slope, f[13].slope])
        error, wins = recover(key, (1, 2), 3, S, (weights @ total)[1280:] / (49 * weights**2 @ count))
        control = recover(key, (1, 2), 3, S, total.sum(0)[1280:] / (49 * count.sum()))[1]
        print(f"widths / {factor}," if factor > 1 else "printed,", f"M = {w.M:.1f}, slopes {weights[0]:.2f} and {weights[1]:.2f} | {count.sum()}, {count.sum() / rule:.2f} | {error:.3f} |",
              f"{sqrt((w.V + w.R) / 49 / (weights**2 @ count)):.3f} |", " | ".join("yes" if v else "no" for v in wins), "|", "win" if any(control) else "no win", flush=True)

print("\n4. The mean of an opened coin of a refusal, on the printed row of the first signer at 3 of 5 and on a narrow one, for a share of six pieces and of one")
print("row | pieces | b^2 | the coin of the accept test | formula (1 - e^(b^2) / M^2) / (2 - 2 / M) | control, the coin of an excuse | (1 + Phi) / 2")
six = integer_share(key, 1, S)
for factor, count in ((1, 4800000), (4, 800000)):
    w = narrow(printed(key.P), factor, six) if factor > 1 else printed(key.P)
    w.phi = w.phi or 0.8 / w.M
    for pieces_, y in ((6, six), (1, x)):
        f, b2 = slopes(70 + factor + pieces_, count, y, w), shift(y, w)
        print(f"widths / {factor}" if factor > 1 else "printed", f"| {pieces_} | {b2:.4f} | {f[14].mean:.4f} +- {f[14].error:.4f} | {(1 - exp(b2) / w.M**2) / (2 - 2 / w.M):.4f} |",
              f"{f[15].mean:.4f} +- {f[15].error:.4f} | {(1 + w.phi) / 2:.4f}", flush=True)
