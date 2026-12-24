#!/usr/bin/env python3
"""Rime with the factor 4 for 8 in line 2 of Accept (specs/rime.md, section 9), and other slips that no signature shows.
Run: python3 attacks-rime-accept-factor.py      (about seven minutes on four cores; it needs a C compiler)

With the factor 4 the test takes half of the shift off the second part of a nonce, so an accepted response keeps the mean
c s2 / 2. The adversary forms this part from messages, sums it against the conjugates of the challenges, rounds, solves for
s1 and signs. Parts 1 and 2 run the reference on bytes. Parts 3 and 5 run the model of _rime_model.py on keys of the
reference, part 3 on the printed rows and part 5 on narrow ones. Part 4 is a count by the rule that part 5 checks. The control is the same move under the factor 8."""
from contextlib import nullcontext

from _rime_model import *


def factor_4(f, P, place, c, s, y):
    E, Q = f(P, place, c, s, y)
    return E - 2 * P.L * 4 * core.dot(y[P.n1:], core.times(c, s)[P.n1:]), Q


def wrong_row(f, P, place, c, s, y):
    E, Q = f(P, place, c, s, y)
    return E - place.lnMZ + 23320 * 10**6, Q


SLIPS = [  # the slip, and the labels of key, session and message; those of KeyCheck and Filter meet a case that the true step refuses
    ("none", nullcontext),
    ("Sample: the variance of nonces is 10% low", lambda: changed("sample", lambda f, P, key, use, name, a, b: f(P, key, use, name, (a[0] * 9 // 10, 1), (b[0] * 9 // 10, 1)))),
    ("Piece: values of size 4 turn into 3", lambda: changed("uniform", lambda f, *a: np.clip(f(*a), -3, 3))),
    ("KeyCheck: it always passes", lambda: changed("key_check", lambda f, *a: True), "long/91"),
    ("Filter: it always passes", lambda: changed("passes_filter", lambda f, *a: True), "filter", "filter", b"message 755"),
    ("Mask: the key is zero", lambda: changed("mask", lambda f, P, key, *a: f(P, bytes(32), *a))),
    ("Accept: 4 for 8", lambda: changed("exponent", factor_4)),
    ("row: lnMZ is 23320 for 30320", lambda: changed("exponent", wrong_row)),
    ("input of H: the token has no handle", lambda: without(b"token", 2)),
    ("input of F: all 64 coins read the counter 0", lambda: changed("F", lambda f, key, use, m, name: f(key, use, m * (use != core.COIN), name))),
    ("check: (V13) is left out, which no honest message meets", lambda: changed("require", lambda f, holds, why, *a: f(holds or why == "the own digest is not listed", why, *a))),
    ("control, Mask names the own place twice", lambda: changed("mask", lambda f, P, key, i, j, name: f(P, key, i, i, name))),
]


def four_sessions(label, first, message):
    born.cache_clear()
    key, good, sent = born(1, 2, 3, label), 0, []
    signers = {i: sign.Signer(key.shares[i]) for i in (1, 2)}
    for s in range(4):
        co, replies, _ = session(signers, message, first if s == 0 else f"{first}/{s}")
        sig = co.finish(replies)
        good += bool(sig) and verifies(key.g, message, sig)
        sent.append((replies, sig))
    return key, good, sent


print("1. One slip at all parties, 2 of 3 on the reference")
print("slip | sessions of four that give a signature | signatures that a stock verifier accepts | the bytes differ from a run with no slip")
for name, slip, *labels in SLIPS:
    labels = [*labels, *("key", "session", b"message")[len(labels):]]
    with slip():
        key, good, sent = four_sessions(*labels)
    print(f"{name} | {sum(bool(sig) for _, sig in sent)} | {good} |", "yes" if sent != four_sessions(*labels)[2] else "no")
    if name.startswith("KeyCheck"):
        print("  the true check passes on both shares:", all(core.key_check(key.P, key.P.places[0], integer_share(key, i, (1, 2))) for i in (1, 2)))
    if name.startswith("Filter"):
        print("  the true filter passes on the challenge of the first signature:", core.passes_filter(key.P, fips.sample_in_ball(65, sent[0][1][:48])))
born.cache_clear()

print("\n2. What the adversary forms from messages, less the true second part of the response (factor 4, on the reference)")
with changed("exponent", factor_4):
    for T, N, S, corrupt in ((2, 2, (1, 2), ()), (2, 3, (1, 3), (3,))):
        key, gaps = born(1, T, N), []
        P, signers = key.P, {i: Logged(key.shares[i]) for i in S}
        for s in range(6):
            co, replies, _ = session(signers, b"message", f"view/{N}/{s}")
            truth = lambda i, k: P.L * signers[i].nonces[k][1280:] + core.times(co.picks[k].c, integer_share(key, i, S)[1280:] // 4)
            if corrupt:
                gaps += [(o - truth(1, k)) / P.L for k, o in view_of_one(co, replies, 1, {3: key.shares[3]}).items()]
            else:
                gaps += [o - (truth(1, k) + truth(2, k)) / P.L for k, o in view_of_sum(co, replies).items()]
        count = T - len(corrupt)
        print(f"{T} of {N}, {len(corrupt)} corrupt: {len(gaps)} responses, largest gap {np.abs(gaps).max():.0f} (bound {4100 * count}),",
              f"variance {np.var(gaps) / count / CELL:.2f} of {count} times 2^26 / 12")

print("\n3. Mean of the second part as a multiple of c s2, on the printed rows")
print("T of N | who looks | factor 4 | control, factor 8 | accept rate times M, 4 and 8")
for T, lone_count, sum_count in ((2, 2400000, 640000), (5, 1600000, 320000)):
    key, S = born(1, T, T), tuple(range(1, T + 1))
    w, shares = printed(key.P), [integer_share(key, i, S) for i in S]
    assert same_exponent(key.P, shares[0], w)
    f = slopes(T, lone_count, shares[0], w)
    print(f"{T} of {T} | T - 1 corrupt | {f[2].slope:.2f} +- {f[2].error:.2f} | {f[0].slope:.2f} +- {f[0].error:.2f} | {f[2].rate * w.M:.3f}, {f[0].rate * w.M:.3f}")
    f = sums(10 + T, sum_count, shares, w)
    print(f"{T} of {T} | coordinator alone | {f[2][2]:.2f} +- {f[2][3]:.2f} | {f[0][2]:.2f} +- {f[0][3]:.2f} |")

print("\n4. The rule: m = 4 h (V + 2^26 / 12) / (49 (0.5 / %.2f)^2) responses for h honest signers, and K / M^h of them in a session" % RIGHT)
print("T of N | sessions beside T - 1 corrupt | sessions for the coordinator alone")
for T, N in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)):
    P = suites.params(suites.suite_of(1), T, N)
    w = printed(P)
    print(f"{T} of {N} |", " | ".join(bits(need(h * (w.V + CELL), 1, 0.5) / (P.K / w.M**h)) for h in (1, T)))


def attack(key, corrupt, image, total, count):
    """Twice the mean, rounded. Gives the error against the truth (for the judge) and whether each way of rounding signs."""
    truth = sum(s for U, s in pieces(key).items() if set(corrupt) <= set(U))
    estimate, S = rescaled(total[1280:] / (49 * count) / 0.5), tuple(key.shares)
    wins = []
    for surest in (True, False):
        x1 = first_part(key.g.rho, image, estimate, surest)
        wins.append(x1 is not None and (x1 == truth[:1280]).all() and signs_alone(key.g, x1 + rest(key, corrupt, S)))
    return np.std(estimate - truth[1280:]), wins


print("\n5. The whole attack on narrow rows, with kappa = 2.5 at 5 of 5 and 2 at 2 of 2. A win is s1 itself and a forgery for a stock verifier.")
print("setting | responses, as a share of the rule | error | error by the rule | win at the surest 1,280 places | win on five polynomials | control, factor 8")
words = lambda wins: " | ".join("yes" if x else "no" for x in wins)
key, S = born(1, 5, 5), (1, 2, 3, 4, 5)
x, image = integer_share(key, 1, S), known_part(key, S[1:], 1, S)[1]
for factor, steps in ((8, 4), (12, 1)):
    w = narrow(printed(key.P), factor, x)
    rule, total, count = need(w.V + w.R, 1, 0.5), 0, 0
    for step in range(steps):
        more = lone(20 * factor + step, int(rule / 4 * w.M * 1.13), x, w, [FACTOR_4, TRUE_TEST])
        total, count = total + more[0], count + more[1]
        error, wins = attack(key, S[1:], image, total[0], count[0])
        print(f"5 of 5, four corrupt, widths / {factor}, M = {w.M:.1f} | {count[0]}, {count[0] / rule:.2f} | {error:.3f} | {sqrt((w.V + w.R) / 49 / count[0]) / 0.5:.3f} |",
              words(wins), "|", "win" if any(attack(key, S[1:], image, total[1], count[1])[1]) else f"no win after {count[1]}", flush=True)
key, S = born(1, 2, 2), (1, 2)
shares = [integer_share(key, i, S) for i in S]
w = narrow(printed(key.P), 16, *shares, kappa=2)
rule, total, control, count = need(2 * (w.V + w.R), 1, 0.5), 0, 0, 0
for step in range(2):
    more, also = joint(400 + step, int(rule * 0.3), shares, w, FACTOR_4), joint(410 + step, int(rule * 0.3), shares, w, TRUE_TEST)
    total, control, count = total + more[0], control + also[0], count + more[1]
    error, wins = attack(key, (), key.g.t, total, count)
    print(f"2 of 2, none corrupt, widths / 16, M = {w.M:.1f} | {count}, {count / rule:.2f} | {error:.3f} | {sqrt(2 * (w.V + w.R) / 49 / count) / 0.5:.3f} |",
          words(wins), "|", "win" if any(attack(key, (), key.g.t, control, count)[1]) else f"no win after {count}", flush=True)
