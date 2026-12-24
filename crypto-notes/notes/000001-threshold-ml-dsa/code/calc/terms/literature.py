#!/usr/bin/env python3
"""Substitutions in published bounds (security/adaptive-literature.md) and small counts of security/randomness-local.md.
Run: python3 literature.py

Each line gives a figure as log2, unless it says otherwise, beside the figure that the page prints. The formulas are those
that the pages quote. Rows of Rime and the number of witnesses are read from stored outputs. A figure that is not met ends the run."""
import re
import sys
from math import comb, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
missed = []


def show(label, got, printed, within=0.05, digits=1):
    ok = abs(got - printed) <= within + 1e-9
    missed.extend([] if ok else [label])
    print(f"  {label}: {got:.{digits}f}; printed {printed}: {'ok' if ok else 'MISSED'}")


def lsum(*xs):
    top = max(xs)
    return top + log2(sum(2.0 ** (x - top) for x in xs))


def passes_one(term):
    """The point, as log2, at which a rising term reaches 1."""
    low, high = 0.0, 300.0
    for _ in range(80):
        low, high = ((low + high) / 2, high) if term((low + high) / 2) < 0 else (low, (low + high) / 2)
    return low


def cells(name, first, after=""):
    """The cells of the first row that starts with these words, below a line that starts with after."""
    text = (CALC / name).read_text()
    row = next(x for x in text[text.index(after):].splitlines() if x.strip().startswith(first))
    return [c.strip() for c in row.split("|")]


print("adaptive-literature.md, 2026/2203 section 4.2: the most parties n with C(n, n/2) <= p / 2^bits")
most = lambda p, bits: max(n for n in range(2, 300) if comb(n, n // 2) << bits <= p)
ORDER = 2**252 + 27742317777372353535851937790883648493  # the order of the group on Curve25519, RFC 7748
show("p = 2^256, 128 bits, parties", most(2**256, 128), 131, 0, 0)
show("Curve25519, 128 bits, parties", most(ORDER, 128), 127, 0, 0)
show("Curve25519, 126 bits, parties", most(ORDER, 126), 129, 0, 0)
show("FROST's term 2 (n q)^2 / p is 1 at n = 131, q", passes_one(lambda q: 1 + 2 * (log2(131) + q) - 256), 120.5)

print("adaptive-literature.md, terms that end at DL, with Adv = t^2 / p, p = 2^256 and t queries: the t at which they pass 1")
fork = lambda t, twice: lsum(t + (t + 2 * (t + twice) - 256) / 2, 2 * t - 256)
show("Theorem 7.1 after the fork, Q sqrt(Q Adv) + Q^2 / p", passes_one(lambda t: fork(t, 0)), 51, 0.5)
show("the same with the solver at twice the time", passes_one(lambda t: fork(t, 1)), 51, 0.5)
show("algebraic adversaries, Q Adv", passes_one(lambda t: 3 * t - 256), 85, 0.5)
show("Glacius, sqrt(q eps)", passes_one(lambda t: (3 * t - 256) / 2), 85, 0.5)

print("adaptive-literature.md, 2020/765 Theorem 5.4: the term q^2 / 2^(n+1) at n = 128")
show("it is 2^-64 at q", passes_one(lambda q: 2 * q - 129 + 64), 32.5)
show("it is 1 at q", passes_one(lambda q: 2 * q - 129), 64.5)

print("randomness-local.md, one-round Rime: root search (m digits at a root modulo 7,681) and rank search, from security/randomness-rime-digits.out and rime/one_round.out")
LP, rows = log2(7681), {}
for size in ("2 of 2", "2 of 3", "2 of 4", "2 of 5", "3 of 3", "3 of 4", "3 of 5", "4 of 4", "4 of 5"):
    c = cells("security/randomness-rime-digits.out", size, "T of N")
    rows[size] = int(c[1]), int(c[2]), float(c[3]), 2 * log2(float(cells("rime/one_round.out", size, "suite 10")[2]))  # m, K, trials for a content, two accept tests
fixed = [log2(256 * K) / 2 for _, K, _, _ in rows.values()]
show("bits more at one fixed attempt and root, (1/2) log2(256 K), least", min(fixed), 5.5)
show("the same, most", max(fixed), 6.5)
for size, (m, K, content, accept) in rows.items():
    if m == 24:  # a table of 2^t contents at the root of their trials, then one search over trials; the accept tests repeat the whole
        pair = m * LP - log2(256 * K)
        t = pair / 3
        show(f"collision search at {size}, trials", lsum(t + content / 2, (content + pair - t) / 2) + accept, 106, 0.5)
        show(f"collision search at {size}, requests in the table", t, 100, 0.6)
m, K, content, accept = rows["3 of 5"]
show("rank search at 3 of 5, tokens for the accept tests of K attempts", K * accept, 27, 0.5)
show("rank search at 3 of 5, trials: a search over pairs and roots, two contents a step, for each token", (m - K + 1) * LP / 2 + 1 + content / 2 + K * accept, 103, 0.5)

print("randomness-local.md, witnessed gifts at 17 of 25, in bytes: fields of proofs/resets-short-keys.md section 7, h from security/resets-short-keys-budget.out")
h = [int(x.split(";")[0]) for x in cells("security/resets-short-keys-budget.out", "17 of 25", "Table 6")[1:3]]
gift, taker = lambda asked: (146 + 32 + 33) * asked + 8, 1 + 65 * 24
show(f"one gift, {h[0]} witnesses asked", gift(h[0]) + taker, 5800, 50, 0)
show("one gift, all 24 asked", gift(24) + taker, 6600, 50, 0)
show(f"refill by 17 givers at h = {h[0]}, the least", 17 * gift(h[0]) + taker, 73000, 500, 0)
assert h[0] <= h[1]

print("randomness-local.md, range keys under copies: terms of Theorem 1 of proofs/resets-range-keys.md with no hardness assumption, 26 parties, 2^20 sessions")
QH, QR, N, U, J = 128, 64, 26, 20, 20 + log2(26)
small = lambda nd: lsum(lsum(log2(3) + nd, 0) + QH - 256, log2(N) + QR - 256, J + log2(N) + nd - 174, U + 1 + nd + QH - 17 * log2(8380417))
lemma_e = lsum(lsum(J, log2(N)) + lsum(QH - 254, 2 * QH - 513), 2 * QR - 257)  # Lemma E of proofs/resets-short-keys.md, over one-time and identity keys
stored = float(re.search(r"session 1 small terms, log2: as specified (\S+)", (CALC / "security/resets-range-keys.out").read_text())[1])
show("one dealing, without Lemma E, against security/resets-range-keys.out", small(0), stored)
for nd, printed in ((0, -101), (22, -101), (64, -62)):
    show(f"2^{nd} dealings, with Lemma E", lsum(small(nd), lemma_e), printed, 0.5)

print("randomness-local.md, two sums with one mark: 4 (2 sqrt(2 D Q) + sqrt(Q_c))^2 (Q + Q_c) 2^-256 of proofs/range-keys-quantum.md section 2, Q_c = 2^80, passes 1 at Q")
mark = lambda q, d: 2 + 2 * lsum(1 + (1 + d + q) / 2, 40) + lsum(q, 80) - 256
show("depth 2^40", passes_one(lambda q: mark(q, 40)), 105, 0.5)
show("no cap on depth, D = Q", passes_one(lambda q: mark(q, q)), 84, 0.5)

sys.exit(1 if missed else 0)
