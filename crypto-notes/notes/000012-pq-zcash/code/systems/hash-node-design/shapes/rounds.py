"""Sizes, round errors and side conditions of the shapes in shapes.txt.

Sections "Shapes and costs", "Round errors", BA.2 and B.6 of the page.
"""
from math import log2, sqrt

from model import Q, Shape, elements, listed, object_bytes, statement, step

S = listed()
print("shape    room   proof  object  calls  with St  first-level leaves  grinding")
for name, (s, ib, nb) in S.items():
    print(f"{name:6}{s.room():7}{8 * s.words():8}{object_bytes(s, ib, nb):8}{s.calls():7}"
          f"{s.calls() + statement(elements(ib, nb)):9}{s.t[0]:10} * 2^{s.d[0]:<8}"
          + ", ".join(map(str, s.g)))

print("\nBits of the round errors")
print("shape    worst  which       sum, each kind once  sum, every round    seeds  Shape::bits")
for name, (s, _, _) in S.items():
    err = s.errors()
    weakest = max(err, key=lambda k: err[k][0])
    once = -log2(sum(e for e, _ in s.errors(True).values()))
    print(f"{name:6}{s.worst():8.2f}  {weakest:12}{once:19.2f}{s.total():18.2f}"
          f"{s.seed_bits():9.1f}{s.code_bits():13.2f}")
    assert s.worst() >= 132 and s.seed_bits() >= 133

print("\nEvery kind of round, in bits (times its number)")
for name in ("C_S", "A", "S", "D", "W"):
    print(f"{name}: " + ", ".join(f"{k} {-log2(e):.1f}" + (f" (x{c})" if c > 1 else "")
                                  for k, (e, c) in S[name][0].errors().items()))

print("\nConditions of Theorem I (standard-parts design, G.1) and Theorem A (pinned last level)")
for name, (s, _, _) in S.items():
    failed = [k for k, ok in s.conditions().items() if not ok]
    slack = s.A - (s.dim + 3 * s.seeds - 2)
    print(f"{name:6} {len(s.conditions())} conditions, failed: {failed or 'none'};"
          f" threshold above the least allowed by {slack}")
    assert not failed

print("\nThe last level's queries if only the Johnson bound is used, in bits")
for name, (s, _, _) in S.items():
    print(f"{name:6}{s.g[-1] - s.t[-1] * log2(sqrt(s.D[-1] / s.n[-1])):7.1f}")

print("\nChances that an honest prover aborts, with the hash as an oracle, in bits")
print(f"  at the pin (the challenge lies in a plane over the word field): 64; eight attempts: {8 * 64}")
for kind, bad in (("narrow", 64), ("wide", 256)):
    print(f"  before the first nonce, {kind} shape, {bad} bad values: {-log2(bad / Q):.0f}")

print("\nCalls that a step adds to its children's verifiers and statements")
for label, k, e, hiding in (("hiding, one child, wallet format", 1, 44, 1), ("plain, one child", 1, 44, 0),
                            ("plain, two children", 2, 44, 0), ("rel, top", 1, 55, 1), ("seal", 1, 56, 0)):
    print(f"  {label}: {step(k, e, hiding)}")
child = {n: s.calls() + statement(elements(ib, nb)) for n, (s, ib, nb) in S.items()}
for name in ("C_S", "C_L", "fast"):
    used = child[name] + step(1, 44, 1)
    print(f"  {name} over its own shape: {used}, leaving {S[name][0].room() - used} for the application")

print("\nThe aggregation steps (Section BA.2): calls, and room")
for ident, shape, kid, k, slots, depth in (
        ("wr", "W", "C_S", 64, 0, 0), ("ws", "W", "C_S", 16, 0, 0), ("wm", "W", "W", 8, 0, 0),
        ("wc", "W", "W", 8, 2048, 20), ("wa", "W", "A", 8, 2048, 14), ("dr", "D", "C_S", 4, 0, 0),
        ("da", "D", "A", 4, 128, 10)):
    app = 5 + k + 10 * k + (slots * (depth + 1) - 1 if slots else 0)
    print(f"  {ident}: {k * child[kid] + step(k, 55, 0) + app} of {S[shape][0].room()}")
for ident, shape, kid, e, hiding in (("dn", "D", "W", 55, 0), ("rel, top", "A", "D", 55, 1), ("seal", "S", "A", 56, 0)):
    print(f"  {ident}: {child[kid] + step(1, e, hiding)} of {S[shape][0].room()}")

print("\nTrue randomness for one hiding proof (leaf salts, key, masks), MB")
for name in ("C_S", "C_L", "RF_S", "A"):
    s = S[name][0]
    stride = (4 * s.R + 7) // 8 * 8
    print(f"  {name}: {8 * (8 * s.n[0] + 128 + s.mask_blocks() * stride + (3 << s.m[0])) / 1e6:.1f}")

print("\nShape M, with the ML-DSA region: bits of the worst round and of the sum, and the worst round of the lanes")
for name, text, e in (("F", "12,52,1,0,0,1,352,6,12,54,17,5,9,28,14/38,763,4", 15), ("S", "12,52,1,0,0,1,512,6,11,59,18,4,9,27,17/59,718,4", 13)):
    s = Shape(text, e)
    lanes = max(v[0] for k, v in s.errors().items() if k == "rho" or "X" in k)
    print(f"  {name}: {text}\n     {s.worst():.2f}, {s.total():.2f}, {-log2(lanes):.1f}")
    assert all(s.conditions().values())
