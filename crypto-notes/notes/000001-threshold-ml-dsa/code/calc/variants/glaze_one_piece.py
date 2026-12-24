"""Glaze on one piece a party, where all N holders sign beside f = (N - 1)/2 corrupt ones (proofs/pingo-wider-check.md, section 5).

Run: python3 glaze_one_piece.py   (about two minutes)

The model is the function glaze of term_rivals.py, as for Glaze on a ramp (glaze_ramp_rows.py): a pool of 10,000 attempts on Shamir shares, f verifiers
for each proof, a level for 2^72 attempts, spare commitments ready, and 0.7% on B^2 for rounding kappa. A piece has 1/(N - f) of the variance of a hard key.
Widths, cells and blocks are those that send least within a mean number of rounds, among the 40 best rows of a rough order, with B rounded up to four places and the level to two.
A proof with its leaf takes 55.5 kB (glaze_proof_size.py), or 58.1 kB as in term_rivals.py, which adds the view, the link and the paths of a reply, and a response takes 3.68 kB.
Proofs by vector OLE take the prices of vole_stores.py (proofs/glaze-vole.md), as term_rivals.py holds them, with a response of 3.2 kB and without the set-up of the stores.
A party receives the summed cells of each prepared attempt, 96 bytes for each signer and block, and 6 for each signer and call (specs/glaze.md, section 9). With one sum
(proofs/glaze-vole.md, Lemma P8) it receives 0.06 kB for each challenge and the summed cells of a called attempt only.
Pool and rounds are counts, and the rates of hints are those of _capped_joint_glaze.py and _centred.py. The rows of the ramp have T < N, so these prices are estimates outside its theorem.
The controls of part 1 are programs on the same rates. Part 4 tests two constants of the plain rows apart from them: B by the key check of specs/glaze.md, section 5, on normal pieces, and the level by the bound Z of glaze_z.py.
"""
import re
import sys
from functools import lru_cache
from math import ceil, comb, exp, floor, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri

import _capped_joint_glaze as GL
import _centred as CE
from _pingo import GAUSS, rest

HERE, Q, KEYS, SIZES, bad = Path(__file__).resolve().parent, 8380417, 2000, (25, 33, 41, 49), []


def check(name, holds):
    print("ok  " if holds else "FAIL", name, flush=True)
    bad.extend([] if holds else [name])


def part(name, a, b, swaps=(), **space):
    text = (HERE / name).read_text()
    text = text[text.index(a):text.index(b)]
    for old, new in swaps:
        assert text.count(old) == 1
        text = text.replace(old, new)
    space.update(__file__=str(HERE / name))
    exec(text, space)
    return space


names = dict(GL=GL, CE=CE, np=np, brentq=brentq, ndtr=ndtr, ndtri=ndtri, lru_cache=lru_cache, ceil=ceil, comb=comb, exp=exp, log=log, log2=log2, sqrt=sqrt, S=1.0, q=Q, LN2=log(2))
names = part("term_rivals.py", "count = lambda", "# ---- Pingo", **names)
T = part("term_rivals.py", "PROOF = {", "def glazes", (      # a wider search, rounded constants, and level, chain, pass of the format, widths and cells beside the price
    ("pf, .192*b))", "pf, .192*b, s1, h, b))"), ("for B, pf, cm in (c[0], c[4], c[12]):", "for B, pf, cm, *at in c[:40]:\n        B = ceil(B*1e4)/1e4"),
    ("xtol=2e-3)", "xtol=2e-3); L = ceil(L*100)/100"), ("best = p + (B,)", "best = p + (B, L, n, pf, *at)")), **names)
GL.clip_mass = lru_cache(None)(GL.clip_mass)
Z = part("glaze_z.py", "import math", 'print("P = ')
TW = np.exp(1j * np.pi * np.arange(256) / 256)
ev = lambda x: np.fft.fft(x * TW, axis=-1)


def passes(gam, om, bt):
    """The key check of specs/glaze.md, section 5, on the spectra gam of the rests."""
    s = 9 ** 6 * 6 / (-(-702 * bt // 100000) * log(2))
    b = floor(s * bt / 1e4)
    tg = s * np.maximum(np.sqrt(gam / (1 - om)), 2 ** -10)
    ka = np.round((np.fft.ifft(tg, axis=-1) / TW).real)
    ka[:, 1:128] = np.clip(ka[:, 1:128], -364, 364)
    ka[:, 128], ka[:, 129:] = 0, -ka[:, 127:0:-1]
    ka[:, 0] += np.ceil((tg * (1 + 1e-9) - ev(ka).real).max(1)) + 1
    k2 = ev(ka).real ** 2
    return (np.abs(ka[:, 0]) <= 29524) & (49 * k2.mean(1) + 44.76 * k2.std(1) <= b * b) & (49 * gam.mean(1) + 44.76 * gam.std(1) <= (b / s) ** 2 - 0.016 ** 2)


def glaze(t, n, f, variance, centred=0, size=55.5, rounds=5.25, bits=(10, 11), proof="hash", stretch=1.0):
    T["PROOF"]["hash"] = lambda f: (size, size * f)
    x = T["glaze"](t, n, 64, centred, eng="hm", proof=proof, f=f, n2=1.007 * variance * stretch**2, lim=rounds, bits=bits)
    x = dict(zip("sent rounds prepared received B level chain passes first second bits".split(), x))
    blocks = (x["rounds"] - 2 / x["passes"]) / 2      # a block takes two rounds and a call two more; the function charges 6 bytes for each signer and attempt
    return dict(x, received=x["received"] + t * (0.096 * blocks + 0.006 / x["passes"] - 0.006 * x["prepared"]))


one = lambda n, **more: glaze(n, n, n // 2, 1 / (n - n // 2), **more)
both = lambda x: (x["sent"], x["received"])
late = lambda x: x["received"] - x["prepared"] * (0.192 * x["bits"] - 0.06) + 0.192 * x["bits"] / x["passes"]
print("1. Controls: Glaze on a ramp on cells of 10 bits, kB sent and received, beside atlas/joint-test-majority.out (plain) and pingo_costs.out (centred row)")
plain, cent = (HERE.parent / "atlas" / "joint-test-majority.out").read_text(), (HERE / "pingo_costs.out").read_text()
for t, n, f in ((13, 19, 6), (17, 25, 8)):
    stored = [float(v) for text, form in ((plain, r"%d of %d, \d+ corrupt: [\d.]+ attempts, (\d+) kB sent, (\d+) received"), (cent, r"centred row, %d of %d: kB sent, received \[([\d.]+), ([\d.]+)\]"))
              for v in re.search(form % (t, n), text).groups()]
    x, y = ([v for c in (0, 1) for v in both(glaze(t, n, f, rest(t, t, n, f, (2, 3)), c, bits=(10,), stretch=s))] for s in (1.0, 1.1))
    check(f"{t} of {n} gives {[round(v) for v in x]}, within 3% of {[round(v) for v in stored]}", all(abs(a / b - 1) < 0.03 for a, b in zip(x, stored)))
    check(f"control: with shifts a tenth longer the bytes sent miss it: {[round(v) for v in y[::2]]}", all(a / b - 1 > 0.03 for a, b in zip(y[::2], stored[::2])))

print("2. All N sign, kB sent; received. Within 5.25 rounds, on cells of 10 or 11 bits: at a proof of 55.5 kB | at 58.1 kB | with shifts a tenth longer | on cells of 10 bits || within 5 rounds, at 55.5 | at 58.1 || within 8 rounds, at 55.5 | on cells of 10 bits")
print("   then the first row: rounds, prepared attempts, pass of the format | deviations, bits of a cell, B, level, chain | received with one sum")
rows, FORM = {}, "{rounds:.2f}, {prepared:.1f}, {passes:.3f} | {first}; {second}, {bits}, {B:.4f}, {level:.2f}, {chain}"
for n in SIZES:
    for centred in (0, 1):
        x = [one(n, centred=centred, **more) for more in ({}, dict(size=58.1), dict(stretch=1.1), dict(bits=(10,)), dict(rounds=5.0), dict(rounds=5.0, size=58.1), dict(rounds=8.0), dict(rounds=8.0, bits=(10,)))]
        rows.update({} if centred else {f"{n}, 5.25 rounds": (n, x[0])} if n > 25 else {"25, 5.25 rounds": (n, x[0]), "25, 5 rounds": (n, x[4]), "25, 5 rounds, 58.1 kB": (n, x[5])})
        print(f"   {n}, {n // 2} corrupt{', centred row' * centred}: %.0f; %.0f | %.0f; %.0f | %.0f; %.0f | %.0f; %.0f || %.0f; %.0f | %.0f; %.0f || %.0f; %.0f | %.0f; %.0f" % sum(map(both, x), ()))
        print("      " + FORM.format(**x[0]) + " | %.0f" % late(x[0]), flush=True)

print("3. All 25 sign, proofs by vector OLE: kB sent; received; received with one sum | both directions; with one sum")
for rounds in (5, 5.25):
    for name, proof in (("pairwise", "pairs"), ("shared", "shared")):
        x = one(25, proof=proof, rounds=rounds)
        rows[f"25, {rounds} rounds, {name}"] = (25, x)
        print(f"   within {rounds} rounds, {name}: %.0f; %.0f; %.0f | %.0f; %.0f" % (*both(x), late(x), sum(both(x)), x["sent"] + late(x)), flush=True)


def passed(n, x, scale, rng):
    """How many drawn keys pass the key check at all n pieces, with B scaled."""
    v = np.repeat([x["first"]**2 / n - 256, x["second"]**2 / n - ((Q - 1) >> x["bits"])**2 / 12 - 256], (5, 6))
    omega, widths = max(1200**2 / v[-1], 32 * 1183**2 / v[0]), np.repeat(GAUSS, (5, 6)) / sqrt(n - n // 2)
    gamma = ((abs(ev(rng.standard_normal((n, 11, 256)) * widths[:, None]))**2 / v[:, None]).sum(axis=1) for _ in range(KEYS))
    return np.sum([[passes(g, omega, round(s * x["B"] * 1e4)).all() for s in scale] for g in gamma], axis=0)


def bound(n, x, lower=0.0):
    """2^72 (Z - 1), at the worst count of honest signers."""
    b, level, lm = x["B"], x["level"] - lower, Z["log_mgf_real"](Z["GRID"], x["B"])
    mean = lambda h: exp(Z["log_mx"](np.array([1 + 0j]), b, n, h, Z["MARGIN"], Z["LOW"], Z["HIGH"], Z["BETA"])[0].real)
    return max(Z["QA"] * (Z["e_delta"](b, level, n, h)[0] + exp(Z["far_tails"](b, level, x["chain"], n, h, lm)[0]) + Z["c_sup"] * exp(-level) * mean(h) * h * Z["outside"](b)) for h in range(n - n // 2, n + 1))


print("4. The plain rows: rounds, prepared attempts, pass of the format | deviations, bits of a cell, B, level, chain")
seen = set()
for name, (n, x) in rows.items():
    print(f"   {name}: " + FORM.format(**x))
    if (key := (n, *(x[k] for k in ("first", "second", "bits", "B", "level", "chain")))) in seen:
        continue
    seen.add(key)
    (good, low), z, under = passed(n, x, (1, 0.98), np.random.default_rng(n)), bound(n, x), bound(n, x, 0.05)
    check(f"{good} of {KEYS} keys pass the key check ({good / KEYS:.3f} +- {sqrt(good * (KEYS - good) / KEYS**3):.3f}, where the model aims at 0.98), and 2^72 (Z - 1) is {z:.3f}, at most 0.28",
          good >= 0.96 * KEYS and z <= 0.28)
    check(f"control: {low} pass with B lower by 2%, and a level lower by 0.05 gives {under:.2f}", low < 0.9 * KEYS and under > 0.28)
sys.exit(1 if bad else 0)
