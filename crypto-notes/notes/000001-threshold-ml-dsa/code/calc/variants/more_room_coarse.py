"""Numbers for a lone signer on coarser centres, and constants that move with the rows.

Run:  python3 more_room_coarse.py

Part 1 signs with the standard's uniform nonce and keeps the low bits of w hidden. It hashes the nearest of a few centres of the
format's grid, and tests that w - c s2 lies more than 196 inside the same coarse cell. Controls: the format's own fine cells, and
centres that lie beyond the reach of a hint. Part 2 prints losses that grow with the count of attempts or as tests loosen.
"""
import sys
from importlib.util import module_from_spec, spec_from_file_location
from math import exp, log, log2, sqrt
from pathlib import Path

import numpy as np

import _fips204 as F
import _room as R
import _room_verify as V

Q, rng, failed = F.Q, np.random.default_rng(2), []


def check(name, holds):
    print("ok  " if holds else "FAIL", name, flush=True)
    if not holds:
        failed.append(name)


def run(f, cells, tries=300):
    """Shares of attempts that pass the test on low bits and that sign, and whether all signatures verify."""
    index = np.array([round(i * f.m / cells) for i in range(cells + 1)])
    edges = (index[:-1] + index[1:]) * f.alpha // 2  # cell i + 1 starts above edges[i]
    place = lambda x: np.searchsorted(edges, x % Q)
    rho = rng.bytes(32)
    A, s1, s2 = F.expand_a(rho), rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256))
    t = (F.intt(F.mat(A, F.ntt(s1))) + s2) % Q
    pk, t1 = V.key_bytes(rho, t, f), V.split_key(t, f.d)[0]
    y = rng.integers(-f.bz - 196, f.bz + 197, (tries, 5, 256))
    w = F.intt(F.mat(A, F.ntt(y)))
    low = signed = 0
    good = True
    for i in range(tries):
        msg = b"m%d" % i
        w1 = index[place(w[i])] % f.m
        ct = V.challenge(V.message_rep(pk, msg, 7), w1, f)
        c = F.ntt(F.sample_in_ball(ct))
        z, r = y[i] + F.centre(F.intt(c * F.ntt(s1) % Q)), w[i] - F.intt(c * F.ntt(s2) % Q)
        inside = bool((index[place(r - 196)] % f.m == index[place(r + 196)] % f.m).all())  # reads only A z - c t
        low += inside
        if inside and np.abs(z).max() <= f.bz:
            h = V.make_hint(w1, F.intt((F.mat(A, F.ntt(z)) - c * F.ntt(t1 << f.d)) % Q), f)
            if h.max() < f.L:
                signed += 1
                good &= bool((index[place(r)] % f.m == w1).all()) and V.verify(pk, msg, V.sig_bytes(ct, z, h, f), f, 7)
    return low / tries, signed / tries, good


print("Part 1: a lone signer with hidden low bits, 300 attempts (the standard signs with chance 0.196)")
for f, cells in ((R.F2, 16), (R.F2, 11), (R.F3, 8), (R.F5, 8)):
    low, signed, good = run(f, cells)
    a, b = (1 - cells * 392 / Q) ** 1536, (1 - 196 / (f.bz + 196.5)) ** 1280
    check(f"{f.name}, {cells} centres: low bits {low:.2f} (model {a:.2f}), signs {signed:.2f} (model {a * b:.2f}), and all verify",
          good and abs(low - a) < 0.08 and abs(signed - a * b) < 0.08)
low, signed, _ = run(R.F2, 64, 200)
check(f"control: on all 64 cells it signs with {signed:.2f}", signed < 0.04)
low, signed, _ = run(R.F3, 4, 100)
check(f"control: 4 centres pass the test with {low:.2f}, lie out of reach, and sign with {signed:.2f}", low > 0.6 and signed == 0)

print("Part 2: the samplers' term of Rime's Lemma 4 at 2^64 sessions of twice the mean count, in bits")
term = lambda k, t: ((2 ** 64 * k * t + 1) * (2816 * 2 ** -92.43 + 2 ** -118.1) + 2 ** 64 * k * t * (t - 1) / 2 * 1280 * 2 ** -105.1) / log(2)
for name, t, counts in (("17 of 17 (steps 1, 2, 5)", 17, (1310, 248, 58)), ("25 of 25 (two bits, three bits, 3b, 5)", 25, (31700, 17500, 4420, 1230)),
                        ("estimates, 17 of 25 (steps 1, 2, 3b, 5)", 17, (192000, 13300, 3800, 1110))):
    print(f"  {name}: " + ", ".join(f"{term(2 * n, t):.2g}" for n in counts))
check("control: the printed row at 5 of 5 keeps it under 0.01 nat, and 100 times its attempts do not", term(244, 5) * log(2) < 0.01 < term(24400, 5) * log(2))
print("The released notion under matched tests, bits on SelfTargetMSIS, ramp and all-live at steps 1, 2 and 5: "
      + ", ".join(f"{-log2(1 - exp(-4.94 * b - b * b / 2)):.1f}" for b in (0.0223, 0.0170, 0.0141, 0.0217, 0.0175, 0.0132)))
spec = spec_from_file_location("coresvp", Path(__file__).parent.parent / "margins" / "_coresvp.py")
core = module_from_spec(spec)
spec.loader.exec_module(core)
flat = lambda n: sqrt((n * n - 1) / 12)
print("Block size of a shift on 81 and 36 consecutive values:", core.primal(1280, log2(Q), [(flat(81), 1280), (flat(36), 1536)])[0],
      "; room that it needs:", 49 * 40, "and", 49 * 18, "against", 724481 - 722520, "and", 724481 - R.F3.zeta)
print("failed:", failed or "none")
sys.exit(1 if failed else 0)
