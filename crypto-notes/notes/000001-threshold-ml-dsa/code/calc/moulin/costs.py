#!/usr/bin/env python3
"""Bytes and rounds of unaided Moulin, counted field by field from specs/moulin-unaided.md and specs/moulin-unaided-engine.md.

Run: python3 costs.py
Each pair is what one party sends and receives, with no transport framing. Failed runs and attempts are repeated and
counted, but for the lines on a batch, which give one run. All parties are honest. MB is 10^6 bytes.
"""
import json
from math import comb, erfc, sqrt
from pathlib import Path

from _moulin import ATTEMPTS, KEY_PASS, P, VOID, chain_variance
from counts import KEY_OPENINGS, NONCE_SIGNS, RESHARE_OPENINGS, SIGNS, WIDE_KEY_OPENINGS, batch_openings
from engine_layouts import EXPECTED, OPENED, own_checks

N, TAG, KEM, NONCE, DEALT = 16384, 32, 1568, 64, 36197
HASHED = dict(toss=128, check=81, opening=64, start=1)          # hash commitments, and round 0
CELLS = ((2, 3), (3, 5), (7, 10), (17, 25), (67, 100), (128, 128))
SIZES = range(4, 33, 4)
size = lambda count, bits: (count * bits + 7) // 8
add = lambda *xs: tuple(map(sum, zip(*xs)))
summed = lambda count: (5.5 * count, 5.5 * count)
listed = lambda t, x: (x, t * x)
handed = lambda t, x: ((t - 1) * x, (t - 1) * x)
echo = lambda t, x: (x + TAG * (t - 1), t * x + TAG * (t - 1))


def engine(t, layout, opened, cell=114):
    """The engine's five messages: upload, joint key, products, first moves and responses (Table 8)."""
    ciphertexts, pairs = EXPECTED[layout][:2]
    extra, bits = (t - 1).bit_length(), 40 + (15 * t).bit_length()
    sums = ciphertexts * size(N, cell) + 483328 + 278528 + 139264 + 45696 + 110208
    rest = 170752 + 278528 + 139264 + 45696
    return (add(listed(t, 52224), (sums, sums)), (size(N, 77), size(N, 77 + extra)),
            (size(pairs * N, bits) + 3584, size(opened, 44) + (pairs * N - opened) * 5.5 / t + 3584 + 96 * extra),
            add(listed(t, 52224), (rest + size(N, 71), rest + size(N, 71 + extra))),
            add(listed(t, size(6144, 14)), (size(N, 14), size(N, 14 + extra))))


def final_check(t, c, first, response):
    return add(echo(t, c["opening"]), first, echo(t, c["opening"]), response, echo(t, 0))


def mac_check(t, c):
    return add(echo(t, c["check"]), echo(t, c["opening"]))


def batch_run(t, k, c, cell=114):
    up, key, products, first, response = engine(t, k, SIGNS * k, cell)
    return add(listed(t, NONCE + 3 * c["toss"]), up, echo(t, c["opening"]), key, products, summed(batch_openings(k, 1 - VOID)),
               final_check(t, c, first, response), summed(5895 + 768 * k * (1 - VOID)), mac_check(t, c))


def key_run(n, c, wide):
    layout = "lopsided key" if wide else "key"
    up, key, products, first, response = engine(n, layout, OPENED[layout])
    return add(listed(n, NONCE + 4 * c["toss"]), up, handed(n, KEM), echo(n, c["opening"]), key, handed(n, DEALT),
               echo(n, c["opening"]), products, listed(n, 33), summed(WIDE_KEY_OPENINGS if wide else KEY_OPENINGS),
               final_check(n, c, first, response), summed(1301), summed(12), mac_check(n, c),
               summed(1560), listed(n, 61), mac_check(n, c), echo(n, 0))


def reshare_run(t, n, c):
    """Sent and received by an old party, then by a new one. New parties get a 64-byte hash with each reply."""
    up, key, products, first, response = engine(t, "reshare", 0)
    everyone, load, o = t + n, 5.5 * (5895 + 1301), c["opening"]
    old = add(up, key, products, summed(RESHARE_OPENINGS), echo(t, o), first, echo(t, o), response, mac_check(t, c), mac_check(t, c),
              (NONCE + 3 * c["toss"] + n * KEM, everyone * NONCE + (n + 3 * t) * c["toss"] + n * KEM),
              (o + TAG * (everyone - 1) + n * DEALT, t * o + TAG * (everyone - 1)), (0, n * o + TAG * n + 33 * n),
              (TAG * (t - 1), TAG * (everyone - 1)), (load, load), summed(12), (TAG * n + 116, 116), (0, 61 * n), (TAG * n + 64, 0))
    new = add((NONCE + c["toss"] + (everyone - 1) * KEM, everyone * NONCE + n * c["toss"] + (everyone - 1) * KEM),
              (TAG * (everyone - 1), t * o + TAG * (everyone - 1) + t * DEALT), (o + TAG * (everyone - 1), n * o + TAG * (n - 1)),
              (33, 33 * (n + 1)), (TAG * t, 0), (0, load + 66 + TAG * t + 116), (61, 61 * n), (0, (TAG + 64) * t),
              (TAG * (n - 1), TAG * (n - 1)), (0, 64 * (19 + c["start"])))
    return old, new


def no_wrap(dealers):
    return (1 - erfc(P / 2 / sqrt(2 * dealers * chain_variance(13)))) ** 1301


online = lambda m: (m * (4224 + 7040) + size(m, 44) + size(3 * m, 44), m * 4224 + size(m, 44) + size(3 * m, 44))
kept = lambda k: {j: comb(k, j) * (1 - VOID) ** j * VOID ** (k - j) for j in range(k + 1)}


def first_signature(batch, k, p):
    """New batches of k attempts, all in one request, until one signs."""
    ok = 1 - sum(x * (1 - p) ** j for j, x in kept(k).items())
    sent, received = (sum(x * online(j)[i] for j, x in kept(k).items()) for i in (0, 1))
    return (batch[0] + sent) / ok, (batch[1] + received) / ok, batch[2], (4 + batch[2]) / ok - batch[2]


def later_signature(batch, k, m, p):
    ok = 1 - (1 - p) ** m
    share = m / ok / (k * (1 - VOID))
    return batch[0] * share + online(m)[0] / ok, batch[1] * share + online(m)[1] / ok, batch[2] * share, 4 / ok


def short_lived(batches, signatures, p):
    """Bytes sent for a signature if the signer set ends after so many, with the best size for each batch."""
    best = [0.0]
    for need in range(1, signatures + 1):
        options = []
        for k in SIZES:
            made = [sum(x * comb(j, i) * p**i * (1 - p) ** (j - i) for j, x in kept(k).items()) for i in range(need)]
            options.append((batches[k][0] + sum(made[i] * best[need - i] for i in range(1, need))) / (1 - made[0]))
        best.append(min(options))
    return best[-1] / signatures + online(1)[0] / p


def cell(t, n, name, c, cell_bits=114):
    wide, p = name.startswith("wide"), 1 / (ATTEMPTS[name, t] * (1 - VOID))
    test, fits = KEY_PASS[name if wide else "standard"]
    passes = (1 - own_checks(n)) * test * fits * no_wrap(n)
    repeat = 1 - own_checks(t)
    batches = {k: (*[x / repeat for x in batch_run(t, k, c, cell_bits)], (19 + c["start"]) / repeat) for k in SIZES}
    old, new = reshare_run(t, n, c)
    return dict(key=(*[x / passes for x in key_run(n, c, wide)], (30 + c["start"]) / passes), passes=passes,
                first=first_signature(batches[4], 4, p), one=later_signature(batches[32], 32, 1, p),
                two=later_signature(batches[32], 32, 2, p), online=online(1)[0] / p, small=later_signature(batches[4], 4, 1, p),
                old=[x / repeat / no_wrap(t) for x in old], new=[x / repeat / no_wrap(t) for x in new],
                short=[short_lived(batches, s, p) for s in (1, 3, 6, 12)], runs={k: batch_run(t, k, c, cell_bits) for k in (4, 32)})


mb = lambda x: " / ".join(f"{v / 1e6:.{2 if v < 9.995e6 else 1}f}" if v > 1e6 else f"{v / 1e6:.3f}" for v in x[:2])


def show(t, n, name, c):
    r = cell(t, n, name, c)
    print(f"{t} of {n}, set {name}, {ATTEMPTS[name, t]:.2f} attempts a signature")
    print(f"  key generation {mb(r['key'])} MB, {r['key'][2]:.1f} rounds, a run passes with {r['passes']:.3f}")
    print(f"  batch of 4 {mb(r['runs'][4])}; batch of 32 {mb(r['runs'][32])}, or {r['runs'][32][0] / 32e6:.2f} MB an attempt")
    for label, key in (("first signature", "first"), ("later, one attempt a request", "one"), ("later, two a request", "two"),
                       ("later, batches of 4", "small")):
        print(f"  {label} {mb(r[key])} MB, {r[key][2]:.1f} + {r[key][3]:.1f} rounds")
    print(f"  sent online {r['online'] / 1e3:.1f} kB; resharing, old party {mb(r['old'])}, new party {mb(r['new'])}")
    print("  the set ends after 1, 3, 6, 12 signatures:", ", ".join(f"{x / 1e6:.1f}" for x in r["short"]), "MB each")
    return r


if __name__ == "__main__":
    rows = [json.loads(line) for line in (Path(__file__).resolve().parents[3] / "benchmarks/rows/moulin-unaided.jsonl").read_text().splitlines()]
    rows = [r for r in rows if r["setting"].get("key") in ("standard", "lopsided") and "products" not in r["setting"]]
    keys = [r["low"] - key_run(r["setting"]["n"], HASHED, r["setting"]["key"] == "lopsided")[0] for r in rows if r["what"] == "bytes-keygen"]
    over = lambda bits: [r["low"] - batch_run(r["setting"]["t"], r["setting"]["batch"], HASHED, bits)[0] for r in rows if r["what"] == "bytes-first"]
    assert keys and all(abs(x) < 10 for x in keys) and all(0 < x < 6 * online(1)[0] for x in over(114))
    assert all(x < 0 for x in over(115)), "plant: one more bit a slot"
    print("control: in the rows of the crate, the shortest key generation of each setting sends the count to within 10 bytes, "
          "and the shortest first signature the count of its batch and under six attempts online")
    share = size(5895, 44) + size(1280, 23) + size(1536, 23) + 25 * KEM + 24 * 32
    beside = 64 + 2 * 64 + 8 + 99 + (64 + 8 + 64 + 3309) + 8 + 64      # seed, hashes, order number and mark; a key file; the highest number
    assert abs((share + beside) / 84746 - 1) < 0.01 < abs(share / 84746 - 1)
    print("one attempt online:", online(1)[0], "bytes sent; stored share at 25 parties about", share, "bytes, and with its records and a key file",
          share + beside, "(measured 84746)")
    standard = {t: show(t, n, "small" if t <= 40 else "large", HASHED) for t, n in CELLS}
    print("the lopsided key")
    for t, n in ((3, 5), (17, 25), (67, 100), (128, 128)):
        r = show(t, n, "wide 32" if t <= 32 else "wide 128", HASHED)
        print(f"  it saves {100 * (1 - r['one'][0] / standard[t]['one'][0]):.0f}% of a later signature")
    print("narrower dithers")
    for t, n, name in ((17, 25, "narrow small"), (67, 100, "narrow small"), (128, 128, "narrow large")):
        r = cell(t, n, name, HASHED)
        print(f"  {t} of {n}: later {r['one'][0] / 1e6:.2f} MB, {100 * (1 - r['one'][0] / standard[t]['one'][0]):.0f}% less")
    run, bits = standard[17]["runs"][32][0], 114 + 48
    fixed = add(*engine(17, 32, 0))[0] - 167 * size(N, 114) - size(176 * N, 48)
    print(f"a batch of 32 at 17 parties: ciphertexts {167 * size(N, 114) / 1e6:.1f} MB, products {size(176 * N, 48) / 1e6:.1f}, "
          f"openings {5.5 * batch_openings(32) / 1e6:.1f}, fixed fields of the engine {fixed / 1e6:.1f}")
    print(f"a sign takes {bits} bits or {bits / 8:.0f} bytes; signs of the nonce make {100 * 32 * NONCE_SIGNS * bits / 8 / run:.0f}% of the batch, "
          f"and the online phase {100 * standard[17]['online'] / standard[17]['one'][0]:.1f}% of a later signature")
