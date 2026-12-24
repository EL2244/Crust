"""Costs per design point. c = BLAKE3 compressions in-circuit. 2-in-2-out, typed slots: 2 entries, 2 leaves per tx."""

from math import log2, ceil, log
from schedule import Schedule
import re

# keys per core-second
RATE = 1e6 * float(re.search(r"184-bit.* ([\d.]+) M keys/s", open("native/tile_build.out").read())[1])
E, BT = 4096, 75
YR = 365.25 * 86400 / (E * BT)
FM = {"184-bit keys": (3, 23), "256-bit keys": (2, 32)}  # gaps per leaf, bytes per key
dep = lambda n, a: max(0, ceil(log(max(n, 1), a) - 1e-9))


def parts(tps, fm):
    g, kb = FM[fm]
    a, nb = 3, 32
    N = 2 * tps * E * BT
    look = lambda L: 1 + dep(N * L / g, a)
    inc = dep(2 * tps * BT, a) + dep(E, a) + dep(2**20, a)
    out = (1 / g) * (1 + 1 / (a - 1))
    return a, kb, nb, N, look, inc, out


def rn(tps, fm, Wi, Ki, m=2, idb=32):
    a, kb, nb, N, look, inc, out = parts(tps, fm)
    S = Schedule(Wi, Ki)
    K = Ki + m
    # labels leave 64 keys a lookup at the higher load
    lb = ceil(sum(round(log2(2 * 50000 * E * BT * x / 64)) for x in S.slot_max()[:Wi]) / 8)
    keys = 8 + K + S.W + 3  # era slots need only the id; inner slots share at most 2 ids; bridge
    cov = K + dep(2**22, a)
    lk = K * look(S.P)
    return dict(
        B=idb + lb,
        K=K,
        H=m * S.P / YR,
        KB=(64 * kb + 2 * (a - 1) * nb * (look(S.P) - 1)) / 1e3,
        c=keys + cov + lk + inc,
        split=(keys, cov, lk, inc),
        # unit tiles are built natively
        bld=2 * (S.avgW() - 1) * ((idb + lb) / 64 + out),
        TB=N * YR * kb * (1 + nb / kb / (a - 1) / 8) / 1e12,
    )


def row(n, r):
    print(
        "| %s | %d | %s | %.2f | %.1f | %d | %d | %.1f | %.2f |"
        % (n, r["B"], r["K"], r["H"], r["KB"], r["c"], 2 * r["c"] + 4, r["bld"], r["TB"])
    )


for tps in (100, 50000):
    for fm in FM:
        a, kb, nb, N, look, inc, out = parts(tps, fm)
        print(
            "### %d TPS, %s (N=2^%.1f per epoch, lookup unit/era %d/%d c, inclusion %d c, builder out %.2f c)"
            % (tps, fm, log2(N), look(1), look(126), inc, out)
        )
        print(
            "| schedule | B per spend slot | K | one-slot years | KB per lookup | c per input | c per 2-in-2-out with pin and trapdoor branch | third-party proved c per tx | kept TB per year |\n|---|---|---|---|---|---|---|---|---|"
        )
        for Wi, Ki in [(2, 14), (3, 7), (4, 5), (5, 4), (7, 3), (14, 2)]:
            row("w0=%d k0=%d" % (Wi, Ki), rn(tps, fm, Wi, Ki))
        r = rn(tps, fm, 4, 5)
        print(
            "split keys/cover/lookups/inclusion (4,5):",
            r["split"],
            "; chained slots on unit tiles, c per year of age: %d ; tile keys alone, TB per year: %.2f"
            % (YR / 7 * r["c"], N * YR * kb / 1e12),
        )
        print(
            "baselines, c per input: static nullifier with exclusion in the clear %d; pair variant on two-epoch tiles, year-old note %d\n"
            % (6 + inc, round(YR / 2) * (look(2) + 2) + inc + 6)
        )
print("### Window (GB): 1 + X + (2G + 3072)/E epochs of 2 entries a tx, of which B + G/E can be bridged")
for tps in (100, 50000):
    n = tps * E * BT
    for idb, G, B, X in ((32, 512, 3, 2), (32, 512, 3, 0), (32, E, 4, 2), (23, 512, 3, 2)):
        ep = 1 + X + (2 * G + 3072) / E
        w = 2 * n * (idb + 16) * ep / 1e9
        print(
            "%d TPS id %d B, G=%d B=%d X=%d: %.2f epochs, peak %.1f, away from era ends %.1f"
            % (tps, idb, G, B, X, ep, w + 2 * n * idb * min(ep, B + G / E) / 1e9, w)
        )
    print(
        "%d TPS at %.1f M keys per core-second: unit tile %.0f core-s, era tile %.2f core-h"
        % (tps, RATE / 1e6, 2 * n / RATE, 252 * n / RATE / 3600)
    )
print("### Tiles fetched by a sync after n epochs, certificates on time")
S = Schedule(4, 5)
for n in (1, round(YR / 12), round(YR), 2 * S.P):
    x = [len(set(S.canon(f + n)) - set(S.canon(f))) for f in range(S.P, 2 * S.P)]
    print("n=%d: mean %.1f, most %d" % (n, sum(x) / S.P, max(x)))
print("### Downloads and storage")
print(
    "label bits:",
    [round(log2(2 * 50000 * E * BT * x / 64)) for x in S.slot_max()[:4]],
    "; cover tree lasts %.0f years at 15 covers an epoch; block roots %.1f MB a year"
    % (3**14 / 15 / YR, 32 * E * YR / 1e6),
)
for tps in (100, 50000):
    nb = 2 * tps * BT
    n = nb * E
    era = n * S.P
    D = dep(era / 3, 3)
    l = int(log2(era / 64))
    kb = 64 * 23 + 128 * D
    print(
        "%d TPS: era 2^%.1f entries, %.2f TB; era tile prefix %d bits, %.0f keys, answer %.1f kB; 16 lookups an epoch: %.0f a year, %.1f MB"
        % (
            tps,
            log2(era),
            48 * era / 1e12,
            l,
            era / 2**l,
            (23 * era / 2**l + 128 * D) / 1e3,
            16 * YR,
            16 * YR * kb / 1e6,
        )
    )
    print(
        "  receipt %.1f kB; leaves of a block %.1f MB, of a year %.2f TB; keys of a unit tile %.1f GB; two epochs at 128 B a tx %.1f GB; certificate depth %d"
        % (
            (40 + 64 * dep(nb, 3)) / 1e3,
            32 * nb / 1e6,
            32 * n * YR / 1e12,
            23 * n / 1e9,
            128 * n / 1e9,
            1 + dep(era / 2**18, 32),
        )
    )
print("### log2 of the work at which a term reaches 1 (sections 4 and 6), and the label bound (section 8)")
lN = log2(182)
nb = log2(7.5e6)
print(
    "certificates: (b) %.1f, (a) %.1f; digests: %.1f, %.1f"
    % ((256 - log2(4 + 127)) / 2, 255 / 3, 128, (256 - log2(3)) / 2)
)
for k in (184, 192, 256):
    print(
        "kappa %d: 2^45 notes %.1f (quantum %.1f); 2^24 blocks %.1f (quantum %.1f); no limit %.1f; attack on an era tile %.1f, on any tile %.1f; headers at 2^d: %.1f + d/2"
        % (
            k,
            k - lN - 45,
            (k - lN - 48) / 2,
            k - lN - 24 - nb,
            (k - lN - 27 - nb) / 2,
            (k - lN) / 2,
            2.5 + k / 2,
            2.5 + (k - lN) / 2,
            (k - lN - nb) / 2,
        )
    )
for tps in (100, 50000):
    print(
        "%d TPS: labels need more than %.1f bits"
        % (tps, sum(log2(2 * tps * E * BT * x / 64) for x in (1, 6, 21, 56)) - 2)
    )
print(
    "### Secrets and witness indistinguishability (sections 7 and 10), and wallet proofs that are not aggregated (section 9)"
)
tx = 50000 * 10 * 365.25 * 86400
print(
    "ten years at 50000 TPS: 2^%.1f transactions, 2^%.1f secrets at five each; 2^46 secrets: quantum %.1f, bits for 2^128 queries %d"
    % (log2(tx), log2(5 * tx), (256 - 46 - 3) / 2, 2 * 128 + 46 + 3)
)
P = [
    (int(m[1].replace(",", "")), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")], int(m[5]), float(m[6]))
    for m in re.finditer(
        r"([\d,]+)/s inputs (\d+) filler (\d+):.* shape ([\d,]+) .* (\d+) bytes, verify ([\d.]+) ms",
        open("circuit/prove.out").read(),
    )
]
# a shape has the words of a salt in place 4, and its first level's depth and number of trees in places 8 and 9
for lgN in (0, 44):
    print(
        "witness indistinguishability, 2^%d attempts, widest shape: 2^%.1f"
        % (lgN, max((1 + lgN + log2(s[9] << s[8]) + 256 - 64 * s[4]) / 2 for _, _, _, s, _, _ in P))
    )
for tps, ins, fill, _, size, ms in P:
    if ins == 2:
        print(
            "%d TPS, two inputs, filler %d: %.2f GB a block, %.3f GB a second, %.1f cores to verify"
            % (tps, fill, size * tps * BT / 1e9, size * tps / 1e9, ms * tps / 1e3)
        )
