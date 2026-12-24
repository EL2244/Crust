"""The parameters and costs of Section H. Times are read from the .out files of the kernels and are
converted to cycles at a nominal 3 GHz. Encrypted gates are priced at a published rate."""
import re, sys
from math import ceil, erfc, floor, lgamma, log, log2, sqrt, e as EULER
from pathlib import Path
from sizes import *
here = Path(__file__).parent
sys.path.insert(0, str(here / "../../shared"))
from lattice_size import lwe_block, core_svp

def timed(name, pattern):
    return [float(x) for x in re.findall(pattern, (here / name).read_text())]
TICK = 3 / timed("client.out", r"counter ([\d.]+)")[0]
cyc = lambda name, pattern, i=0: TICK * timed(name, pattern)[i]
HASH = cyc("client.out", r"W16 blake3 ([\d.]+)")             # a compression, sixteen at once
RAND = cyc("client.out", r"14r (\d+)") / 30720               # a pseudorandom byte
MUL, ADD, FLY = (cyc("wide.out", w + r" ([\d.]+)") for w in ("\nproduct", "\nsum", "butterfly"))
EF, EBITS, FF, BFLY = (cyc("binary.out", w + r" ([\d.]+)") for w in ("F, summed:", "bits, summed:", "in F:", "butterfly"))
proof = lambda kind: [(TICK * 1e6 * float(c), TICK * 1e6 * float(l), TICK * 1e6 * float(p), TICK * 1e6 * float(v), int(b)) for c, l, p, v, b in re.findall(
    kind + r" .*check ([\d.]+) .*layout ([\d.]+) prove ([\d.]+) verify ([\d.]+) \| bytes (\d+)", (here / "client-proofs.out").read_text())]
chain, refuter = proof("chain"), proof("refuter")
T_R, W_BYTES, M6 = chain[0][0], 64 * LINKS, 1e6
print(f"Proving locally: check {T_R / M6:.2f} Mcycles;", "; ".join(f"{p / M6:.0f} Mcycles at {b / 1e3:.0f} kB, verified in {v / M6:.1f}" for _, _, p, v, b in chain))

# ---- encrypted evaluation: AND gates by level, with XOR left as addition ----
SLOTS, GATE = 2 ** 16, 17.6e-6  # Bae, Cheon, Kim and Stehle: 2^16 gates at once, 17.6 microseconds each
class Levels(dict):
    def gate(self, *d):
        x = max(d) + 1; self[x] = self.get(x, 0) + 1; return x
def ripple(L, x, y):
    c, o = 0, []
    for i in range(32):
        o.append(max(x[i], y[i], c)); c = L.gate(x[i], y[i], c) if i < 31 else c
    return o
def prefix(L, x, y):  # Sklansky's adder
    p = [max(a, b) for a, b in zip(x, y)]; G, P = [L.gate(x[i], y[i]) for i in range(31)], p[:31]
    for s in (1, 2, 4, 8, 16):
        for i in range(31):
            if i & s:
                j = (i & -s) - 1
                G[i] = max(G[i], L.gate(P[i], G[j]))
                if i >= 2 * s: P[i] = L.gate(P[i], P[j])
    return [p[0]] + [max(p[i], G[i - 1]) for i in range(1, 32)]
def compression(add):
    L, v, m = Levels(), [[0] * 32 for _ in range(16)], [0] * 32
    def add3(x, y, z):
        if add is ripple: return add(L, add(L, x, z), y)
        return add(L, [max(t) for t in zip(x, y, z)], [0] + [L.gate(x[i], y[i], z[i]) for i in range(31)])
    rot = lambda x, y, r: [max(x[(i + r) % 32], y[(i + r) % 32]) for i in range(32)]
    for _ in range(7):
        for a, b, c, d in [(i, 4 + i, 8 + i, 12 + i) for i in range(4)] + [(i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4) for i in range(4)]:
            for r, s in ((16, 12), (8, 7)):
                v[a] = add3(v[a], v[b], m); v[d] = rot(v[d], v[a], r); v[c] = add(L, v[c], v[d]); v[b] = rot(v[b], v[c], s)
    return L
print("Encrypted evaluation of the seed, 1,000 pad blocks and 500 links")
stage = {}
for add in (ripple, prefix):
    L = compression(add); ands = sum(L.values()); batches = sum(ceil(k * w / SLOTS) for k in (1, 2 * LINKS, LINKS) for w in L.values())
    print(f"  {add.__name__} adders: {ands} ANDs and depth {len(L)} a compression; {(3 * LINKS + 1) * ands / M6:.1f} million ANDs, "
          f"{(3 * LINKS + 1) * ands * GATE:.0f} core-s in full batches; {batches} batches, {batches * SLOTS * GATE:.0f} core-s for one session")
    for k in (1, 2 * LINKS, LINKS): stage[k] = min(stage.get(k, 1e9), sum(ceil(k * w / SLOTS) for w in L.values()))
EVAL = sum(stage.values()) * SLOTS * GATE
find = 8 + 9 + 1 + 1  # OR of 256 differences, prefix OR over the links, first index, one batch to move it under the short key
print(f"  the better adder at each stage: {list(stage.values())} batches, {EVAL:.0f} core-s; with {find} more to find the first bad link, {EVAL + find * SLOTS * GATE:.0f}")
usual = timed("../encrypted-run-proofs/cost_model.out", r"Range checks .* ratio (\d+)")
print(f"  with a proof of evaluation at {min(usual):.0f} to {max(usual):.0f} times the evaluation: {min(usual) * EVAL:.0f} to {max(usual) * EVAL:.0f} core-s")
# Shokri and Tsoutsos, ePrint 2026/1385
print(f"  AES-128 at 54 s on 32 cores for 1,024 blocks, scaled to {W_BYTES // 16} blocks: {54 * 32 * W_BYTES / 16 / 1024:.0f} core-s")

print("Blind refuter, client")
outside = T_R + HASH * (2 * W_BYTES / 64 + 2 * 2 * LINKS) + 2048
print(f"  outside the proof (check, two MAC passes, two pads, decryption): {outside / M6:.2f} Mcycles")
for _, l, p, v, b in refuter:
    print(f"  layout {l / M6:.0f} + proof {p / M6:.0f} = {(outside + l + p) / M6:.0f} Mcycles in all; upload {(W_BYTES + 32 + b) / 1e3:.0f} kB with a proof of {b / 1e3:.0f} kB")
print(f"  left out: the fixed matrices in the circuit's digest, {cyc('client-proofs.out', r'refuter .*fixed_setup ([\d.]+)'):.0f} Mcycles")
leaves = [int(b) << int(a) for a, b in re.findall(r"refuter (?:\d+,){8}(\d+),(\d+),", (here / "client-proofs.out").read_text())]
print("  witness indistinguishability, sqrt(2 N n_0 / 2^256):", "; ".join(f"2^{lg} proofs: " + ", ".join(f"2^{(1 + lg + log2(n0) - 256) / 2:.1f}" for n0 in leaves) for lg in (0, 40)))
print(f"  ciphertext {2049 * 22 / 8e3:.1f} kB; rounding to 22 bits moves the phase by at most {2049 / 2:.0f} of the {2 ** 12} allowed")

# ---- fold-decrypt: the modulus ----
w1, w2sq = weights(); assert irreducible()
cells, b4 = ROWS * COLS, 4 * w1 + 3
print(f"Fold-decrypt: lambda {LAM}, w1 {w1}, w2^2 {w2sq}, beta4 {b4}, M {ROWS}, log2 Mn' {log2(cells):.1f}, log2 eps_P {log2(ROUNDS) - LAM:.1f}")
SPREAD = 218  # a box is this many times its dimension times its beta
def sizing(signs, rule, sets):
    kap, re_ = ceil((128 + log2(sets)) / log2(4 / 3)), 128 + ceil(log2(sets))
    b1 = 5 * SIGMA * sqrt(cells / 4); b3 = 5 * SIGMA * sqrt(cells * w2sq / 4) if signs == "coefficient" else 2.0 ** 24
    B1, B3 = SPREAD * kap * b1, SPREAD * 3 * LAM * b3; Bh = (B3 + b3) / 2; Bh2 = Bh / 8; B4 = 2 * Bh2 - b4
    V = LAM * (Bh + .5) ** 2 + LAM * (Bh2 + .5) ** 2 / 3
    be = sqrt(2 * V * log(2 * sets * re_ * 2.0 ** (128 if rule == 2 else 16))); B2 = 2 * SPREAD * re_ * be
    r2 = ceil(2 * log(6 * LAM * ((LAM if signs == "coefficient" else 1) * COLS + 1) * 2.0 ** 128))
    BZ = 4 * r2 * sqrt(cells) * (sqrt(w2sq) if signs == "coefficient" else w1) * B1
    a0 = (B1 / (B1 + b1)) ** kap * (B3 / (2 * Bh)) ** (3 * LAM) * (B4 / (2 * Bh2)) ** LAM; ae = (B2 / (B2 + 2 * be)) ** re_
    fail = (1 - a0 * ae) ** sets if rule == 2 else 1 - (1 - (1 - a0) ** sets) * ae
    return dict(kap=kap, re=re_, b1=b1, b3=b3, B1=B1, B3=B3, be=be / Bh, B2=B2, r2=r2, BZ=BZ, q=max(BZ + 2 * B2 + B3 + 1, b4 + 2 * B2 + B4), fail=fail)
for signs, rule in (("row", 1), ("coefficient", 1), ("coefficient", 2)):
    a, b = sizing(signs, rule, 1), sizing(signs, rule, 2)
    print(f"  {signs} signs, rule {rule}: kappa {a['kap']}/{b['kap']}, r_e {a['re']}/{b['re']}, r^2 {b['r2']:.0f}, beta_e {b['be']:.0f} B_h, log2 of beta1 {log2(b['b1']):.1f}, beta3 {log2(b['b3']):.1f}, "
          f"B1 {log2(b['B1']):.1f}, B_Z {log2(b['BZ']):.1f}, B3 {log2(b['B3']):.1f}, 2B2 {log2(2 * b['B2']):.1f}, q {log2(b['q']):.1f}; local proofs {a['fail']:.2%}, {b['fail']:.3%}")
S, SETS = sizing("coefficient", 2, 2), 2; kap, QB = S["kap"], ceil(log2(S["q"])); kp = kap + 3 * LAM
tail = kp * erfc(5 / sqrt(2)); fail = S["fail"] + tail
print(f"  priced: {QB}-bit q, noise 2^{log2(SIGMA) - QB:.0f} of q, log2 of (kappa'-1)/q^3 {log2(kp - 1) - 3 * log2(S['q']):.0f}, /q^2 {log2(kp - 1) - 2 * log2(S['q']):.0f}; Gaussian tails add {tail:.3%}")

# ---- the Ligero arguments of Section F ----
def few(n, frac, eps_log):  # least N of Lemma E.5 at q_H = 2^128, as log2
    n0 = floor(n * frac); lb = (lgamma(n + 1) - lgamma(n0 + 1) - lgamma(n - n0 + 1)) / log(2)
    lo, hi = 1, 2 * n + 2 * LAM
    while lo < hi:
        N = (lo + hi) // 2
        lo, hi = (lo, N) if lb + N * (log2(EULER) + 128 + eps_log - log2(N)) <= -LAM else (N + 1, hi)
    return log2(lo)
def queries(l0, n, bits):
    t = 1
    while n < 2 * (l0 + t) - 1 or -t * log2((n // 2 + l0 + t - 1) / n) < bits:
        t += 1
        if 2 * (l0 + t) > n: return None
    return t
paths = lambda n, t: 32 * t * max(1, log2(n / t) + 1)  # digests to open t of n leaves
fft = lambda n, k=None: n * log2(k or n) / 2
def argument_a(s, n, bits):
    l0 = COPIES * s; t = queries(l0, n, bits)
    if not t: return None
    D, n2 = l0 + t, ceil(336 * 31 / s) + ceil(512 / s); n0 = 3 * ceil(336 * 31 / s) + ceil(512 / s); col, poly = 2 * n0 + 66 + 32, 22 * (4 * D - 2)
    size = t * col + paths(n, t) + poly + 64
    weights_ = 2 * ANDS * 11 * EF * 2 + 5 * 336 * 32 * 2  # powers of the challenge, and their sums back through one compression
    sim = weights_ + t * (n0 * s + n0 + n2 + l0) * EF + t * n2 * FF + 33 * fft(n, 2 * D) * BFLY + 3 * t * t * EF + size * RAND + (size / 64) * HASH
    real = weights_ + n0 * (fft(l0) + fft(n) + fft(n, t)) * BFLY + n * (col / 64 + 1) * HASH + n0 * t * 2 * RAND + (s + 1) * n0 * (l0 / 8 * EBITS + t * EF) \
        + 11 * s * (fft(l0) + 2 * fft(3 * l0)) * BFLY + s * 3 * l0 * 11 * EF + 3 * l0 * n2 * (FF + EF) + 33 * 2 * fft(3 * l0) * BFLY
    e0 = log2(343 / 3 * n0 * n * n / (D - 1) + 2 * ANDS * COPIES) - 176
    return dict(l0=l0, n=n, t=t, n0=n0, size=size, sim=sim, real=real, mem=n * col, e0=e0, frac=(n // 2 + D - 1) / n)
def argument_b(l0, n, bits, sets=SETS):
    t = queries(l0, n, bits)
    if not t: return None
    D = l0 + t; per = kap + 3 * LAM + LAM + S["re"] + 2 * LAM - 1
    n0 = ceil((COLS + sets * per + 6) / l0) + sets * ceil(3 * LAM / l0) + 3 * ceil(9 / l0); col = (n0 + 9) * QB / 8 + 32
    size = t * col + paths(n, t) + (4 * D - 2) * 3 * QB / 8 + 6 * QB / 8 + 64; m = 1 << (2 * D - 1).bit_length()
    work = (n0 * fft(l0) + (n0 + 9) * fft(n)) * FLY + n * (col / 64 + 1) * HASH + (n0 * D + 12 * D) * 16 * RAND \
        + 3 * n0 * (fft(l0) + fft(m)) * FLY + 3 * n0 * (D + m) * (MUL + ADD) + 9 * fft(m) * FLY + 3 * (S["re"] * 2 * LAM + 2 * LAM * LAM) * ADD + 9 * (COLS + 2 * kp) * MUL + size / 64 * HASH
    return dict(l0=l0, n=n, t=t, n0=n0, size=size, work=work, vec=COLS + sets * (per + 3 * LAM), frac=(n // 2 + D - 1) / n, e0=log2(343 / 3 * n0 * n * n / (D - 1)) - 3 * log2(S["q"]))
na, nb = 14.0, 9.0
for _ in range(6):  # the two last rounds size each other
    As = [a for s in (8, 16) for k in range(3, 128 // s) if (a := argument_a(s, COPIES * s * k, 128 + nb))]; A = min(As, key=lambda a: a["size"])
    Bs = [b for l0 in (64, 128, 256, 512) for n in (2048, 4096, 8192) if (b := argument_b(l0, n, 128 + na))]
    B = min((b for b in Bs if b["size"] <= 1.1 * min(x["size"] for x in Bs)), key=lambda b: b["work"])
    na, nb = few(A["n"], A["frac"], -128 - nb), few(B["n"], B["frac"], -128 - na)
print(f"  last round: log2 N_A {na:.1f}, log2 N_B {nb:.1f}")
print(f"  Theorem 4 at round errors 2^-128, with q_H = x 2^128: x + 1.5 x^2 is {1 + 1.5} at x = 1, and 1/2 at x = {(sqrt(1 + 3) - 1) / 3:.3f}, or {128 + log2((sqrt(1 + 3) - 1) / 3):.1f} bits")
print(f"  a challenge of {A['t']} integers, each reduced from 16 spare bits: errors grow by at most {(1 + 2 ** -16) ** A['t']:.4f}")
print(f"  A: l0 {A['l0']}, n {A['n']}, {A['n0']} pieces, {A['t']} queries, log2 eps' {A['e0']:.0f}, {A['size'] / 1e3:.0f} kB; simulated {A['sim'] / M6:.0f} Mcycles, real {A['real'] / M6:.0f} Mcycles and {A['mem'] / M6:.0f} MB")
one = argument_b(B["l0"], B["n"], 128 + na, 1)
print(f"  B: l0 {B['l0']}, n {B['n']}, {B['n0']} pieces, {B['t']} queries, log2 eps' {B['e0']:.0f}, {B['size'] / 1e3:.0f} kB, {B['work'] / M6:.0f} Mcycles; the second mask set lengthens the vector by {B['vec'] / one['vec'] - 1:.0%}")
msgs = (SETS * S["re"] + kp + LAM) * QB / 8 + 96; down = 3 * (COLS + 1) * QB / 8; PACK = 20; advice = (COLS + kp) * (QB + PACK) / 8
rest = T_R + HASH * 2 * LINKS + (down + advice) / 64 * HASH + 3 * fft(COLS) * FLY + 3 * COLS * ADD + SETS * (S["re"] * 2 * LAM + 3 * LAM * LAM) * ADD
print(f"  client: check, pad, advice, masks and test {rest / M6:.1f} Mcycles; total {(rest + B['work'] + A['sim'] + fail * A['real']) / M6:.0f} Mcycles on average, {(rest + B['work'] + A['real']) / M6:.0f} at worst")
print(f"  upload {(W_BYTES + msgs + A['size'] + B['size']) / 1e3:.0f} kB (masked values {msgs / 1e3:.0f}); download {down / 1e3:.0f} kB for a', {advice / 1e3:.0f} kB for the advice")
DA, DB = A["l0"] + A["t"], B["l0"] + B["t"]; b_drawn = (B["n0"] + 12) * DB * 16  # as priced above
sim_b, real_b = (x + b_drawn + 32 * B["n"] for x in (A["size"], A["n0"] * A["t"] * 2 + 32 * A["n"] + 22 * (4 * DA - 2)))
print(f"  randomness: {sim_b / M6:.2f} MB with A simulated, {real_b / M6:.2f} MB with A real; counter mode, m^2/2^129 for m blocks: 2^{2 * log2(sim_b / 16) - 129:.1f}, 2^{2 * log2(real_b / 16) - 129:.1f}; "
      f"BLAKE3 at 32 bytes a call adds {(A['size'] + b_drawn) * (HASH / 32 - RAND) / M6:.1f} Mcycles")
elems = B["n0"] * B["t"] + 3 * (4 * DB - 2)
print(f"  B needs {elems} uniform elements: 16 bytes reduced modulo q cost at most 2^{log2(elems) + QB - 2 - 128:.1f}; rejection from {QB}-bit draws takes at most {8 * 2 ** QB / S['q']:.1f} bytes each")
_, _, p, v, b = chain[1]
print(f"  if the wallet proof could serve as A, simulated in its verifier's time: {(rest + B['work'] + v + fail * p) / M6:.0f} Mcycles, {(W_BYTES + msgs + b + B['size']) / 1e3:.0f} kB")

# ---- fold-decrypt: the server ----
N, KMUL = LINKS * (ANDS + 257), 29 * 5 * 6  # GF(2^135) over GF(2^9) over GF(2^3): 2*15-1, 2*3-1 and 6 products
prods = lambda j: (1.5 ** j - 1) * N + 2 * N / 2 ** j * KMUL
j = min(range(1, 10), key=prods); ks = timed("keyswitch.out", r"n=32768 L=4 .*: ([\d.]+)M")[0] * TICK * M6 / 32768
clean = 4 * LAM * N / 2 ** j
prec = [8.53]  # bits of precision after a bootstrap (Bae et al.); a cleaning step takes two levels and sends an error e to about 3 e^2
while prec[-1] < QB - log2(SIGMA): prec.append(2 * prec[-1] - log2(3))
finish = 2 * (len(prec) - 1) * cells
print(f"  cleaning the rows: precision {', '.join(f'{x:.1f}' for x in prec)} bits, so {len(prec) - 1} steps and {finish // cells} gates a bit, at {cells * GATE:.0f} core-s a gate")
print(f"  inner proof: {N / M6:.1f} million constraints, {j} rounds on bits, {prods(j) / M6:.0f} million products; {prods(j) * GATE:.0f} core-s as gates, "
      f"or {prods(j) * ks / 3e9:.0f} as key switches and {clean * GATE:.0f} to clean {clean / M6:.0f} million sums; {finish * GATE:.0f} to finish the rows")
n, t = 8 * COLS, ceil(128 / -log2((9 * COLS // 2 - 1) / (8 * COLS))); t = max(t, ceil(128 / -log2((ceil(7 / 6 * sqrt(n * (COLS - 1))) - 1) / n)))
sums = kap + 3 * LANES * LAM; pack = timed("keyswitch.out", r"n=4096 L=2 .*: ([\d.]+)M")[0] * TICK * M6 * 2
plain = 2 * ROWS * (fft(COLS) + fft(n, COLS)) * FLY + n * 2 * ROWS * QB / 512 * HASH + sums * ROWS / 2 * 2 * COLS * ADD + (kap + 3 * LAM * LANES * LAM) * 2 * COLS * (MUL + ADD) + kp * pack \
    + cells * (kap / 4 + 3 * LAM / 2) * 3 * ADD + cells * (3 * 2 + 9 * 6) * (MUL + ADD) + 3 * ROWS * 2 * fft(2 * COLS) * FLY
print(f"  work in the clear (commitments, fold, advice, Lemma F.3): {plain / 3e9:.0f} core-s")
print(f"  server in all: {EVAL + prods(j) * ks / 3e9 + (clean + finish) * GATE + plain / 3e9:.0f} to {EVAL + (prods(j) + finish) * GATE + plain / 3e9:.0f} core-s")
terms = 6 * LANES + ROUNDS + 2
print(f"  verifier: L' {terms}; {(kap * (ROWS + COLS) + 3 * LAM * (LANES * (OWN + OUT) + 2 * COLS) + ROUNDS * LAM * (1 + 2 * LAM)) / M6:.1f} million signed additions on nonzero weights; "
      f"{t} queries, columns {t * 2 * ROWS * QB / 8e6:.1f} MB, paths {(ROUNDS + 1) * paths(n, t) / M6:.1f} MB, polynomials {3 * COLS * 3 * QB / 8e6:.1f} MB")

print("Primal block sizes and core-SVP bits; one deviation stands for the secret and the noise, the geometric mean of the key's and 3.2")
for name, dim, bits_, sd in (("refuter's short key, binary", 2048, 44, .5), ("rows and advice, ternary", COLS, 106, sqrt(2 / 3)), ("guideline, ternary", 2048, 53, sqrt(2 / 3))):
    b, b4n = (lwe_block(dim, m, 2.0 ** bits_, sqrt(3.2 * sd)) for m in (dim, 4 * dim))
    print(f"  {name}: dimension {dim}, {bits_} bits: block {b}, {core_svp(b):.0f} bits, {core_svp(b, True):.0f} at the quantum rate; block {b4n} with four times the samples")
print(f"Registration: a switching key of 2 * 3 * 2^16 coefficients of 1,598 bits has {2 * 3 * 2 ** 16 * 1598 / 8e6:.0f} MB")
