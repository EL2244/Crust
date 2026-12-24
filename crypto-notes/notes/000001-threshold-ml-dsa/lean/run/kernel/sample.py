# sample.py B LIST TABLE CHUNKS OUT: writes the modules W*, in which the kernel checks a table against the list of the system B + 2, and KPassed,
# which states the claim at the file. B is 16, 17, 61 or 109. TABLE holds the committed words, or for B = 16 the words of each instance, and of a call its
# input alone. CHUNKS is the folder of the modules of bytes.py. A wrong value fails its test in the kernel. ../aggregate-kernel.sh says what a reader trusts.
import glob, re, sys
from data import LAYS
B = int(sys.argv[1]); lst, table, chunks, out = sys.argv[2:6]; _, _, _, BANKS, _, MI, SL, _ = LAYS[B]
# The module with the last lemma, its namespace, the statement with its length, the count of equal messages, and the claim.
JOIN, NS, ST, LEN, EQUAL, CLAIM = {16: ("Honest.Proof.Kernel.Join", "Honest.Kernel", "Honest.Sample.words", 227, 66, "Sample"),
    17: ("RingForm.Proof.Sample", "RingForm.Sample", "RingForm.Sample.words", 223, 18, "RingSample"),
    61: ("High.Proof.Shown", "High.Sample", "High.Sample.words", 2307, 0, "HighSample"),
    109: ("Unregistered.Proof.Shown", "Unregistered.Sample", "Unregistered.Sample.statement", 239, 0, "UnregisteredSample")}[B]
HEAD = "set_option Elab.async false\nset_option maxRecDepth 100000\n\nnamespace Aggregate.Honest.Kernel.T\nopen Aggregate.Iop.Fidelity.Kernel\n\n"
TAIL = "\nend Aggregate.Honest.Kernel.T\n"
def put(name, imports, what, body):
    open(f"{out}/W{name}.lean", "w").write("".join(f"import {i}\n" for i in imports) +
        f"\n/-! {what}, written by sample.py. -/\n\n" + HEAD + body + TAIL)

def read(path):
    b = open(path, 'rb').read(); n = []; cur = sh = 0
    for x in b[4:]:
        if x < 128: n.append(cur + (x << sh)); cur = sh = 0
        else: cur += (x - 128) << sh; sh += 7
    it = iter(n); t = lambda k: [next(it) for _ in range(k)]
    st = t(3); dims = [t(3) for _ in range(2 ** st[2])]
    vals = [1] + [sum(l << (64 * j) for j, l in enumerate(t(4))) for _ in range(t(1)[0])]
    tpls = []
    for _ in range(t(1)[0]):
        rb, k = t(2); tpls.append((rb, [t(2) for _ in range(k)]))
    return st, vals, tpls, [t(8) for _ in range(t(1)[0])]

# The field of 2^256 elements on packed numbers.
MS = [sum(1 << i for i in range(k, 1020, 6)) for k in range(6)]
def cl(a, b):
    A = [a & m for m in MS]; B = [b & m for m in MS]; r = 0
    for k in range(6):
        s = 0
        for i in range(6): s ^= A[i] * B[(k - i) % 6]
        r ^= s & MS[k]
    return r
W = (1 << 64) - 1
def red(n):
    for _ in range(2):
        h = n >> 64; n = (n & W) ^ h ^ (h << 1) ^ (h << 3) ^ (h << 4)
    return n
def mul(a, b):
    if a == 0 or b == 0: return 0
    if a == 1: return b
    if b == 1: return a
    wide = lambda n: sum(((n >> 64 * i) & W) << 128 * i for i in range(4))
    z = cl(wide(a), wide(b)); c = [(z >> 128 * i) & ((1 << 128) - 1) for i in range(7)]
    x1 = lambda h: h ^ (h << 1)
    c6 = c[6]; c5 = c[5] ^ c6; c4 = c[4] ^ c5
    return red(c[0] ^ c4) | red(c[1] ^ c5 ^ x1(c4)) << 64 | red(c[2] ^ c6 ^ x1(c5)) << 128 | red(c[3] ^ c4 ^ x1(c6)) << 192

# The table, by columns. The file holds the words of each instance, and of a call its input alone.
raw = open(table, 'rb').read(); cols = []; at = 0
if B != 16: cols = [int.from_bytes(raw[i:i + 512], 'little') for i in range(0, len(raw), 512)]
while B == 16 and at < len(raw):
    w = 24 if len(cols) < 64 * BANKS else 64
    bank = [int.from_bytes(b"".join(raw[at + 8 * (w * u + c):at + 8 * (w * u + c) + 8] for u in range(64)), 'little') for c in range(w)]
    at += 512 * w
    if w == 24:
        ones = sum(1 << 64 * u for u in range(64)); full = ones * W
        rot = lambda x, r: (x << r) & ones * (W >> r << r) | (x >> 64 - r) & ones * ((1 << r) - 1)
        a = bank[:16] + [0] + bank[16:]
        for i, rc in enumerate([0x8000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
                                0x800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]):
            c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
            off = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
            t = [rot(a[l] ^ c[(l + 4) % 5] ^ rot(c[(l + 1) % 5], 1), off[l]) for l in range(25)]
            b = [t[(l % 5 + 3 * (l // 5)) % 5 + 5 * (l % 5)] for l in range(25)]
            a = [b[l] ^ (b[l - l % 5 + (l + 1) % 5] ^ full) & b[l - l % 5 + (l + 2) % 5] for l in range(25)]
            a[0] ^= ones * rc
            if i == 5: bank += a
        bank += a[:7] + a[17:]
    cols += bank
n = len(cols)
def tree(r, d, leaf, stop):
    if d == stop or r + (1 << d) >= n: return leaf(r, d)
    return f"(.n {tree(r, d + 1, leaf, stop)} {tree(r + (1 << d), d + 1, leaf, stop)})"
PARTS = 5
for r in range(1 << PARTS):
    body = ""
    def low(q, d):
        global body
        body += f"def c{q} : NT := {tree(q, d, lambda i, _: f'(.l {cols[i]:#x})', 99)}\n"
        return f"c{q}"
    top = tree(r, PARTS, low, 10)
    put(f"x{r}", ["Aggregate.Kernel.Proof.RowsDefs"], "Columns of the table", body + f"def part{r} : NT := {top}\n")
(MU, M, _), vals, tpls, terms = read(lst)
first = 64 * n - (1 << SL); words = [cols[64 * (y >> 12) + (y & 63)] >> 64 * (y >> 6 & 63) & W for y in range(first, 64 * n)]
nv = MU + M + 6
el = lambda i: sum(words[32 + 4 * i + l] << 64 * l for l in range(4))
P = [el(nv - 1 - k) for k in range(nv)]
put("Table", ["Aggregate.Honest.Proof.Kernel.Defs"] + [f"Wx{r}" for r in range(1 << PARTS)], "The table, the statement and the point",
    f"def tab : Tab := ⟨{tree(0, 0, lambda r, _: f'part{r}', PARTS)}, {n}⟩\n"
    f"def st : List UInt64 := [{', '.join(map(hex, words[:LEN]))}]\n"
    f"def point : Nat := {sum(p << 256 * k for k, p in enumerate(P)):#x}\n")

# Blocks of rows, by the count of entries.
load = [40] * (1 << MI)
for ty, tp, r0, sr, c0, sc, ln, co in terms:
    if ty == 0:
        for i in range(ln): load[r0 + sr * i] += len(tpls[tp][1])
cuts = [0]; s = 0
for R, x in enumerate(load):
    s += x
    if s > 12000 or R + 1 == len(load): cuts.append(R + 1); s = 0
runs = list(zip(cuts, cuts[1:])); PER = 4; mods = []
for k in range(0, len(runs), PER):
    put(f"R{k // PER}", ["WTable", f"KD{B}"], "Blocks of rows", "".join(
        f"theorem r{a} : allK (blockK MD{B}.dat tab) {b - a} {a} = true := by decide +kernel\n" for a, b in runs[k:k + PER]))
    mods.append(f"WR{k // PER}")
banks = range(0, BANKS, 17)
for k in banks:
    put(f"B{k}", ["WTable"], "Banks of calls", f"theorem b{k} : allK (bankK tab) {min(17, BANKS - k)} {k} = true := by decide +kernel\n")
    mods.append(f"WB{k}")

# The accumulated claim.
memo = {}
def eq(o, m, i):
    if (o, m, i) not in memo:
        r = 1
        for b in range(m): r = mul(r, P[o + b] if i >> b & 1 else 1 ^ P[o + b])
        memo[o, m, i] = r
    return memo[o, m, i]
wide = lambda o, m, i: mul(eq(o, 7, i % 128), eq(o + 7, m - 7, i >> 7))
tv = {}
def value(t):
    ty, tp, r0, sr, c0, sc, ln, co = t
    w = eq(MU + M + 2, 4, ty)
    if w == 0: return 0
    rb, es = tpls[tp]
    if tp not in tv:
        s = 0
        for p, v in es: s ^= mul(mul(vals[v], mul(eq(MU + M, 2, p >> 12), eq(MU, rb, p >> 6 & 63))), eq(0, 6, p & 63))
        tv[tp] = s
    s = 0
    for i in range(ln): s ^= mul(wide(MU + rb, M - rb, r0 + sr * i), wide(6, MU - 6, c0 + sc * i))
    return mul(mul(mul(w, vals[co]), tv[tp]), s)
seen = []
for f in glob.glob(f"{chunks}/KB{B}P*.lean"):
    for k, b, name, a in re.findall(r"runK \(termStep aux \(sides \d+\) (\d+)\) (\d+) \d+ (m\d+_\d+) (\d+) ", open(f).read()):
        seen.append((int(a), int(b), int(k), name, f.split("/")[-1][:-5]))
seen.sort(); acc = 0; by = {}; groups = [[]]
for a, b, k, name, mod in seen:
    before = acc
    for t in terms[a:b]: acc ^= value(t)
    line = f"theorem t{name} : runK (termStep MB{B}.aux point {MU} {M}) {acc:#x} 0 MB{B}.{name} {before:#x} 0 = true := by decide +kernel\n"
    if k >= 8 and b - a > 100: groups.append([])
    groups[-1].append((mod, line)); by.setdefault(k, []).append(name)
for g, ls in enumerate(groups):
    put(f"C{g}", ["WTable"] + sorted({m for m, _ in ls}), "Terms of the accumulated claim", "".join(l for _, l in ls))
    mods.append(f"WC{g}")
def nest(l, f): return l[0] if len(l) == 1 else f"({f} {l[0]} {nest(l[1:], f)})"
messages = f"(messagesK point {MU} {M} {EQUAL} ((Value.wordsOf {ST[:-5]}message).map (·.toNat)))" if EQUAL else "0"
last = lambda t, p, v: f"last st {1 << MI} {BANKS} {MU} {M} {messages.replace('point', p)} MD{B}.dat {t} MB{B}.aux {p} {v}"
put("S", ["Aggregate." + JOIN, "WTable"], "The statement", f"theorem stated : {ST} = st := by decide +kernel\n")
put("All", ["Aggregate.Honest.Proof.Kernel.Met", "WS", f"KB{B}"] + mods, "The join",
    f"theorem blocks : Upto (blockK MD{B}.dat tab) 0 {1 << MI} := " + nest([f"(upto r{a})" for a, _ in runs], "Upto.trans") + "\n"
    f"theorem banks : Upto (bankK tab) 0 {BANKS} := " + nest([f"(upto b{k})" for k in banks], "Upto.trans") + "\n"
    f"theorem terms : Sums (termStep MB{B}.aux point {MU} {M}) MB{B}.src.segs 0 {acc:#x} :=\n  " +
    nest([f"{nest([f'(run_of t{x})' for x in by[k]], 'Run.append')}" for k in range(16)] + ["Sums.nil"], "Sums.cons") + "\n"
    f"theorem small : {last('tab', 'point', hex(acc))} = true := by decide +kernel\n"
    f"theorem witnessed : {NS}.Shown MB{B}.file :=\n  {NS}.shown MD{B}.lay.2 (stated ▸ met MB{B}.tested MD{B}.ok blocks banks terms "
    f"{'(equal_messages (by decide) (by decide) (by decide) _)' if EQUAL else 'no_messages'} small)\n")
open(f"{out}/KPassed.lean", "w").write(f"import Aggregate.Kernel.Statement.Sample\nimport KF{B}L\nimport WAll\n\n/-! The claim at the file, written by sample.py. -/\n\n"
    f"namespace Aggregate.Iop.Fidelity.Kernel\n\ntheorem dumped : Disk.dump.Passes{CLAIM} :=\n"
    f"  (congrArg {NS}.Shown MF{B}.list).mp Honest.Kernel.T.witnessed\n\nend Aggregate.Iop.Fidelity.Kernel\n")
# Planted faults, which the same tests refuse.
def reads(R):  # the words that block R reads, each with the kinds of rows that read it
    seen = {}
    for ty, tp, r0, sr, c0, sc, ln, co in terms:
        for i in range(ln) if ty == 0 else []:
            if r0 + sr * i == R:
                for q, v in tpls[tp][1]: seen.setdefault(64 * (c0 + sc * i) + (q & 63), set()).add((q >> 12, (q >> 6 & 63) < 16))
    return seen
def use(sel, low):  # a block and a word that rows of this kind alone read there
    for R in sorted({t[2] for t in terms if t[0] == 0 and t[4] >= 64 * (BANKS + 1) and any(q >> 12 == sel and ((q >> 6 & 63) < 16) == low for q, v in tpls[t[1]][1])}):
        for y, kinds in reads(R).items():
            if kinds == {(sel, low)} and y >= 4096 * (BANKS + 1): return R, y
bad = lambda y: f"(flip {64 * (y >> 12) + (y & 63)} {1 << 64 * (y >> 6 & 63):#x})"
a, b, k, name, mod = seen[-4]
faults = [f"blockK MD{B}.dat {bad(y)} {R}" for R, y in (use(2, True), use(0, True), use(2, False), use(0, False), use(3, True), use(3, False))] + \
    [f"bankK {bad(64 * 200 + c)} 3" for c in (3, 20, 30, 50, 60)] + \
    [last(bad(64 * 64 * BANKS + 16), "point", hex(acc)), last(bad(first + 40), "point", hex(acc)), last(bad(64 * n - 1), "point", hex(acc)),
     last("tab", "point", hex(acc ^ 1)), last("tab", "(point ^^^ 2 ^ 300)", hex(acc)),
     f"runK (termStep MB{B}.aux point {MU} {M}) 0 0 MB{B}.{name} 0 0"]
put("Faults", ["WAll"], "Planted faults",
    "def turn (x : Nat) : NT → Nat → NT\n  | .l v, _ => .l (v ^^^ x)\n"
    "  | .n a b, i => if i % 2 = 0 then .n (turn x a (i / 2)) b else .n a (turn x b (i / 2))\n"
    "def flip (i x : Nat) : Tab := ⟨turn x tab.cols i, tab.n⟩\n" +
    "".join(f"theorem f{i} : {f} = false := by decide +kernel\n" for i, f in enumerate(faults)))
print(len(faults), "faults,", len(runs), "runs of rows,", len(mods), "modules, sum", hex(acc), "left", hex(acc ^ el(nv)))
