# registered.py rows FORM WORK: writes WORK/rows and prints the arguments of Digests.lean. FORM is module, ring or table.
# registered.py modules FORM WORK: writes the modules G* into WORK/gen, from WORK/digests. In them the kernel tests the registration of a sample.
# A wrong value fails its test in the kernel. ../aggregate-registered.sh says what a reader trusts.
import hashlib, os, re, struct, sys
mode, form, work = sys.argv[1:4]
tree = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../Aggregate/")
Q = [8380417, 8257537]; GEN = [10, 5]; H = lambda m, n: hashlib.shake_256(m).digest(n)
text = open(tree + "Honest/Statement/ServedData.lean").read() + open(tree + "Unregistered/Statement/SampleData.lean").read()
keys = [int(x, 16).to_bytes(1952, "big") for x in re.findall(r"def key\d : Bytes := hex 1952 (0x[0-9a-f]+)", text)]
sha = lambda label, rest: hashlib.sha512(label.ljust(128, b"\0") + rest).digest()
table = sha(b"aggregate/any-salt", bytes(8))[:56]
words = lambda b: [x & ~31 if i == 5 else x for i, x in enumerate(struct.unpack("<7Q", b))]
N, FIRST, LN, NP, M, DOM, SALT, LABEL = {"module": (3, 144, 8, 44, (168, 94), 886794, words(bytes(range(56))), b"aggregate/matrix"),
    "ring": (4, 128, 8, 44, (160, 86), 362506, words(bytes(range(56))), b"aggregate/ring-pair"),
    "table": (64, 128, 6, 28, (80, 78), 624138, words(table), b"aggregate/any-pair")}[form]

def intt(w, q=Q[0]):
    w = w[:]; m = 256; n = 1
    while n < 256:
        for s in range(0, 256, 2 * n):
            m -= 1; z = -pow(1753, int(f"{m:08b}"[::-1], 2), q)
            for j in range(s, s + n): w[j], w[j + n] = (w[j] + w[j + n]) % q, z * (w[j] - w[j + n]) % q
        n *= 2
    return [8347681 * x % q for x in w]
def key_rows(pk, seated):
    rows = []
    for c in range(30):
        b = hashlib.shake_128(pk[:32] + bytes([c % 5, c // 5])).digest(840)
        rows.append(intt([x for x in (int.from_bytes(b[i:i + 3], "little") & 0x7fffff for i in range(0, 840, 3)) if x < Q[0]][:256]))
    t = int.from_bytes(pk[32:], "little"); tr = H(pk, 64)
    rows += [[-8192 * (t >> 10 * (256 * k + u) & 1023) % Q[0] for u in range(256)] for k in range(6)]
    return rows + [[(tr[u // 2] >> 4 * (u % 2) & 15 if seated else 16) if u < 128 else 0 for u in range(256)]]
PARTS = 38 if form == "module" else 34
def stream(address):  # in whole parts of 256 draws
    return b"".join(sha(LABEL, struct.pack("<II", j, len(address) // 8) + address) for j in range(24 * PARTS))
streams = [stream(table + j.to_bytes(8, "little")) for j in range(16, 64)] if form == "table" else [stream(H(k, 8)) for k in keys[:N]]
def stream_rows(b, h):
    v = [x for x in (int.from_bytes(b[i:i + 6], "little") % 2**46 for i in range(0, 6 * (9656 if form == "module" else 8600), 6)) if x < Q[0] * Q[1]]
    if form == "module": return [[v[256 * c + u] % Q[h] for u in range(256)] for c in range(36)]
    return [[v[4096 * (c // 16) + 16 * u + c % 16] % Q[h] for u in range(256)] for c in range(32)]
blank = [[]] * 37
if form == "table": T = [[[]] * 16 + [blank + stream_rows(b, h) for b in streams] for h in (0, 1)]
else: T = [[key_rows(k, True) + stream_rows(b, 0) for k, b in zip(keys, streams)] + [key_rows(H(b"aggregate/absent-key", 1952), False)],
           [blank + stream_rows(b, 1) for b in streams]]
def at(h, s, c, u): return T[h][s][c][u] if s < len(T[h]) and c < len(T[h][s]) and T[h][s][c] else 0
if mode == "rows":
    open(work + "/rows", "wb").write(b"".join(struct.pack("<256I", *(at(h, s, c, u) for u in range(256))) for h in (0, 1) for s in range(N + 1) for c in range(73)))
    sys.exit(print(N, FIRST, LN, NP, *M, DOM, *SALT))

HEAD = "set_option Elab.async false\nset_option maxRecDepth 100000\n\nnamespace Aggregate.Honest.Kernel.G\nopen Aggregate.Honest.Packed\n\n"
def put(name, imports, what, body):
    open(f"{work}/gen/G{name}.lean", "w").write("".join(f"import {i}\n" for i in imports) + f"\n/-! {what}, written by registered.py. -/\n\n" + HEAD + body +
        "\nend Aggregate.Honest.Kernel.G\n")
pack = lambda c, l: hex(sum(x << c * i for i, x in enumerate(l)))
listed = lambda l: "[" + ", ".join(l) + "]"
def nest(l): return l[0] if len(l) == 1 else f"(Span.trans {nest(l[:len(l) // 2])} {nest(l[len(l) // 2:])})"
D = "Aggregate.Honest.Proof.Packed."; half = 2 ** (LN // 2) - 1
ex = [j + 1 if j < 7 else (j - 6) * 8 if j < 14 else (j - 13) * 64 if j < 14 + half else (j - 13 - half) << 6 + LN // 2 for j in range(NP)]
def entry(h, s, k, v):
    if FIRST <= v < FIRST + NP: return int(s == 0 and ex[v - FIRST] == k)
    j = 148 + v if v < FIRST else v - FIRST - NP
    return at(h, N if s == 1 else s - 2, j // 4, 64 * (j % 4) + k) if s else 0
for h in (0, 1):
    for k in range(0, 64, 8):
        put(f"H{h}x{k}", [D + "Defs"], "Rows in lanes", "".join(f"def r{h}_{i} : List Nat := {listed([pack(64, [entry(h, s, i, v) for v in range(2 * M[h])]) for s in range(N + 2)])}\n"
            for i in range(k, k + 8)))
    for s, rows in enumerate(T[h]): put(f"T{h}x{s}", [D + "Defs"], "Rows", f"def t{h}_{s} : List Nat := {listed([pack(24, r) for r in rows])}\n")
flip = lambda t: int(f"{t:06b}"[::-1], 2) << 7
steps = lambda h: pack(32, [pow(GEN[h], flip(16 * (r % 4) + 4 * (r // 4 % 4) + r // 16) * ((Q[h] - 1) // 8192), Q[h]) for r in range(64)])
digests = [sum(int(x) << 64 * i for i, x in enumerate(l.split())) for l in open(work + "/digests")]
for k in range(0, 64, 8): put(f"V{k}", [D + "Defs"], "Digests", "".join(f"def v{i} : Nat := {pack(448, digests[256 * i:256 * i + 256])}\n" for i in range(k, k + 8)))
put("Data", [D + "Defs"] + [f"GH{h}x{k}" for h in (0, 1) for k in range(0, 64, 8)] + [f"GV{k}" for k in range(0, 64, 8)], "The data of the tree",
    f"def F : Form := ⟨{N}, {FIRST}, {NP}, {pack(32, [e // 64 if e >= 64 else 256 for e in ex])}⟩\n" +
    "".join(f"def H{h} : Half := ⟨{Q[h]}, {2**77 // Q[h] + 1}, {steps(h)}, {M[h]}, {listed([f'r{h}_{i}' for i in range(64)])}⟩\n" for h in (0, 1)) +
    f"def ns : List Nat := {listed(list(map(hex, SALT)))}\ndef V : List Nat := {listed([f'v{i}' for i in range(64)])}\n"
    f"def W : List Nat := [{pack(448, digests[16384:])}]\n"
    f"noncomputable def node (b : Nat) : Bool := nodeK F H0 H1 ns {DOM} b (entryAt V b)\n"
    f"noncomputable def block (c : Nat) : Bool := blockK ns ({DOM} + 1) (fun i => entryAt V (256 * c + i)) (entryAt W c)\n")
def tests(name, test, imports, count, per):
    """Modules that test the numbers below count, and the proof for all of them."""
    for a in range(0, count, per):
        r = range(a, min(a + per, count))
        put(f"{name}{a}", imports, "Tests", "".join(f"theorem {name}{i} : {test} {i} = true := by decide +kernel\n" for i in r) +
            f"theorem {name}s{a} : Span ({test}) {a} {r[-1] + 1} := {nest([f'(Span.one {name}{i})' for i in r])}\n")
    return [f"G{name}{a}" for a in range(0, count, per)], nest([f"{name}s{a}" for a in range(0, count, per)])
K = "modular" if form == "module" else f"(paired ⟨{LN}, {NP}, {M[0]}, {M[1]}, {DOM}, {[LN, 3, LN, 512, 25 if LN == 8 else 20, 19, 4, 2, 1, N]}⟩)"
for s, b in enumerate(streams):
    put(f"S{s}", [D + "Defs"], "A stream", f"def x{s} : List Nat := {listed([hex(int.from_bytes(b[i:i + 1536], 'little')) for i in range(0, len(b), 1536)])}\n")
put("Rows", [D + "Join", "GData"] + [f"GS{s}" for s in range(len(streams))] + [f"GT{h}x{s}" for h in (0, 1) for s in range(len(T[h]))], "The tables of rows",
    "".join(f"def T{h} : List (List Nat) := {listed([f't{h}_{s}' for s in range(len(T[h]))])}\n" for h in (0, 1)))
named = listed([f"x{i}" for i in range(48)] if form == "table" else [f"(Sample.key{i}, x{i})" if i < 3 else "(Unregistered.Sample.key3, x3)" for i in range(N)])
sources = f"{dict(module='signerK matrixK 36', ring='signerK pairK 32', table='slotK')[form]} {named} T0 T1"
hashed = f"slotsK {named}" if form == "table" else f'keyedK "{LABEL.decode()}" {PARTS} {named}'
parts = [tests("n", "node", ["GData"], 16384, 32), tests("b", "block", ["GData"], 64, 8), tests("p", f"rowsK {K} T0 F H0", ["GRows"], 64, 4),
    tests("q", f"rowsK {K} T1 F H1", ["GRows"], 64, 4), tests("s", sources, ["GRows"], 48 if form == "table" else N, 2 if form == "table" else 1),
    tests("h", hashed, ["GRows"], PARTS * len(streams), PARTS // 2)]
put("Passed", ["GRows"] + [m for p in parts for m in p[0]], "The join",
    f"theorem tested : Tested {K} {DOM} T0 T1 F H0 H1 ns V W :=\n  ⟨by decide +kernel, ⟨{parts[2][1]}, {parts[3][1]}⟩,\n  {parts[0][1]},\n  {parts[1][1]}⟩\n"
    f"theorem passed : Registered.{form.capitalize()} :=\n  {form}_of tested {parts[4][1]} {'' if form == 'table' else '(by decide +kernel) '}{parts[5][1]} (by decide +kernel)\n")
# Planted faults, which the same tests refuse.
other = lambda h, k, s, bit: f"{{ H{h} with rows := H{h}.rows.modify {k} (·.modify {s} (· ^^^ 2 ^ {bit})) }}"
row = lambda h, s, c: f"(T{h}.modify {s} (·.modify {c} (· ^^^ 1)))"; s = N - 1
faults = [f"nodeK F H0 H1 ns {DOM} 5 (entryAt V 5 ^^^ 2 ^ 400)", f"nodeK F H0 H1 ns {DOM} 6 (entryAt V 5)", f"nodeK F {other(0, 63, N + 1, 0)} H1 ns {DOM} 5 (entryAt V 5)",
    f"nodeK F H0 {other(1, 0, N + 1, 64)} ns {DOM} 5 (entryAt V 5)", f"nodeK F H0 H1 (ns.modify 6 (· ^^^ 1)) {DOM} 5 (entryAt V 5)",
    f"Packed.blockK ns ({DOM} + 1) (fun i => entryAt V (i ^^^ 1)) (entryAt W 0)", f"rowsK {K} T0 F {other(0, 9, N + 1, 0)} 9", f"rowsK {K} {row(1, s, 37)} F H1 0",
    f"smallK {K} 0 F {{ H0 with steps := H0.steps ^^^ 2 ^ 64 }}", f"smallK {K} 1 {{ F with high := F.high ^^^ 2 ^ 640 }} H1",
    sources.replace("T0", row(0, s, 40)) + f" {s - 16 if form == 'table' else s}", sources.replace("T1", row(1, s, 68)) + f" {s - 16 if form == 'table' else s}"]
pre = [LN, 3, LN, 512, 25 if LN == 8 else 20, 19, 4, 2, 1, N]; salt = "Registered.tableSalt" if form == "table" else "saltUsed"
root = {"module": "(Sample.header.drop 1).take 7", "ring": "(RingForm.Sample.header.drop 1).take 7", "table": "Unregistered.Sample.top"}[form]
faults += [hashed.replace("x1", "(x1.modify 2 (· ^^^ 2 ^ 99))", 1) + f" {PARTS + 2}", hashed.replace("x1", "x0", 1) + f" {PARTS}",
    f"decide (top {salt} {DOM} {pre} (W.modify 0 (· ^^^ 2 ^ 500)) = {root})", f"decide (top ({salt}.modify 0 (· ^^^ 1)) {DOM} {pre} W = {root})"]
if form != "table": faults += [sources.replace("T0", row(0, s, c)) + f" {s}" for c in (7, 33, 36)] + [f"absentK {N} {row(0, N, 36)} T1"]
for i, f in enumerate(faults): put(f"F{i}", ["GRows"], "A planted fault", f"theorem f{i} : {f} = false := by decide +kernel\n")
print(len(faults), "faults")
