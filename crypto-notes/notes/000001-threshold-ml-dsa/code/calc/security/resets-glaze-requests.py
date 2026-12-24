"""Glaze in the sealed form: the lengths of all requests and replies, the loops and their caps, and a model of the nodes.

Run: python3 resets-glaze-requests.py   (about a minute)
Part 1 computes each length in Tables 1 and 2 of proofs/resets-glaze-requests.md from public numbers. It compares the formulas
with the lengths in runs of the crates (vectors/requests.txt in code/experiments/attacks-glaze, which tests/requests.rs there
writes) and with the crates' own vectors.
Part 2 checks that each value that the engine writes fits its field. Part 3 prices caps, for each loop alone. Part 4 plays copies,
marks and approvals on a model of the steps, in which replies are hashes of state, request and coins. The model has one session and
one call in each request, and no strings, names or digests of replies. Its judge compares the parts that go under seals, and no
adversary reads them. tests/replays.rs in the same crate plays the rows of Table 4 on the crates.
Controls: each formula with one number changed, a filling that is one node short, and the model with one rule left out.
"""
import hashlib
import itertools
import math
import random
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
CODE = HERE.parent.parent
N, P = 16384, 240 * 8380417 * 2**13 + 1
up = lambda a, b: -(-a // b)
lg = lambda x: (x - 1).bit_length()
values = lambda count: up(44 * count, 8)
say = lambda kind, what, ok: print(f"{kind:7} | {what} | {'ok' if ok else 'fails'}")

# Part 1. Fields of the engine: (count, bits).
Q1, Q2, Q3, REST = 164, 118, 68, 114
UPLOAD = [(6144, Q3), (N, Q2), (N, Q2), (2 * N, Q3), (N, Q3), (42 * 128, Q3), (42 * 128, Q1)]
CLAIMS = [(128, Q1)] * 4 + [(128, Q2)] * 4 + [(128, Q3)] * 4 + [(128, Q1)] * 24
size = lambda fields: sum(c * b // 8 for c, b in fields)


def layout(attempts, n):
    """Ciphertexts, and the count of opened slots of each pair, in the order of the pairs."""
    stacks = up(2 * attempts, N)
    ciphertexts, opened = 6 * stacks, [0] * (9 * stacks)
    for units, width, squares, others in ((n - 1, 2, 1, 1), (1, 2, 2, 1), (1, 4, 3, 4), (3, 6, 1, 5)):
        for g in range(up(units * attempts, N)):
            ciphertexts += width
            opened += [min(N, units * attempts - g * N)] * squares + [0] * others
    return ciphertexts, opened


def engine(m, n, attempts, fault=None):
    """For each round: the bytes of a message, of the common part of its reply, and of each private part."""
    nc, opened = layout(attempts, n)
    bt, more, tags, none = 40 + lg(15 * m + 1) + (fault == "bt"), lg(m), 32 * (m - 1), [0] * m
    hidden = [values(sum(N - o for o in opened[i::m])) for i in range(m)]
    echo = (64 + tags, 64 * m, [tags] * m)
    rows = [(64, 64 * m, none),
            (384 + size(UPLOAD) + nc * N * REST // 8, (384 + size(UPLOAD[:1])) * m + size(UPLOAD[1:]) + nc * N * REST // 8, none),
            (echo[0] + N * 77 // 8, echo[1] + N * (77 + more) // 8, echo[2]),
            (N * bt * len(opened) // 8 + 32 * 112, values(sum(opened)) + 32 * (112 + 3 * more), hidden)]
    last = max(n - 2, 5)
    for s in range(last + 1):
        o = (s <= n - 3) + ([4, 8, 4, 2, 1 + (fault == "root")] + [0] * n)[s] + (s == last)
        rows.append((values(o * attempts), values(o * attempts), none))
    moves = size(UPLOAD[3:6])
    rows += [echo, (2 * size(CLAIMS) + size(UPLOAD[:1]) + moves + N * 71 // 8, 2 * size(CLAIMS) + size(UPLOAD[:1]) * m + moves + N * (71 + more) // 8, none),
             echo, (6144 * 14 // 8 + N * 14 // 8, 6144 * 14 // 8 * m + N * (14 + more) // 8, none), (tags, 0, [tags] * m)]
    return rows


def printed(m, n, a):
    """The closed forms of the table, as the text prints them: common part, private part and reply of each request."""
    (nc, opened), lam, t, v = layout(a, n), lg(m), 32 * (m - 1), lambda x: (11 * x + 1) // 2
    last, o = 3 + max(n - 1, 6), lambda r: {4: 5, 5: 9, 6: 5, 7: 3, 8: 2}.get(r, 1)
    rows = [(None, 0, 64), (64 * m, 0, 1109632 + 233472 * nc), (52608 * m + 1057024 + 233472 * nc, 0, 157760 + t),
            (64 * m + 2048 * (77 + lam), t, 2048 * (40 + lg(15 * m + 1)) * len(opened) + 3584), (v((n + 7) * a) + 32 * (112 + 3 * lam), None, v(5 * a))]
    rows += [(v(o(r - 1) * a), 0, v(o(r) * a)) for r in range(5, last + 1)]
    return rows + [(v(a), 0, 64 + t), (64 * m, t, 831872), (52224 * m + 634240 + 2048 * (71 + lam), 0, 64 + t), (64 * m, t, 39424),
                   (10752 * m + 2048 * (14 + lam), 0, t), (0, t, None)]


def agree(m, n, a, shift=0):
    rows, table = engine(m, n, a), printed(m, n + shift, a)
    return len(table) == len(rows) + 1 and all(table[r][2] == rows[r][0] and table[r + 1][0] == rows[r][1] and table[r + 1][1] in (None, rows[r][2][0]) for r in range(len(rows)))


def nodes(positions, height):
    count, places = 0, set(positions)
    for _ in range(height):
        count += sum(1 for p in places if p ^ 1 not in places)
        places = {p >> 1 for p in places}
    return count


most = lambda q, h: 2 + sum(min(q, 2**d) for d in range(1, h)) - q
spread = lambda q, h: [int(format(i, f"0{h}b")[::-1], 2) for i in range(q)]
text = (CODE / "glaze/proof/vectors/glaze-proof.txt").read_text()
LEVEL = {}
for bits in (192, 228):
    p = {k: int(v) for k, v in re.findall(r"(\w+): (\d+)", re.search(rf"{bits} bits, parameters = (.*)", text)[1])}
    p["nu"], p["nc"], _ = map(int, re.search(rf"{bits} bits, columns, layer, rows = (.*)", text)[1].split())
    dw = p["s"] + p["lp"] - 1
    elements = (p["eta"] * (p["nc"] + p["queries"]) + 671 + p["rho"] * (9 * dw - p["s"] + 1) + p["rho"] * (3 * p["s"] + 2 * p["lp"] - 3)
                + p["lp"] * p["nu"] + p["lp"] * p["beta"] * p["queries"] + p["queries"] * p["beta"] * p["mu"])
    p["fixed"] = up(8 * p["hash_bytes"] + 44 * elements + 64 + 8 * p["queries"] * p["salt_bytes"] + 16, 8)
    p["most"] = most(p["queries"], p["log_n"])
    p["vector"] = int(re.search(rf"{bits} bits, length of the proof = (\d+)", text)[1])
    LEVEL[bits] = p
    print(f"{bits} bits: a proof has {elements:,} elements in {p['fixed']:,} bytes and {p['hash_bytes']} for each node, at most {p['most']} nodes, so at most {p['fixed'] + p['hash_bytes'] * p['most']:,} bytes")
    say("check", f"  {p['queries']} spread leaves need {p['most']} nodes", nodes(spread(p["queries"], 13), 13) == p["most"])
    say("control", f"  they fit a filling of {p['most'] - 1}", nodes(spread(p["queries"], 13), 13) <= p["most"] - 1)
    say("check", "  the vector's proof has a whole count of nodes under the bound", (p["vector"] - p["fixed"]) % p["hash_bytes"] == 0 and p["vector"] <= p["fixed"] + p["hash_bytes"] * p["most"])
say("check", "the bound on nodes is the largest count on all trees of 16 leaves", all(max(nodes(c, 4) for c in itertools.combinations(range(16), q)) == most(q, 4) for q in range(1, 9)))


def steps(form, bits, m, kb, blocks, message=9, fault=None):
    """Request and reply of each step; for Prove the reply less its proof, and for Answer the request less the replies."""
    cells, z = {"65": (1920, 3680), "65w": (2112, 3680), "87": (2816, 5152)}[form]
    a, d = blocks * kb, lg(blocks + blocks * kb) + (fault == "depth")
    return {"pool1": (36 + 2 * m, 192), "pool2": (192 * m, 32), "pool3": (32 * m, 24 * a), "pool4": (24 * a, 32), "pool5": (32 * m, 64),
            "pool6": (64 * m, 50), "pool7": (50 * m, 0), "commit": (34, 64 + cells * kb), "reveal": (38 + message + 64 * m + cells * kb, 32),
            "score": (34 + 32 * m, 6 * kb), "prove": (36 + 6 * m, 72 + 24 + 6 * 1035 + LEVEL[bits]["salt_bytes"] + 128 * d + 64 + 4), "answer": (34 + 4 * (m - 1), z)}


lines = [l.replace(" =", "").split() for l in (CODE / "experiments/attacks-glaze/vectors/requests.txt").read_text().splitlines() if l and l[0] != "#"]
numbers = lambda s: [int(x) for x in s.split(",")]


def misses(fault=None):
    bad, proofs = 0, []
    for i, l in enumerate(lines):
        if l[0] == "engine":
            m, n, a, r = int(l[1]), int(l[2]), int(l[3]), int(l[5])
            sent, common, private = engine(m, n, a, fault)[r]
            bad += numbers(l[6]) != [sent] * m or int(l[7]) != common or numbers(l[8]) != private
        elif l[0] == "step":
            bits, m = int(l[2]), int(l[3])
            request, reply = steps(l[1], bits, m, int(l[4]), int(l[5]), fault=fault)[l[6]]
            got = numbers(l[8])
            if l[6] == "prove":
                proofs = got
                got = [g - int(lines[i + 1 + j][2]) for j, g in enumerate(got)]
            bad += got != [reply] * m or int(l[7]) != request + (sum(proofs[1:]) if l[6] == "answer" else 0)
        else:
            p = LEVEL[int(l[1])]
            count, rest = divmod(int(l[2]) - p["fixed"] - (fault == "fixed"), p["hash_bytes"])
            bad += rest != 0 or l[2] != l[3] or count not in numbers(l[4]) or count > p["most"]
    return bad


kinds = [sum(l[0] == k for l in lines) for k in ("engine", "step", "proof")]
say("check", f"{kinds[0]} rounds of the engine, {kinds[1]} steps of pools and blocks and {kinds[2]} proofs have the lengths of the tables", misses() == 0)
for fault in ("bt", "root", "depth", "fixed"):
    say("control", f"the same with one number changed ({fault}): {misses(fault)} rows differ", misses(fault) == 0)
cases = [(m, n, a) for m in range(2, 26) for n in range(9, 23) for a in (1, 7, 800, 16384, 32768)]
say("check", f"the closed forms of the text equal the sums of fields in {len(cases):,} settings", all(agree(*c) for c in cases))
say("control", "the same with a chain that is one bit longer", any(agree(*c, 1) for c in cases))
sessions = {tuple(l[1:4]) for l in lines if l[0] == "engine"}
say("check", f"{len(sessions)} sessions among {min(x[0] for x in sessions)} to {max(x[0] for x in sessions)} signers have the table's count of rounds", all(sum(tuple(l[:4]) == ("engine", *x) for l in lines) == len(engine(*map(int, x))) for x in sessions))
run = {}
for step, place, count in re.findall(r"(\w+) place (\d) field \d+: (\d+)", (CODE / "moulin/mpc/vectors/engine-run.txt").read_text()):
    run[step, place] = run.get((step, place), 0) + int(count)
want = {"Upload": size(UPLOAD) + 3 * N * REST // 8, "JointKey": N * 77 // 8, "Multiply": N * 45 * 3 // 8 + 32 * 112, "Commit": 831872, "Respond": 39424}
say("check", "the fields in the engine's own vectors sum to the same numbers", all(run[s, p] == want[s] for s in want for p in "01"))
pools = [tuple(map(int, x)) for x in re.findall(r"layout of (\d+) attempts, chain (\d+) = (\d+) ciphertexts, (\d+) pairs, (\d+) opened", (CODE / "glaze/engine/vectors/glaze-engine.txt").read_text())]
say("check", f"{len(pools)} layouts in the vectors of glaze-engine, up to {max(pools)[0]:,} attempts, have these counts", all((lambda c, o: (c, len(o), sum(o)))(*layout(a, n)) == tuple(x) for a, n, *x in pools))
for m, n in ((5, 12), (8, 13), (7, 14), (11, 18), (14, 22)):
    print(f"{m} signers, chain {n}: {len(engine(m, n, 1)) + 6} requests to a pool that awaits its check, {32 + (len(engine(m, n, 1)) + 6) * (32 * (m - 1) + 1):,} bytes more sent, {272 * m:,} more received")

# Part 2. Widths.
p0, p1, p2 = 2**50 - 591, 2**34 - 143, 2**34 - 207
rounded = lambda x, k: (2 * x + 2**k) // 2**(k + 1)
say("check", "the joint key and its first move fit 77 and 71 bits", all(rounded(p0 * p1 * p2 - 1, k) < 2**(118 - k) for k in (41, 47)))
say("control", "the same for a modulus of 2^118 - 1", all(rounded(2**118 - 2, k) < 2**(118 - k) for k in (41, 47)))
say("check", "projections that pass E2 fit 67, 22 and 23 bits, and responses that pass E5 fit 14", all(math.isqrt(b) < 2**(w - 1) for b, w in ((17 * 2**127, 67), (5 * 2**39, 22), (3 * 2**42, 23))) and 4600 < 2**13)
say("control", "the same with one bit less", all(math.isqrt(b) < 2**(w - 2) for b, w in ((17 * 2**127, 67), (5 * 2**39, 22), (3 * 2**42, 23))))

# Part 3. Caps: the chance that a try is made again, and the tries after which one given loop is still open with chance under 2^-64.
print("loop | log2 of the chance of another try | mean tries | cap for 2^-64")
for name, again in (("below(P)", (2**64 % P) / 2**64), ("field element of the argument", 1 - P / 2**44), ("normal value", 2.0**-95), ("n_0", 2.0**-120.9),
                    ("rounding", 1 - math.exp(-7 / 16)), ("image", 2.0**-12), ("pair of a rotation", 2.0**-36), ("last vector of a rotation", math.erf(0.5 / 2**0.5)),
                    ("position", 31 / 8192), ("proof of work", 1 - 2.0**-12)):
    print(f"  {name} | {math.log2(again):.3g} | {1 / (1 - again):.4g} | {math.ceil(64 / -math.log2(again)):,}")
qh, q, m = 2.0**128, 2.0**72, 25
print(f"the compiler's terms at 2^128 queries, 2^72 requests and 25 signers: 2^{math.log2((qh + 2 * q)**2 / 2**385 + (4 * qh + m * q) / 2**256 + q**2 / 2**257):.1f}")

# Part 4. A model of the nodes. Party 0 is good, party 1 is copied, and the adversary forms all requests.
H = lambda *x: hashlib.sha256(repr(x).encode()).digest()
LENGTH = {"e1": 9, "e2": 4, "e3": 6, "pool": 5, "commit": 7, "reveal": 3, "answer": 8}
TURN = ["e1", "e2", "e3", "pool"]
AFTER = {"fresh": "commit", "commit": "reveal", "reveal": "answer", "answer": "answer"}
fill = lambda name, reply: (b"\1" + reply if reply else b"").ljust(1 + LENGTH[name], b"\0")  # a part is filled and never cut


def call(s, name, common, private, coins, approved, lent):
    """One call of the plain form on the state s. A reply is a hash of all that the call reads, or None."""
    if s["dead"]:
        return None
    if name in TURN:
        if s["turn"] >= 4 or not lent or H(s["view"], "own test")[0] < 8:
            s["dead"] = s["turn"] < 4
            return None
        due = TURN[s["turn"]]
        s["turn"], s["view"] = s["turn"] + 1, H(s["view"], common, private, coins, s["blocks"] if due == "pool" else 0)
        return H(s["view"], "reply")[:LENGTH[due]]
    block, before = common[0], {"commit": "fresh", "reveal": "commit", "answer": "reveal"}[name]
    if s["turn"] < 4 or s["blocks"][block][0] != before or (name == "reveal" and common[1] not in approved):
        return None
    if H(coins, "tries")[0] < 6:
        s["dead"] = True
        return None
    s["blocks"][block] = (name, H(s["blocks"][block][1], common, private, coins))
    return H(s["view"], s["blocks"][block])[:LENGTH[name]]


def play(seed, out):
    """One random play. The adversary chooses from public values: asked holds the rounds named in turn so far, and the last step named on each block."""
    rng = random.Random(seed)
    new = lambda i: dict(party=i, node=b"0", marks=set(), approved=set(), dead=False, turn=0, view=H("secret", seed, i), blocks=[("fresh", H(seed, i, b)) for b in range(3)], asked=[0] + ["fresh"] * 3)
    copy = lambda s: {k: (v.copy() if hasattr(v, "copy") else v) for k, v in s.items()}
    # The judge keeps two pairs of plain processes. One skips rounds out of turn, and one runs them. Either may explain the replies.
    processes, sealed, made, parent, opened, faults = [new(0), new(1)], {}, {}, {}, [b"0"], set()
    plain, missed, drawn, uneven, answers = {skips: [new(0), new(1)] for skips in (True, False)}, set(), {}, set(), 0
    for _ in range(150):
        s, move = processes[0] if rng.random() < 0.3 else rng.choice(processes), rng.random()
        if move < 0.1 and (s["party"] == 1 or out == "good signer"):
            processes.append(copy(s))
        elif move < 0.12:
            block = rng.randrange(3)
            s["marks"].add(block)
            if s["turn"] >= 4 or out == "late wipe":
                s["blocks"][block] = ("used", b"")
        elif move < 0.22:
            s["approved"].add(rng.randrange(2))
        else:
            known, block = made.setdefault(s["node"], {}), rng.randrange(3)
            other = [r for r, x in known.items() if (1 - s["party"], x) in sealed]
            due = TURN[s["asked"][0]] if s["asked"][0] < 4 else AFTER[s["asked"][1 + block]]
            name = due if rng.random() < 0.9 else rng.choice(list(LENGTH))
            request = rng.choice(other or list(known)) if known and rng.random() < 0.85 else (name, (block, rng.randrange(2)), (rng.randrange(2), rng.randrange(2)))
            name, common, listed = request
            private = listed[s["party"]] if rng.random() < 0.8 else rng.randrange(2)
            if name in TURN and private != listed[s["party"]] and out != "digest":
                continue
            if name not in TURN and common[0] in s["marks"] and out != "mark":
                continue
            if name == "reveal" and common[1] not in s["approved"] and out != "approval":
                continue
            node = known[request] = H(s["node"], request)
            parent[node] = s["node"]
            if name not in TURN and name == AFTER[s["asked"][1 + common[0]]] and s["asked"][0] == 4:
                s["asked"][1 + common[0]] = name
            s["asked"][0] += s["asked"][0] < 4 and name == TURN[s["asked"][0]]
            run = lambda t, skips, own, coins, approved, lent: None if skips and name in TURN and TURN[min(t["turn"], 3)] != name else call(t, name, common, own if name in TURN else 0, coins, approved, lent)
            coins = rng.random() if out == "coins" else H("coins", s["party"], node)
            drawn.setdefault((s["party"], node), coins)
            part = fill(name, run(s, out != "turn", private, coins, s["approved"], out != "reference string" or rng.random() < 0.9))
            if len(part) != 1 + LENGTH[name]:
                uneven.add(node)
            first = (s["party"], node) not in sealed
            if sealed.setdefault((s["party"], node), part) != part:
                faults.add("two values under one seal")
            if first and (1 - s["party"], node) in sealed:
                if s["node"] != opened[-1]:
                    faults.add("a second chain")
                opened.append(node)
                answers += name == "answer" and sealed[0, node][0] and sealed[1, node][0]
                for skips, pair in plain.items():
                    for t in pair:
                        if sealed[t["party"], node] != fill(name, run(t, skips, listed[t["party"]], drawn[t["party"], node], {0, 1}, True)):
                            missed.add(skips)
            s["node"] = node
    if len(missed) == 2:
        faults.add("the plain process replies otherwise")
    for node in uneven:  # a refusal has the length that the name fixes, so another length shows that the call passed
        at = node
        while at not in (processes[0]["node"], b"0"):
            at = parent[at]
        if (0, node) not in sealed and at != processes[0]["node"]:
            faults.add("a length shows a verdict at a node that the good party has left aside")
    return faults, len(opened) - 1, answers


for out in (None, "digest", "reference string", "turn", "mark", "approval", "coins", "late wipe", "good signer"):
    plays = [play(seed, out) for seed in range(3000)]
    found = sorted(set().union(*(x[0] for x in plays)))
    what = "all rules" if out is None else f"without the rule on the {out}"
    say("check" if out is None else "control", f"{what}: {sum(x[1] for x in plays):,} open nodes, {sum(x[2] for x in plays):,} with two answers, {sum(bool(x[0]) for x in plays):,} of 3,000 plays with a fault ({'; '.join(found) or 'none'})", not found)
