"""Serac as specified (proofs/serac-as-specified.md): labels, openers, strings with spares, the added term, the counts of callers, and all schedules of the rules on items.

Run: python3 serac_as_specified.py   (it reads specs/serac.md and code/serac/src)
"""
import re
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, log2
from pathlib import Path

TOP = Path(__file__).resolve().parents[3]
q = 8380417
P = 330 * 2 ** 17 * q + 1
say = lambda good, text: print(("ok   " if good else "FAIL ") + text)
lg = lambda x: log2(Fr(x).numerator) - log2(Fr(x).denominator)
spec = (TOP / "specs" / "serac.md").read_text()

print("1. Labels")
LABELS = set("""view reply kit opened message release weights wrap lock answer-wrap answer-lock noise profile dealt own deal keys string handed layer
top stage mask tag release-pad response open-p open-k answer-p answer-k answer-mask hand-p hand-k key-p key-k""".split())
plain = spec[:spec.index("## 10. The sealed form")]
named = set(re.findall(r"\\texttt\{([a-z-]+)\}", plain)) | set(re.findall(r"(?<![$])\x60([a-z-]+)\x60(?![$])", plain))
code = set()
for f in sorted((TOP / "code" / "serac" / "src").rglob("*.rs")):
    if f.name != "sealed.rs":
        code |= set(re.findall(r'"serac/([a-z-]+)"', f.read_text()))
say(named == LABELS, "sections 1 to 9 name %d labels: %s" % (len(named), ", ".join(sorted(named))))
say(LABELS - {"handed"} <= code - {"test"} <= LABELS, "the crate takes no other label in the plain form, and all of these that a batch, a signer or a deal reads")
say(min(256, lg(q ** 11), lg(P ** 6)) > 252.9, "a key of a wrap has %.1f, %.2f or %.1f bits" % (256, lg(q ** 11), lg(P ** 6)))

print("\n2. Rows. T of N, f | least places that a signer opens, at one, two and three stages | strings of eight and of four bytes under one seed, over T views of Release")
rows = []
for a, b, N, f, rest, k in re.findall(r"\| (\d+)(?: or (\d+))? of (\d+), (\d+)(; \d+ of \d+, \d+)? \| (\d+) \|", plain):
    rows += [(int(t), int(N), int(f), int(k)) for t in (a, b) if t]
    rows += [(*map(int, x), int(k)) for x in re.findall(r"(\d+) of (\d+), (\d+)", rest)]


def opened(T, f, stages):
    if T == f + 1:
        return 1536, True
    n, runs = 1536 // stages, [{(b + i) % T for i in range(T // 2 + 1)} for b in range(T)]
    size = [(b + 1) * n // T - b * n // T for b in range(T)]
    meet = all(any(i in r and j in r for r in runs) for i, j in combinations(range(T), 2)) and all(len(r) > f for r in runs) and min(size) > 0
    return min(stages * sum(s for s, r in zip(size, runs) if j in r) for j in range(T)), meet


r8, r4 = Fr(2 ** 64 - P * ((2 ** 64 - 1) // P), 2 ** 64), Fr(2 ** 23 - q, 2 ** 23)
most = 0
for T, N, f, k in rows:
    o = [opened(T, f, s) for s in (1, 2, 3)]
    n8, n4 = (0, 0) if T == f + 1 else (T * (f + 1) * 12, T * (f + 1) * 22)
    most = max(most, 2 * (n8 * r8 ** 17 + n4 * r4 ** 33))
    say(all(x >= 768 and m for x, m in o) and T in (f + 1, 2 * f + 1) and (T > f + 1 or (N, k) == (2 * f + 1, 1)),
        "%d of %d, %d | %s | %d, %d" % (T, N, f, ", ".join(str(x) for x, _ in o), n8, n4))
say(len(rows) == 10 and all(len({(f, k) for _, M, f, k in rows if M == N}) == 1 for _, N, _, _ in rows), "ten rows, and N fixes f and the slots")
say(not opened(17, 9, 2)[1], "control: runs of nine among 17 do not bear nine cheaters")

print("\n3. Constants, as base-2 logarithms")
say(r8 ** 17 < Fr(1, 2 ** 273) and r4 ** 33 < Fr(1, 2 ** 329), "a string and all its spares are refused: eight bytes %.1f, four bytes %.1f" % (lg(r8 ** 17), lg(r4 ** 33)))
say(most < Fr(1, 2 ** 261), "the releases of one attempt, under two seeds: %.1f" % lg(most))
spare = lambda QS, G: Fr(QS, 2 ** 261) + 2 * Fr(2 ** 6 * QS + 2 ** 13 * G, 2 ** 265)
page = lambda Qh: Fr(Qh * Qh, 2 ** 512)
print("     the added term at 2^128 calls, 2^68 attempts and kits and 2^30 runs: %.1f; under adaptive corruption at 17 of 25: %.1f"
      % (lg(page(2 ** 128) + spare(2 ** 68, 2 ** 30)), lg(page(2 ** 128) + comb(25, 8) * spare(2 ** 68, 2 ** 30))))
print("     tests of Join and Verdict at 2^62 batches for each of 25 callers: %.1f" % lg(50 * 2 ** 62 * (Fr(1, 2 ** 256) + Fr(1, q ** 11))))
print("     the term for the far end at 2^67 attempts: %.1f for one run of key generation, %.1f for 2^20, %.1f for 2^62" % tuple(lg(Fr(10044, 10000) * 2 * 2 ** 67 * g) - 167 + 17 * 2 ** -22 * 1.4427 for g in (1, 2 ** 20, 2 ** 62)))

print("\n4. Counts of one caller")
for T, N, f, k in rows:
    print("     %d of %d: a cap of 2^%.1f releases at each caller keeps 2^65 tests" % (T, N, 65 - lg(Fr(N - f, T - f))))
att, non, kits = Fr(485, 100), Fr(12, 10), 2
print("     signatures at 4.85 attempts, 1.2 nonces and two kits each, in batches of 128, 36 and 256: for one key 2^%.1f by 2^67 attempts and 2^%.1f by 2^65 nonces; for all keys 2^%.1f by 2^68 attempts and kits and 2^%.1f by 2^62 batches"
      % (67 - lg(att), 65 - lg(non), 68 - lg(att + kits), 62 - lg(att / 128 + non / 36 + Fr(kits, 256))))

print("\n5. All schedules of two honest signers on one nonce, one block and three batches of one attempt")
FREE, LOCK, GONE, NONE = "f", "l", "x", "n"


def search(carries, drop=(), makes=None):
    """A signer is (batch in work, its step, names joined, nonce, block, open attempts). An item is free, locked, gone, or bound to the attempt of a batch.
    The block is held from the start, or batch number makes gives it at its pass. Other new blocks are no part of the state. The search gives the first schedule for each fault."""
    n = len(carries)
    names = lambda b: carries[b] or b == makes
    start = (((None, 0, frozenset(), FREE, FREE if makes is None else NONE, ()),) * 2, frozenset(), frozenset(), (None,) * n, frozenset(), frozenset(), frozenset())
    seen, front, faults = {start}, [(start, ())], {}
    while front:
        nxt = []
        for (S, entered, sent, void, released, spent, passed), path in front:
            for j in (0, 1):
                work, step, joined, nonce, block, att = S[j]
                free = lambda x, b: FREE if x == b else x
                moves = []
                if work is None:
                    for b in range(n):
                        named = [nonce] + [block] * carries[b]
                        if b not in joined and not {GONE, NONE, LOCK} & set(named):
                            shut = {x for x in named if isinstance(x, int)}
                            keep = tuple(a for a in att if a[0] not in shut or "close" in drop)
                            blk = LOCK if carries[b] else FREE if block in shut else block
                            moves.append(("join %d" % b, (b, 0, joined | {b}, LOCK, blk, keep), {}))
                    for name, x in (("nonce", nonce), ("block", block)):
                        if x not in (GONE, NONE):
                            keep = tuple(a for a in att if a[0] != x)
                            moves.append(("drop " + name, (None, 0, joined, GONE if name == "nonce" else free(nonce, x), GONE if name == "block" else free(block, x), keep), {}))
                else:
                    lost = FREE if "fail" in drop else GONE
                    moves.append(("fail", (None, 0, joined, lost if nonce == LOCK else nonce, GONE if block == LOCK else block, att), {}))
                    if step == 0 and work in S[1 - j][2]:
                        moves.append(("enter %d" % work, (work, 1, joined, nonce, block, att), {"enter": work}))
                    if step == 1 and all((i, work) in entered for i in (0, 1)):
                        moves.append(("verdict", (work, 2, joined, nonce, block, att), {"sent": work}))
                    if step == 2 and all((i, work) in sent for i in (0, 1)):
                        for v in (False, True) if void[work] is None else (void[work],):
                            blk = block if not names(work) else GONE if v else work
                            moves.append(("pass" + " void" * v, (None, 0, joined, FREE if v else work, blk, att if v else att + ((work, 0),)), {"void": (work, v)}))
                moves.append(("discard", (None, 0, joined, GONE, NONE if block == NONE else GONE, ()), {}))
                for a in att:
                    b, rest = a[0], tuple(x for x in att if x != a)
                    moves.append(("close %d" % b, (work, step, joined, free(nonce, b), free(block, b), rest), {}))
                    if a[1] == 0 and (not names(b) or block == b or "close" in drop):
                        moves.append(("stage %d" % b, (work, step, joined, nonce, (FREE if "stage" in drop else GONE) if names(b) else block, rest + ((b, 1),)), {"spend": b} if names(b) else {}))
                    if a[1] == 1 and (nonce == b or "close" in drop):
                        moves.append(("release %d" % b, (work, step, joined, FREE if "spend" in drop else GONE, free(block, b), rest), {"release": b}))
                for name, new, ev in moves:
                    T_ = (new, S[1]) if j == 0 else (S[0], new)
                    e2 = entered | {(j, ev["enter"])} if "enter" in ev else entered
                    s2 = sent | {(j, ev["sent"])} if "sent" in ev else sent
                    v2 = tuple(ev["void"][1] if "void" in ev and i == ev["void"][0] else x for i, x in enumerate(void))
                    r2 = released | {ev["release"]} if "release" in ev else released
                    p2 = spent | {ev["spend"]} if "spend" in ev else spent
                    live = name.startswith("join") and new[0] in S[1 - j][2]
                    here = path + ("%d %s" % (j + 1, name),)
                    for fault, bad in (("a batch goes on after a call of Release", live and released), ("an entry after a call of Release", "enter" in ev and released),
                                       ("two attempts call Release", len(r2) > 1), ("a batch goes on after its block is spent", live and names(new[0]) and spent),
                                       ("two attempts spend the block", len(p2) > 1),
                                       ("a batch goes on before all have passed the last one", live and any((i, b) not in passed for i in (0, 1) for b in S[0][2] & S[1][2]))):
                        if bad:
                            faults.setdefault(fault, here)
                    state = (T_, e2, s2, v2, r2, p2, passed | {(j, ev["void"][0])} if "void" in ev else passed)
                    if state not in seen:
                        seen.add(state)
                        nxt.append((state, here))
        front = nxt
    return len(seen), faults


for carries, makes in (((0, 0, 0), None), ((0, 0, 1), None), ((0, 1, 1), None), ((1, 1, 1), None), ((0, 0, 1), 0), ((0, 1, 1), 0)):
    count, faults = search(carries, (), makes)
    say(not faults, "batches that carry the block %s, %s: %d states, %s" % (carries, "held from the start" if makes is None else "made by the first", count, "; ".join(faults) or "no fault"))
for rule, text in (("fail", "a failed batch frees its nonce"), ("spend", "Release leaves the nonce free"), ("close", "Join closes no attempt, and steps test no bond"),
                   ("stage", "a stage leaves the block free")):
    count, faults = search((0, 0, 1), (rule,), 0 if rule == "stage" else None)
    say(bool(faults), "control, %s: %s" % (text, "; ".join("%s (%d moves)" % (k, len(v)) for k, v in sorted(faults.items()))))
