"""Blocked batches with unbounded delays for N - T up to 14, for proofs/lower-bounds/copies.md, section 5.

Run:  python3 copies_sat.py              searches over all tied rules, and plays the scheduler against sample rules
      python3 copies_sat.py --controls   moves the tie by one party; each check must then fail

The game has T = f + 1 and a = N - T. A batch *survives* a set D of silent parties if the other parties can finish it. By
the tie, two sets that one batch survives have a union of at most a parties. The scheduler keeps a set B of a parties
silent. Its *state* is the family of sets W inside B that may still run with all batches so far left blocked, written by
its largest sets: "0 12" holds {0}, {1, 2} and their subsets, and S(m,k) holds all sets of at most k of m parties. After
the rule starts a batch, the scheduler lets a set J of the state run, and silences as many parties N0 from a pair outside
B (there is one if f >= 1). The new state holds (W - J) + (N0 - M) for each W of the old state with J inside W and each
M inside N0 such that the new batch does not survive B - W + M. A state has value k or more if, whatever tied batch the
rule starts, some move leads to a state that holds a copy of a state of value k - 1 or more. A larger state has no
smaller value, and a does not enter.

So each line of the table below is one satisfiability problem. A variable (W, M) says that the batch survives B - W + M.
Two variables exclude each other if |M + M'| > |W & W'|, which is the tie. Each move and each copy of a lower state give a
clause: the batch survives one of the sets behind the largest sets of the copy. The value holds if no batch meets all
clauses. The search keeps the parties of B in cells that it cannot yet tell apart, and so knows W only by its number of
parties in each cell. It makes one variable true and splits the cells, or makes all variables of that kind false.

The first state holds all subsets of B. This gives 5 at a = 9 and 10, and 6 at a = 11 and 12. For more, let r = a // 2.
Two sets of r + 1 parties that the first batch survives must meet. If N >= a + r + 1 the scheduler takes B apart from one
such set, so the batch survives no r + 1 parties of B and the state holds S(a, a - r - 1), which holds S(11,6) at a = 13
and 14. Theorem 14 gives the upper bound, a/2 rounded up.
"""
import random
import sys
from itertools import combinations, product

CONTROLS = "--controls" in sys.argv
SLACK = 1 if CONTROLS else 0  # the control lets two survived sets have a union of a + 1 parties (a - 1 in part 2)
failed, count = [], 0
size = int.bit_count
OUT, FALSE, OPEN, TRUE = range(4)


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def cells_of(name):
    """The classes of parties that lie in the same largest sets, as pairs (parties, indices of these sets)."""
    words, classes = name.split(), {}
    for v in sorted(set(name) - set(" -")):
        classes.setdefault(tuple(k for k, w in enumerate(words) if v in w), []).append(int(v))
    return sorted(((vs, ks) for ks, vs in classes.items()), key=lambda c: (-len(c[1]), -len(c[0])))


class Node:
    """Cell sizes, and the status of each variable. W is a number in mixed radix, M is 0 to 3; alike: the pair is not split."""
    def __init__(self, cells, alike, status):
        self.cells, self.alike, self.step = cells, alike, [1]
        for c in cells:
            self.step.append(self.step[-1] * (c + 1))
        self.kinds = [w[::-1] for w in product(*(range(c + 1) for c in cells[::-1]))]
        self.status = [[status(w, n) for w in self.kinds] for n in range(4)]

    def split(self, w, n):
        parts = [(i, t, t) if inside else (i, c - t, 0) for i, (c, t) in enumerate(zip(self.cells, w)) for inside in (1, 0)]
        parts = [p for p in parts if p[1]]
        old = lambda v, k: self.status[k][sum(t * self.step[p[0]] for t, p in zip(v, parts))]
        return Node([p[1] for p in parts], self.alike and n in (0, 3), old), tuple(p[2] for p in parts)

    def set(self, w, n, value, slack):
        """Makes all variables of one kind true or false, with what follows. Gives False on a contradiction."""
        for m in {n, n >> 1 | (n & 1) << 1} if self.alike else {n}:
            for i, v in enumerate(self.kinds):
                meet = sum(max(0, a + b - c) for a, b, c in zip(w, v, self.cells))  # the least intersection
                above, below = all(map(int.__le__, w, v)), all(map(int.__le__, v, w))
                for k in range(4):
                    true = value == TRUE and above and k & ~m == 0
                    false = size(m | k) - slack > meet if value == TRUE else below and m & ~k == 0
                    old = self.status[k][i]
                    if old != OUT and (true or false):
                        if true and (false or old == FALSE) or false and old == TRUE:
                            return False
                        self.status[k][i] = TRUE if true else FALSE
        return True

    def clauses(self, moved, lower, fresh, limit, found):
        """Adds the open variables of each kind of clause that is not met and has at most limit of them."""
        tops, room, status = len(lower.split()), list(self.cells), self.status
        todo = [(moved, range(tops), False)] + [(len(vs), ks, fresh) for vs, ks in cells_of(lower)]

        def place(i, cell, left, add, ws, ms, free):
            if left == 0:
                ws = [w + add if k in todo[i][1] else w for k, w in enumerate(ws)]
                seen = [status[m][w] for w, m in zip(ws, ms)]
                if OUT in seen or TRUE in seen or seen.count(OPEN) > limit:
                    return  # sets only grow from here, so an open or true variable does not turn false
                if i + 1 == len(todo):
                    found.add(tuple(sorted((w, m) for w, m, s in zip(ws, ms, seen) if s == OPEN)))
                    return
                number, where, may = todo[i + 1]
                for use in (u for u in range(4) if u & ~free == 0 and size(u) <= number and (may or u == 0)):
                    place(i + 1, 0, number - size(use), 0, ws, [m & ~use if k in where else m for k, m in enumerate(ms)], free & ~use)
            elif cell < len(room):
                for t in range(min(left, room[cell]), -1, -1):
                    room[cell] -= t
                    place(i, cell + 1, left - t, add + t * self.step[cell], ws, ms, free)
                    room[cell] += t

        for N0 in (n for n in range(4) if size(n) == moved and not (self.alike and n == 2)):
            place(0, 0, moved, 0, [0] * tops, [N0] * tops, N0)


def escapes(name, moves, slack=SLACK):
    """Is there a tied batch that meets all clauses? Gives the answer and the number of nodes."""
    nodes = 0

    def branch(node, split=True):
        nonlocal nodes
        while True:
            nodes += 1
            limit = 1
            while True:
                found = set()
                for move in moves:
                    node.clauses(*move, limit, found)
                if () in found:
                    return False
                if found and limit == 1:  # units
                    if not all(node.set(node.kinds[w], n, TRUE, slack) for (w, n), in sorted(found)):
                        return False
                elif found or limit == 5:
                    break
                else:
                    limit += 1
            if not found:
                return True
            order = sorted({u for c in found for u in c}, key=lambda u: (2 * sum(node.kinds[u[0]]) - 3 * size(u[1]), u))
            if not split:  # a quick look for a batch with all the symmetry of the state
                trials = ((node.split((0,) * len(node.cells), 0)[0], u) for u in order[::-1])
                node = next((t for t, (w, n) in trials if t.set(node.kinds[w], n, TRUE, slack)), None)
                if node is None:
                    return False
                continue
            w, n = order[0]
            child, whole = node.split(node.kinds[w], n)
            if child.set(whole, n, TRUE, slack) and branch(child):
                return True
            if not node.set(node.kinds[w], n, FALSE, slack):
                return False

    if name[0] == "S":
        m, k = map(int, name[2:-1].split(","))
        cells, holds = [m], lambda w: w[0] <= k
    else:
        classes = cells_of(name)
        cells = [len(vs) for vs, _ in classes]
        holds = lambda w: not any(w) or set.intersection(*(set(ks) for t, (_, ks) in zip(w, classes) if t))
    start = lambda: Node(cells, True, lambda w, n: OUT if not holds(w) else OPEN if size(n) - slack <= sum(w) else FALSE)
    return branch(start(), False) or branch(start()), nodes


def every(*lower):
    return [(moved, low, True) for low in lower for moved in range(3)]


# ---- 1. The values of nine states ----
print("1. States and their values, over all tied batches")
THREE = ["0 12 345", "012 23 34"]
FOUR = ["016 236 456 2345", "015 256 678 3478", "023 236 467 567 1457"]
FIVE = "01234 34567 01278"
TABLE = [(1, "0", every("-")), (2, "0 12", every("0"))] + [(3, s, every("0 12")) for s in THREE] + \
    [(4, s, every(*THREE)) for s in FOUR] + [(5, FIVE, every(*FOUR)), (6, "S(11,6)", [(1, FIVE, False)])]
for value, name, moves in TABLE:
    escape, nodes = escapes(name, moves)
    check(f"{name} has value {value} or more ({nodes} nodes)", not escape)
holds = not failed

# ---- 2. The search does not prove too much ----
print("\n2. Theorem 14 allows a/2 at even a, so the search must find a batch that escapes a/2 + 1")
for a, lower in [(2, ["0"]), (4, ["0 12"]), (6, THREE), (8, FOUR), (10, [FIVE])]:
    check(f"a batch escapes at a = {a}", escapes(f"S({a},{a})", every(*lower), -SLACK)[0])


# ---- 3. The scheduler in the plain game ----
def mask(points):
    return sum(1 << i for i in points)


def find(tops, moves, silent, everyone, can):
    """A move and a copy of a lower state none of whose sets the new batch survives. States are lists of sets of parties."""
    pair = [i for i in range(everyone.bit_length()) if not silent >> i & 1][:2]
    inside = sorted(set().union(*tops))
    held = {mask(c) for t in tops for k in range(len(t) + 1) for c in combinations(t, k)}
    for moved, lower, fresh in moves:
        order = [(v, ks) for vs, ks in cells_of(lower) for v in vs]
        for J, N0 in product(combinations(inside, moved), combinations(pair, moved)):
            after = silent & ~mask(J) | mask(N0)
            good = lambda s: (s | mask(J)) & ~mask(N0) in held and not can(everyone & ~after | s)

            def place(i, used, image):
                if i == len(order):
                    return image
                for p in inside + (list(N0) if fresh else []):
                    if p in J or p in used or (i and order[i][1] == order[i - 1][1] and p < used[-1]):
                        continue
                    wider = [s | 1 << p if k in order[i][1] else s for k, s in enumerate(image)]
                    got = all(good(wider[k]) for k in order[i][1]) and place(i + 1, used + [p], wider)
                    if got:
                        return got

            image = good(0) and place(0, [], [0 for _ in lower.split()])
            if image:
                return after, lower, [{i for i in range(everyone.bit_length()) if s >> i & 1} for s in image]


def play(N, a, name, rule):
    """Plays the scheduler of part 1 against a rule that names finishing sets. Gives the number of blocked batches."""
    everyone, batches, silent, moves = (1 << N) - 1, [], None, {s: m for _, s, m in TABLE}
    while name != "-":
        can = rule(silent)  # a test: can these running parties finish the new batch?
        first = silent is None
        if first:
            sets = (mask(c) for c in combinations(range(N), a // 2 + 1))
            apart = next((s for s in sets if can(everyone & ~s)), 0) if a > 12 else 0
            B = [i for i in range(N) if not apart >> i & 1][:a]
            silent = mask(B)
            tops = [set(c) for c in combinations(B[:11], 6)] if name[0] == "S" else [{B[int(v)] for v in w} for w in name.split()]
        if not (first and a > 12):
            move = find(tops, moves[name], silent, everyone, can)
            if move is None:
                break
            silent, name, tops = move
        after = [(c, ran | everyone & ~silent) for c, ran in batches + [(can, 0)]]
        if size(silent) > a or any(c(ran) for c, ran in after):
            break
        batches = after
    return len(batches)


def quorum(N, f, rng, last):
    """More than half of a set Z beyond f: Z is random, or the parties that ran last (Theorem 14)."""
    def rule(silent):
        Z = (1 << N) - 1 & ~(silent or 0) if last else mask(rng.sample(range(N), rng.randint(f + 1, N)))
        need = (size(Z) + f) // 2 + 1 - SLACK
        return lambda ran: size(ran & Z) >= need
    return rule


def greedy(N, f, rng):
    """A random maximal family of sets that share more than f parties."""
    def rule(silent):
        family = []
        for E in sorted(range(1, 1 << N), key=lambda E: size(E) + rng.gauss(0, 1.5)):
            if size(E) > f - SLACK and all(size(E & F) > f - SLACK and E & F != F for F in family):
                family.append(E)
        finish = set(family)
        for E in range(1 << N):
            if any(E & ~(1 << i) in finish for i in range(N)):
                finish.add(E)
        return finish.__contains__
    return rule


print("\n3. The scheduler against sample rules, with finishing sets and running parties")
rng = random.Random(1)
for N, a, name, blocked, more in [(11, 9, FIVE, 5, 20), (13, 11, "S(11,6)", 6, 4), (20, 13, "S(11,6)", 7, 0), (22, 14, "S(11,6)", 7, 0)]:
    rules = [quorum(N, N - a - 1, rng, k == 0) for k in range(12)] + [greedy(N, N - a - 1, rng) for _ in range(more)]
    check(f"at N = {N} and T = {N - a} it blocks {blocked} batches of {len(rules)} rules", all(play(N, a, name, r) == blocked for r in rules))

# ---- 4. The values. This section restates them; sections 1 and 3 are the evidence. ----
print("\n4. Blocked batches at T = f + 1")
for a in range(9, 15):
    least, lower = (a + 2, 5 + (a >= 11)) if a <= 12 else (a + a // 2 + 1, 7)
    check(f"the count is {(a + 1) // 2} at a = {a} for N >= {least}", holds and lower == (a + 1) // 2)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
