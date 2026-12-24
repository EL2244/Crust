# Toy checks of three steps in the lower bounds on the hash calls needed to check an object against its digest.
# (1) Planting (Lemma 1): exhaustively over objects and oracles, on random hash graphs of four nodes,
#     the planted object keeps the root, and the planted object and oracles are uniform.
# (2) Core and sample (Lemma 4): on small branching fixed wirings with skewed name distributions,
#     the exact number of bits that the core-and-sample cover must guess is at most the bound of Lemma 4.
# (3) The cut (Lemma 5): on random general and typed wirings, the cost of the cut is at most
#     the bound of Lemma 5, with the A of Theorem 2 in the typed case.
import itertools
import random
from collections import Counter, defaultdict
from math import comb, log2, perm

random.seed(2)


def sample_gain(x, M):
    """f(x) = log2(1 + 2^x / M), the cost of a piece's surplus x when it is sampled M times."""
    return log2(1 + 2**x / M)


def psi(x, M):
    """psi(x) = log2(min(1, 2^x) + 2^x / M), the cost of a piece with surplus x in Lemma 4."""
    return log2(min(1, 2**x) + 2**x / M)


def overcount(choices, k, typed):
    """The overcount log2(c^k / (c)_k) for k distinct children among c choices in a typed wiring; 0 otherwise."""
    if typed:
        return log2(choices**k / perm(choices, k))
    return 0


def planting():
    """Check Lemma 1 exhaustively on 40 random hash graphs with 4 nodes and 6 objects."""
    bad = 0
    runs = 0
    for trial in range(40):
        n = 4
        objects = range(6)
        # Node 0 is the root, and children have larger numbers than their parents.
        children = []
        for v in range(n):
            if v < n - 1:
                count = min(n - v - 1, random.randint(1, 2))
                children.append(sorted(random.sample(range(v + 1, n), count)))
            else:
                children.append([])
        # Each node has X possible inputs and one-bit outputs.
        # phi[v] maps (object, children's outputs) to the node's input.
        X = 3
        phi = []
        for v in range(n):
            table = {}
            for s in objects:
                for ys in itertools.product((0, 1), repeat=len(children[v])):
                    table[s, ys] = random.randrange(X)
            phi.append(table)
        # The attacker's bet O, its interior tau and its boundary F.
        O = {v for v in range(n) if random.random() < 0.5}
        tau = set()
        stack = [0] if 0 in O else []
        while stack:
            v = stack.pop()
            tau.add(v)
            stack += [u for u in children[v] if u in O]
        if tau:
            F = {u for v in tau for u in children[v]} - O
        else:
            F = {0}
        pinned = tau | F

        def evaluate(s, h, fixed=None):
            """Hash object s from the sinks up with oracles h, keeping the given outputs on the interior and boundary."""
            x = [0] * n
            y = [0] * n
            for v in reversed(range(n)):
                x[v] = phi[v][s, tuple(y[u] for u in children[v])]
                if fixed and v in pinned:
                    y[v] = fixed[v]
                else:
                    y[v] = h[v][x[v]]
            return x, y

        # weight[object, oracles] is the probability mass that planting sends to this pair.
        weight = Counter()
        for bits in itertools.product((0, 1), repeat=n * X):
            h = [bits[v * X : v * X + X] for v in range(n)]
            for s in objects:
                x, y = evaluate(s, h)
                # Objects with the same label as s: the same inputs on the interior, given the outputs y.
                same_label = [
                    r for r in objects if all(phi[v][r, tuple(y[u] for u in children[v])] == x[v] for v in tau)
                ]
                for r in same_label:
                    x2, _ = evaluate(r, h, y)
                    # Swap the two answers of each boundary oracle.
                    g = [list(z) for z in h]
                    for v in F:
                        g[v][x[v]], g[v][x2[v]] = g[v][x2[v]], g[v][x[v]]
                    if evaluate(r, g)[1][0] != y[0]:
                        bad += 1
                    weight[r, tuple(map(tuple, g))] += 1 / len(same_label)
        runs += 1
        # Uniformity: every (object, oracles) pair receives mass exactly 1.
        bad += len(weight) != 6 * 2 ** (n * X) or any(abs(w - 1) > 1e-9 for w in weight.values())
    print('planting: graphs', runs, 'bad', bad, flush=True)


def core_sample():
    """Check Lemma 4 exactly on 300 random branching wirings with 9 calls and fan-in 2."""
    worst = -9
    for trial in range(300):
        a = 2
        q = 9
        N = random.choice([3, 5, 9])
        M = random.choice([1, 2, 4, 8])
        # pi[i] is the earlier call whose name fixes the choices of call i.
        pi = [None] + [random.randint(max(0, i - 2), i - 1) for i in range(1, q)]
        # choices[i][v] is the set C_i(v) of a names.
        choices = [[random.sample(range(N), a) for v in range(N)] for i in range(q)]
        # mu holds unnormalized, skewed weights of the name sequences R.
        mu = Counter()
        skew = random.choice([0, 3, 9])
        for picks in itertools.product(range(a), repeat=q - 1):
            R = [0]
            for i in range(1, q):
                R.append(choices[i][R[pi[i]]][picks[i - 1]])
            mu[tuple(R)] += random.random() ** skew
        # A random cut: cores, and two groups among the wiring children of each core.
        is_core = [i == 0 or random.random() < 0.3 for i in range(q)]
        piece_of = {}
        for i in range(1, q):
            if is_core[pi[i]]:
                piece_of[i] = (pi[i], random.randint(0, 1))
            else:
                piece_of[i] = piece_of[pi[i]]
        pieces = defaultdict(list)
        for i in piece_of:
            pieces[piece_of[i]].append(i)
        # hit[R] accumulates mu(R) times the probability that every piece hits R.
        total = sum(mu.values())
        hit = {R: w / total for R, w in mu.items()}
        bound = 0
        for (top, _), calls in pieces.items():
            bottoms = [i for i in calls if is_core[i]]
            top_weight = Counter()
            bottoms_weight = Counter()
            piece_weight = Counter()
            for R, w in mu.items():
                top_weight[R[top]] += w
                bottoms_weight[R[top], tuple(R[i] for i in bottoms)] += w
                piece_weight[R[top], tuple(R[i] for i in calls)] += w
            for R in hit:
                b = bottoms_weight[R[top], tuple(R[i] for i in bottoms)]
                p = min(1, piece_weight[R[top], tuple(R[i] for i in calls)] / b)
                hit[R] *= b / top_weight[R[top]] * (1 - (1 - p) ** M)
            bound += log2(min(N ** len(bottoms), a ** len(calls)) + a ** len(calls) / M)
        worst = max(worst, -log2(sum(hit.values())) - bound)
    print('core and sample: max(bits-bound)', round(worst, 3), flush=True)


def cut():
    """Check the cut of Lemma 5 on random general and typed wirings that meet its hypothesis."""
    worst = -9
    cases = 0
    for trial in range(60000):
        a = random.choice([2, 3, 4, 5])
        typed = random.random() < 0.5
        w = random.uniform(12, 24)
        M = random.randint(8, 800)
        alpha = log2(a)
        t = random.uniform(max(0.3, log2(M) - 2), log2(M) + 5)
        rho = max((w + sample_gain(x, M)) / (w + x) for x in (t, t + alpha))
        t_bar = t + alpha
        half = t_bar / 2
        C = comb(a, a // 2) if typed else 1
        # The hypothesis of Lemma 5.
        if min(rho * half - sample_gain(half, M), (1 - rho) * w) < rho * log2(C):
            continue
        q = random.randint(2, 200)
        if typed:
            in_E = [random.random() < 0.3 for _ in range(q)]
        else:
            in_E = [False] * q
        # Build a wiring tree; in a typed wiring a call has at most a children, and a call in E at most a-1.
        kids = [[] for _ in range(q)]
        span = random.choice([1, 1, 2, 3, 8, 200])
        ok = True
        for i in range(1, q):
            candidates = [p for p in range(max(0, i - span), i) if not typed or len(kids[p]) < a - in_E[p]]
            if not candidates:
                ok = False
                break
            kids[random.choice(candidates)].append(i)
        if not ok:
            continue
        # Work up the wiring tree: a call is a core when the surplus below it reaches t.
        surplus = [0] * q
        cost = 0
        for v in reversed(range(q)):
            a_v = a - in_E[v]
            xs = [log2(a_v) + (-w if surplus[c] >= t else surplus[c]) for c in kids[v]]
            surplus[v] = sum(xs) - overcount(a_v, len(xs), typed)
            if surplus[v] >= t:
                # Merge groups of children, in random order, while the merged surplus stays at most t_bar.
                groups = [(x, 1) for x in xs]
                random.shuffle(groups)
                merging = True
                while merging:
                    merging = False
                    for i, j in itertools.combinations(range(len(groups)), 2):
                        if groups[i][0] + groups[j][0] - overcount(a_v, groups[i][1] + groups[j][1], typed) <= t_bar:
                            groups[i] = (groups[i][0] + groups[j][0], groups[i][1] + groups[j][1])
                            del groups[j]
                            merging = True
                            break
                guess = w if v else 0
                cost += sum(psi(x - overcount(a_v, k, typed), M) for x, k in groups) + guess
            elif v == 0:
                cost += psi(surplus[0], M)
        A = (q - 1) * alpha - max(0, sum(in_E) - 1) * log2(a / (a - 1))
        cases += 1
        bound = rho * A + (1 + C * A / t_bar) * sample_gain(0, M)
        worst = max(worst, cost - bound)
    print('cut: cases', cases, 'max(cost-bound)', worst)


planting()
core_sample()
cut()
