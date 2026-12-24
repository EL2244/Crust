# Tests two parts of the page on hash calls needed to check an object against its digest.
# Part 1 checks planting exhaustively on random hash graphs of four nodes, with the
# producer's randomness, the digest's string z and the transcript oracle G. In odd trials
# the graph and the cover depend on W, and W' is resampled with weight nu_W'(O)
# (Proposition 1). In even trials they do not (Lemma 1). It counts runs where planting
# changes the root, or where (W', H', O) does not have the law of (W, H, O).
# Part 2 hill-climbs over wirings at full-size parameters. It maximizes the cost of the
# greedy cut of Lemma 5, priced by Lemma 4, minus the bound of Lemma 5. A positive
# value would violate the lemma.
import random
import itertools
import collections
from fractions import Fraction
from math import log2, perm, comb

TRIALS = 25
NODES = 4
X_VALUES = 2
INPUTS_W = [(s, o) for s in range(4) for o in range(2)]
STEPS = 40000


def random_children_lists():
    """Draw a random acyclic graph: each node gets up to two children of larger index; the root gets at least one."""
    children = []
    for v in range(NODES):
        if v < NODES - 1:
            fewest = 0 if v else 1
            count = random.randint(fewest, min(2, NODES - v - 1))
            chosen = random.sample(range(v + 1, NODES), count)
            children.append(tuple(sorted(chosen)))
        else:
            children.append(())
    return children


def cover_law(candidate_sets, weights):
    """Return the distribution of the cover O as a Counter over the candidate sets."""
    if not sum(weights):
        weights = [1, 0, 0]
    law = collections.Counter()
    for O, weight in zip(candidate_sets, weights):
        law[O] += Fraction(weight, sum(weights))
    return law


def interior_and_boundary(children, O):
    """Return the interior tau (nodes reachable from the root inside O) and the boundary F."""
    interior = set()
    stack = [0] if 0 in O else []
    while stack:
        v = stack.pop()
        interior.add(v)
        stack += [u for u in children[v] if u in O]
    if interior:
        boundary = {u for v in interior for u in children[v]} - O
    else:
        boundary = {0}
    return interior, boundary


def evaluate(children, W, h, phi, fixed=None, kept=()):
    """Evaluate the graph from the sinks up; nodes in kept take their output from fixed."""
    x = [0] * NODES
    y = [0] * NODES
    for v in reversed(range(NODES)):
        x[v] = phi[v, W, children[v], tuple(y[u] for u in children[v])]
        if v in kept:
            y[v] = fixed[v]
        else:
            y[v] = h[v][x[v]]
    return x, y


def same_label(V, W, interior, graph_of, phi, zeta, x, y, G):
    """Check that V has the same children, inputs on the interior, and string z as W, given W's outputs y."""
    for v in interior:
        if graph_of[V][v] != graph_of[W][v]:
            return False
        if phi[v, V, graph_of[V][v], tuple(y[u] for u in graph_of[V][v])] != x[v]:
            return False
    return zeta[V, y[0], G[y[0]]] == zeta[W, y[0], G[y[0]]]


def swapped_oracle(h, boundary, x, x_new):
    """Return H': H with its values at x_v and x'_v swapped at each boundary node."""
    g = [list(row) for row in h]
    for v in boundary:
        g[v][x[v]], g[v][x_new[v]] = g[v][x_new[v]], g[v][x[v]]
    return g


random.seed(7)
bad = 0
for trial in range(TRIALS):
    depends = trial % 2
    graphs = [random_children_lists() for _ in range(2)]
    graph_of = {W: graphs[random.randrange(2) if depends else 0] for W in INPUTS_W}
    phi = collections.defaultdict(lambda: random.randrange(X_VALUES))
    zeta = collections.defaultdict(lambda: random.randrange(2))
    candidate_sets = [frozenset(v for v in range(NODES) if random.random() < 0.6) for _ in range(3)]
    base_weights = [random.randint(0, 3) + 1 for _ in candidate_sets]
    nu = {}
    for W in INPUTS_W:
        weights = [random.randint(0, 3) for _ in candidate_sets] if depends else base_weights
        nu[W] = cover_law(candidate_sets, weights)
    for G in itertools.product((0, 1), repeat=2):
        law = collections.Counter()
        for oracle_bits in itertools.product((0, 1), repeat=NODES * X_VALUES):
            h = [oracle_bits[v * X_VALUES : v * X_VALUES + X_VALUES] for v in range(NODES)]
            for W in INPUTS_W:
                x, y = evaluate(graph_of[W], W, h, phi)
                for O, pO in nu[W].items():
                    if not pO:
                        continue
                    interior, boundary = interior_and_boundary(graph_of[W], O)
                    label_class = [V for V in INPUTS_W if same_label(V, W, interior, graph_of, phi, zeta, x, y, G)]
                    Z = sum(nu[V][O] for V in label_class)
                    for V in label_class:
                        if not nu[V][O]:
                            continue
                        assert interior_and_boundary(graph_of[V], O) == (interior, boundary)
                        x_new, _ = evaluate(graph_of[V], V, h, phi, y, interior | boundary)
                        g = swapped_oracle(h, boundary, x, x_new)
                        bad += evaluate(graph_of[V], V, g, phi)[1][0] != y[0]
                        law[V, tuple(map(tuple, g)), O] += pO * nu[V][O] / Z
        mismatch = any(p != nu[V][O] for (V, _, O), p in law.items())
        total_wrong = sum(law.values()) != len(INPUTS_W) * 2 ** (NODES * X_VALUES)
        bad += mismatch or total_wrong
print('instances', TRIALS, 'bad', bad)


def greedy_cut_cost(a, typed, children, in_E, w, M, t):
    """Price the greedy cut of Lemma 5 by Lemma 4; also return A*, the wiring's bits of choice."""
    alpha = log2(a)

    def psi(x):
        return log2(min(1, 2**x) + 2**x / M)

    def choices(v, n):
        """Return log Pi_v(n), the bits of choice for n wiring children of call v."""
        if typed:
            return log2(perm(a - in_E[v], n))
        return n * alpha

    q = len(children)
    s = [0] * q
    cost = 0
    for v in reversed(range(q)):
        c = [(-w if s[u] >= t else s[u]) for u in children[v]]
        s[v] = choices(v, len(c)) + sum(c)
        if s[v] >= t:
            groups = sorted([(x, 1) for x in c])
            merged = True
            while merged:
                merged = False
                for i, j in itertools.combinations(range(len(groups)), 2):
                    if groups[i][0] + groups[j][0] + choices(v, groups[i][1] + groups[j][1]) <= t + alpha:
                        groups[i] = (groups[i][0] + groups[j][0], groups[i][1] + groups[j][1])
                        del groups[j]
                        merged = True
                        break
            cost += sum(psi(x + choices(v, n)) for x, n in groups) + (w if v else 0)
        elif v == 0:
            cost += psi(s[0])
    total_choice = sum(choices(v, len(children[v])) for v in range(q))
    return cost, total_choice


def score(parents, in_E, a, typed, w, M, t, rho, C, f0):
    """Return the cut's cost minus Lemma 5's bound, and the cost; infeasible typed wirings score -1e9."""
    q = len(parents)
    children = [[] for _ in range(q)]
    for i in range(1, q):
        children[parents[i]].append(i)
    if typed and any(len(children[v]) > a - in_E[v] for v in range(q)):
        return -1e9, 0
    cost, A = greedy_cut_cost(a, typed, children, in_E, w, M, t)
    bound = rho * A + (1 + C * A / (t + log2(a))) * f0
    return cost - bound, cost


def hill_climb(a, typed, w, M, t, q):
    """Search wirings of q calls, starting from a path, for the largest excess of cost over the bound."""
    alpha = log2(a)

    def f(x):
        return log2(1 + 2**x / M)

    rho = max((w + f(x)) / (w + x) for x in (t, t + alpha))
    C = comb(a, a // 2) if typed else 1
    f0 = f(0)
    parents = [None] + list(range(q - 1))
    in_E = [0] * q
    current = score(parents, in_E, a, typed, w, M, t, rho, C, f0)
    for it in range(STEPS):
        new_parents = parents[:]
        new_E = in_E[:]
        i = random.randrange(1, q)
        reach = random.choice((2, 9, 30))
        new_parents[i] = random.randrange(max(0, i - reach), i)
        if typed and random.random() < 0.3:
            j = random.randrange(q)
            new_E[j] ^= 1
        candidate = score(new_parents, new_E, a, typed, w, M, t, rho, C, f0)
        if candidate[0] >= current[0] - 0.02 * (1 - it / STEPS):
            parents = new_parents
            in_E = new_E
            current = candidate
    return current


# Rows: fan-in a, typed flag, w = log N, samples M, threshold t, number of calls q.
ROWS = (
    (2, 0, 17, 24, 6.3, 155),
    (3, 0, log2(88573), 26, 6.04, 99),
    (4, 0, log2(87381), 47, 6.46, 82),
    (3, 1, log2(88573), 99, 7.46, 117),
    (4, 1, log2(87381), 134, 7.62, 92),
    (2, 0, 17, 9, 6.22, 287),
)
for a, typed, w, M, t, q in ROWS:
    best = hill_climb(a, typed, w, M, t, q)
    print(a, typed, 'hill-climbed cost-bound', round(best[0], 3), 'cost', round(best[1], 2), flush=True)
