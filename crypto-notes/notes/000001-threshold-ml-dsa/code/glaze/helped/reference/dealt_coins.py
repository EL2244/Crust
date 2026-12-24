"""Section 6 of specs/glaze-helped-dealt.md: the engine for the coins on dealt bits, at all signers and the coordinator."""
from functools import reduce
from itertools import combinations
from math import comb

import numpy as np

from base import H, Stream, cut, le, xor
from binary import (MUL, THETA, add, coefficients, flip, lagrange, lagrange_in_L, mul, node, parse, planes, power, read, scale, tensor,
                    tensor_sum, trace_of_product, travel, weights)
from circuit import ROUNDS, circuit, coin, counts
from deals import Binary, joins, sets, wedge

OWNED, PLAIN, WHOLE = range(3)
up = lambda x, y: -(-x // y)
pack = lambda *bits: np.packbits(np.concatenate([x.ravel() for x in bits]), bitorder="little").tobytes()
unpack = lambda data, count: np.unpackbits(np.frombuffer(data, np.uint8), count=count, bitorder="little")


def pool_draw(own, pid, i, e, x):
    """Draw' of section 9."""
    return H("draw", own, pid, le(i, 2), bytes([e]), x)


def calls(T, s, units, dealer):
    """The part, the count of units, and s places followed by the next place, for each call in order."""
    for part, (Q, most) in enumerate(zip(units, (64, 12, 64))):
        shift = units[PLAIN] % T if part == WHOLE else 0
        for count, first in [(Q // T + (r < Q % T), r + shift) for r in range(T)] if part else [(Q, dealer + 1)]:
            for done in range(0, count, most):
                yield part, min(most, count - done), [(first + i) % T for i in range(s + 1)]


def deal(k, pid, dealer, sizes):
    """The dealing, and for each part three arrays by member, number and column: drafts with the own point, what is read, and what is open.
    Column j + 1 serves place j, and column 0 holds the value at 0 among the drafts."""
    T, f, a, s = k.r.T, k.r.f, k.r.a, k.r.T - k.r.f - 2
    w, others = comb(s, a - 1), [j for j in range(T) if j != dealer]
    plan = list(calls(T, s, [up(x, w) for x in sizes], dealer))
    lanes = [n * (5 if part == PLAIN else 1) for part, n, _ in plan]
    groups = ([dealer, *(others[x] for x in B)] for B in sets(T - 1, a))
    bits = np.array([unpack(Stream("dealt-deal", k.sigma(G), G, pid + le(dealer, 2)).read(up(5 * sum(lanes), 8)), None) for G in groups])
    dealing, parts, start = [], ([], [], []), 0
    for (part, n, places), width in zip(plan, lanes):
        U = [places[s] if u == dealer else u for u in places[:s]]
        D, drafts = wedge(Binary, T, f, dealer, U, a, bits[:, start:start + 5 * width].reshape(-1, 5, width).transpose(2, 0, 1))
        reads, shown = np.zeros_like(drafts), np.zeros_like(drafts)
        if a <= s:
            at, sign = joins(s, a)
            reads[:, :, np.add(U, 1)] = D[:, at] * (sign != 0)
            shown[:, :, np.add(places[:s], 1)], shown[:, :, places[s] + 1] = sign != 0, part != OWNED
        dealing.append(planes(D.T).swapaxes(0, 1))
        parts[part].append(np.array([drafts, reads, shown], np.uint8).reshape(3, -1, n, w, T + 1).swapaxes(2, 3).reshape(3, -1, w * n, T + 1))
        start += 5 * width
    parts = [np.concatenate(x, 2)[:, :, :size] for x, size in zip(parts, sizes)]
    for drafts, reads, _ in parts[:WHOLE]:
        high = drafts[:, :, :1] & 30
        dealing.append(planes(high).swapaxes(0, 1)[:, 1:])
        drafts[:, :, [0, dealer + 1]] ^= high
        reads[:, :, np.add(others, 1)] ^= high
    return pack(*dealing), parts


def bit_slice(x, shown):
    assert not (x & 1)[shown == 0].any()
    return pack(planes(x)[0, shown == 1], planes(x)[1:])


def whole_slice(x, shown):
    assert not x[shown == 0].any()
    return pack(planes(x)[:, shown == 1])


class Weights:
    def __init__(w, coins): w.coins, w.low = coins, read(coins, 1024)

    def __call__(w, count, rows=1):
        """The weights of a list, row by row, where each chunk takes one alpha_a for each row."""
        high, b = read(w.coins, rows * up(count, 1024)).reshape(-1, rows, 5), np.arange(count)
        return mul(high[b // 1024].swapaxes(0, 1), w.low[b % 1024]).reshape(-1, 5)


class Rounds:
    """Messages, replies, MACs, pads and the chain. to holds the last replies."""

    def __init__(e, meter, k, pid, to): e.meter, e.k, e.T, e.g, e.to, e.r = meter, k, k.r.T, pid, to, 0
    def others(e, j): return [v for v in range(e.T) if v != j]

    def send(e, first, back, entries=None, tag=None, words=None, taken=None):
        """A message is first, an entry and MACs, and a reply is back, the entries of the others and a MAC. tag holds label, byte, name and test.
        The words of the MAC from j for v are the entry of j, or words(j, v) at the sender and taken(j, v) at the receiver."""
        entries = entries or [b""] * e.T
        mac = lambda j, v, x: H(tag[0], e.k.sigma((j, v)), bytes([tag[1]]), tag[2], le(j, 2), le(v, 2), x).read(32)
        macs = [[mac(j, v, words(j, v) if words else entries[j]) for v in e.others(j)] if tag else [] for j in range(e.T)]
        e.meter.round(range(e.T), e.to, [x + y + b"".join(z) for x, y, z in zip(first, entries, macs)])
        toward = lambda v: reduce(xor, (macs[j][v - (v > j)] for j in e.others(v))) if tag else b""
        e.to = [back[v] + b"".join(entries[j] for j in e.others(v)) + toward(v) for v in range(e.T)]
        for v, x in enumerate(e.to if tag else []):
            size, x = len(entries[v]), x[len(back[v]):]
            seen = (taken(j, v) if taken else x[size * i:size * i + size] for i, j in enumerate(e.others(v)))
            assert x[-32:] == reduce(xor, map(mac, e.others(v), [v] * e.T, seen)), tag[3]

    def chain(e, sums, listed):
        e.coins = H("dealt-chain", le(e.r, 2), e.g, sums, listed)
        e.g = e.coins.read(64)

    def terms(e, terms, keep, entries=None, *more):
        """A round with packed terms under pads, where keep marks the bits that hold a value. It gives the sums."""
        e.r += 1
        for j, l in combinations(range(e.T), 2):
            pad = Stream("dealt-pad", e.k.sigma((j, l)), (j, l), le(e.r, 2) + e.g).read(len(keep))
            terms[j], terms[l] = xor(terms[j], pad), xor(terms[l], pad)
        terms = [bytes(a & b for a, b in zip(x, keep)) for x in terms]
        sums = reduce(xor, terms)
        e.send(terms, [sums] * e.T, entries, *more)
        e.chain(sums, b"".join(entries or []))
        return sums


def engine(meter, k, pid, listed, n_b, K, fresh):
    """Runs all rounds from the list of Name on, with the fresh bytes of the notes by place. It gives the last replies, which are not yet
    sent, each d, dig, the bits by owner, and their points by owner, number and place."""
    T, f, nE, n = k.r.T, k.r.f, k.r.nE, n_b * K
    places, L, e = range(T), weights(T), Rounds(meter, k, pid, listed)
    kept, products = counts(nE, T)
    levels = next(l for l in range(99) if 8**l >= products * n + 3)
    blocks = [up(products * n + 3, 8**(levels - 1))] + [8] * (levels - 1)
    P, wholes = (94 + nE + kept) * n, 51 * (sum(2 * b - 2 for b in blocks) + 11)
    at = lambda x, point: add([scale(w, v) for w, v in zip(lagrange(range(1, f + 2), point), x)])
    fits = lambda x: all((at(x, j + 1) == x[j]).all() for j in range(f + 1, T))

    # Round 1: dealings and slices
    dealings, parts = zip(*(deal(k, pid, i, (13 * n + 13 * n_b + 160, up(P, 5 * (T - f)), up(wholes, T - f))) for i in places))
    owned, plain, whole = (np.array(x).swapaxes(0, 1) for x in zip(*parts))
    x_o = np.array([[power(i + 1, o) for i in places] for o in range(T - f)])
    picks = planes(MUL[x_o[:, :, None], 1 << np.arange(5)]).swapaxes(0, 1).reshape(-1, T, 5) == 1
    drawn = [np.concatenate([add(x[pick]) for pick in picks])[:P] for x in plain[:2]] + [np.tile(plain[2, 0, 0], (len(picks), 1))[:P]]
    whole = [np.concatenate([add(MUL[row[:, None, None], x[:, 0]]) for row in x_o]) for x in whole[:2]] + [np.tile(whole[2, 0, 0], (T - f, 1))]
    whole = [x[:wholes] for x in whole]
    slices = {(i, j): bit_slice(owned[1, i, 0, :, j + 1], owned[2, i, 0, :, j + 1]) for i in places for j in e.others(i)}
    rest = [bit_slice(drawn[1][:, j + 1], drawn[2][:, j + 1]) + whole_slice(whole[1][:, j + 1], whole[2][:, j + 1]) for j in places]
    e.send(dealings, [b"".join(slices[i, j] for i in e.others(j)) + rest[j] for j in places], None, ("dealt-join", 0, pid, "(M1)"))
    e.r, first = 1, e.to
    e.chain(b"", b"")
    owned, drawn, whole = (owned[0] ^ owned[1])[:, 0], drawn[0] ^ drawn[1], whole[0] ^ whole[1]
    own, fair = owned[:, :, 0], drawn[:(94 + nE) * n, 0].reshape(-1, n)
    owned, drawn, whole = owned[:, :, 1:], drawn[:, 1:], whole[:, 1:]
    elements = coefficients(whole.T.reshape(T, -1, 51))
    wires = drawn.T.reshape(T, -1, n).swapaxes(0, 1)

    # Rounds 2 to 26: the circuit, with notes, the first echo and the test of form
    run = circuit(wires[:94 + nE], owned[:, :13 * n].reshape(T, n, 13, T).transpose(0, 2, 3, 1), k.r.far)
    masks, new, shown, d = iter(wires[94 + nE:]), None, [], []
    for r in range(2, ROUNDS + 2):
        outputs = run.send(new)
        rest = np.array([linear ^ (next(masks) if masked else 0) for _, linear, masked in outputs])
        forms = rest ^ np.array([add([0 * rest[0]] + [MUL[x, y] for x, y in pairs]) for pairs, _, _ in outputs])
        more = ()
        if r == 2:
            more = [H("dealt-note", pool_draw(k.sigma((j,)), pid, j, 11, fresh[j]).read(32)).read(32) for j in places],
        if r == 3:
            taken = lambda j, v: first[v][sum(len(slices[i, v]) for i in e.others(v) if i < j):][:len(slices[j, v])]
            more = None, ("dealt-echo", 1, e.g, "(M2)"), lambda j, v: slices[j, v], taken
            weigh = Weights(e.coins)
            lists = [*owned, drawn, whole[:-51]]
            w, x = np.concatenate([weigh(len(x)) for x in lists]), np.concatenate(lists)
            form = np.array([add(scale(1 << np.arange(5), tensor_sum(w, x[:, j]))) ^ elements[j, -1] for j in places])
        if r == 4:
            more = cut(travel(form), 32), ("dealt-list", 1, e.g, "(M3)")
            assert fits(form), "(M4)"
        count = len(outputs) * n
        sums = e.terms([pack(MUL[L[j]][forms[:, j]] & 1) for j in places], pack(np.ones(count, np.uint8)), *more)
        reply = unpack(sums, count).reshape(-1, 1, n)
        new = [x ^ y ^ linear for x, y, (_, linear, _) in zip(reply, rest, outputs)]
        shown += zip((pairs for pairs, _, _ in outputs), rest, reply[:, 0])
        d += [x[0] for x, (_, _, masked) in zip(reply, outputs) if not masked]
    d = [int(x) for x in 2**np.arange(13) @ np.array(d)]
    rho = own[:, :13 * n].reshape(T, n, 13) @ 2**np.arange(13)
    assert d == [(coin(x.tolist(), k.r.far) + int(y.sum())) % 2**13 for x, y in zip(fair.T, rho.T)], "d is the coin plus the masks"

    # The batch
    weigh, lists = Weights(e.coins), [*owned, drawn]
    w = np.array([weigh(n) for _ in shown])
    rows = np.concatenate([w.reshape(-1, 5)] + [weigh(len(x), 4) for x in lists])
    linear = np.concatenate([MUL[THETA[0]][x.T] for _, x, _ in shown] + [MUL[THETA[c]][x] for x in lists for c in range(1, 5)])
    X, Y = np.zeros((2, T, blocks[0] * 8**(levels - 1), 5, 5), np.uint64)
    end = products * n
    X[:, :end] = np.concatenate([tensor(v, MUL[THETA[0]][x]) for v, (pairs, _, _) in zip(w, shown) for x, _ in pairs], 1)
    Y[:, :end] = tensor(node(1), np.concatenate([y for pairs, _, _ in shown for _, y in pairs], 1))
    X[:, end], Y[:, end] = [tensor_sum(rows, linear[:, j]) for j in places], tensor(node(1), 1)
    X[:, end + 1], Y[:, end + 2] = flip(elements[:, -11:-6]), flip(elements[:, -6:-1])
    Z = add(w[np.array([x for _, _, x in shown]) == 1])

    # The levels
    for b in blocks:
        X, Y = X.reshape(T, b, -1, 5, 5), Y.reshape(T, b, -1, 5, 5)
        mu, elements = elements[:, :2 * b - 2], elements[:, 2 * b - 2:]
        value = lambda V, m: add([scale(x, v) for x, v in zip(lagrange(range(b), m), V) if x])
        terms = [travel([add(trace_of_product(L[j], value(X[j], m), value(Y[j], m))) ^ scale(L[j], mu[j, m - 1]) for m in range(1, 2 * b - 1)])
                 for j in places]
        G = parse(e.terms(terms, (b"\xff" * 31 + b"\x7f") * (2 * b - 2))) ^ mu
        G = np.concatenate([(Z ^ add(G[:, :b - 1], 1))[:, None], G], 1)
        s = read(e.coins, 1)[0]
        assert not (s == node(np.arange(15))).all(1).any(), "(M5)"
        X, Y = (np.array([add(mul(lagrange_in_L(b, s)[:, None, None], v)) for v in V]) for V in (X, Y))
        Z = add(mul(lagrange_in_L(2 * b - 1, s), G), 1)

    # The second echo and the last lists
    e.send([b""] * T, [b""] * T, None, ("dealt-echo", 2, e.g, "(M6)"))
    last = np.concatenate([flip(X[:, 0]), flip(Y[:, 0]), Z[:, None]], 1)
    e.send([b""] * T, [b""] * T, cut(travel(last), 352), ("dealt-list", 2, e.g, "(M7)"))
    assert fits(last), "(M8)"
    v = at(last, 0)
    assert (trace_of_product(1, flip(v[:5]), flip(v[5:10])) == v[10]).all(), "(M9)"
    return e.to, d, e.g, own, owned
