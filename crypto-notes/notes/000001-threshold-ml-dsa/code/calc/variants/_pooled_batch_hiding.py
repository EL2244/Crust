"""What an honest proof shows, and what the extractor names, in the toy of the batch proof. An observer holds the messages, the statement and two whole witnesses for it, on two keys, without their random blocks.
A play made by tells gives True if a test on the messages holds for the true witness and fails for the other. known_coins, same_pad, bare_x, bare_pads, bare_signs, bare_counters, bare_sums and twice compare a value that the messages give with a value of the witness.
leaf_values, value_outside, next_leaf and bare_h form opened values from the columns of the witness, so they confirm a witness and compute none. faulty and all_pads hold no witness, and a judge compares what they compute with the state of the honest member."""
from _pooled_batch_plays import *


class Seen:
    def __init__(v, net, fault=None, nonces=3, fitted=False):
        v.net, c = net, Cheat(net, nonces=nonces, fault=fault)
        v.c, v.h, v.s = c, c.hs[0], c.s
        a = c.one()
        v.sent = c.list(Commit(net, c.ctx[0], a)) and c.input(Commit(net, c.ctx[1], c.two(a), masks(c.s, c.d)))
        if v.sent:
            v.st, v.proof = v.h.st, c.proved[0][1]
            v.seen, v.true = verify(net, v.st, v.proof).seen, [t.long.copy() for t in v.h.trees]
            key, d = v.s.key(net.rng), c.d
            one = first(v.s, key, d)
            two = second(v.s, key, one, v.st.shifts, d)
            x = v.s.held_inputs(one, two)
            remask(v.s, one, (x[-LINKS:] + v.st.sums - np.array(v.s.sums(v.st.weights, x))) * net.has("link masks"))
            if fitted:
                fit_dithers(v.s, one, two, v.st.weights, v.st.sums)
            count(v.s, one, two)
            v.other = [one, two]
            for long in v.true + v.other:
                long.reshape(-1, 1 << LEN)[:, USED:] = 0

    def again(v):
        """A second proof on the same trees, for other summed inputs. Both send e pi + M' with one pi and one M', so their difference gives the pads."""
        if not hasattr(v, "later"):
            out = v.h.prove(digests=v.c.digests, opened=(v.c.opened + 1) % p)
            v.later = out and verify(v.net, v.h.st, out[1]).seen
            v.pads = out and mul((v.seen["w"] - v.later["w"]) % p, (v.seen["e"] - v.later["e"]).inv())
        return v.later

    def kappa(v, w, seen=None):
        half = [x - OFF[0] for x in v.s.part(w[0][1], 0)]
        half[0] += OFF[0] + v.s.least
        return fdot((seen or v.seen)["spots"], whole(half))

    def slack(v, w): return v.s.part(w[0][1], 3)[0]

    def filled(v, w):
        """The first tree, with one top entry of each short column for each opened point, solved from the opened values."""
        out, xs, d = w[0].copy(), v.seen["xs"], 1 << LEN
        for c, col in enumerate(out.reshape(-1, d)):
            col[d - len(xs):] = solve(vandermonde(xs, d)[:, d - len(xs):], v.seen["got"][0][:, c] - horner(col[:, None], xs)[:, 0])[0][:, 0]
        return out


def tells(test, **how):
    def go(net):
        v = Seen(net, **how)
        return bool(v.sent and test(v, v.true) and not test(v, v.other))
    return go


def leaf_values(v, w): return (horner(short(w[0])[2][:, None], v.seen["xs"])[:, 0] == v.seen["got"][0][:, 2]).all()
def value_outside(v, w): return joined(v.filled(w), v.seen["zs"][0]) == v.seen["vs"][0]
def next_leaf(v, w): return v.net.o.peek("leaf", context(v.net, v.c.pool, 0, 1), pack(encode(LEN, RATE, short(v.filled(w)))[v.seen["at"][0] ^ 1]), size=48) in v.proof
def same_pad(v, w): return v.seen["values"][1].const - v.seen["values"][0].const == v.kappa(w) - v.slack(w)
def bare_x(v, w): i = 2 * (TB + 1); return v.seen["X"][i] - v.seen["o"][i][1] / v.seen["o"][i][0] == v.kappa(w)
def bare_pads(v, w): x = v.seen["values"][1]; return x.const - E(v.seen["w"][min(x.terms)]) / v.seen["e"] == v.kappa(w)
def bare_signs(v, w): return (w[1][0][:16] == v.st.shifts[:16] >> (INDEX - 1)).all()
def bare_counters(v, w): return all(c % 16 == w[0][0][0] % 16 for c in v.seen["counters"])
def bare_sums(v, w): return v.s.sums(v.st.weights, np.append(v.s.held_inputs(*w)[:-LINKS], [0] * LINKS)) == v.st.sums


def known_coins(v, w):
    d = v.net.o.stream("coins", v.c.pool, v.net.o("hedge", bytes([0, 0]), v.net.o("start", v.c.pool), b"", size=32))
    return d.bytes(32) and d.bits(INDEX) == w[0][0][0] and d.bits(INDEX) == w[0][0][1]


def bare_h(v, w):
    xs, got = v.seen["level", 1]
    return (horner(matmul(np.stack(short(w[0]) + short(w[1]), 1), v.seen["factors"])[:32], xs) == got[:, :4]).all()


def twice(v, w): return v.again() and all(x.const - E(v.pads[min(x.terms)]) == v.kappa(w, k) for k in (v.seen, v.later) for x in [k["values"][1]])
def all_pads(net): v = Seen(net); return v.again() and (v.pads == v.h.trees[1].extra[1]).all()


def faulty(change):
    """A fault puts zero in place of one latent value. The error of the proof gives the value and its place."""
    def go(net):
        lost = []
        def fault(two):
            lost.append(int(two[U][2]) - 2 ** (LATENT - 1))
            two[U][2] = 2 ** (LATENT - 1)
            change(two)
        v = Seen(net, fault)
        if not v.sent:
            return False
        k, at = v.seen, matmul(ROOTS.T, eq_table(v.seen["s"]))
        unit = -k["e"] * k["sigma"] ** k["place"] * E(eq_table(k["r"])[0]) * 2**STEP * HALF**3
        return [(j, u) for j in range(N) for u in range(-32, 32) if u and unit * E(at[j]) * u == k["gap"]] == [(2, lost[0])]
    return go


def fits(net, **how):
    """Whether the solver finds coins that give the same proof, for the true witness and for the second one, and the clauses that the second one breaks."""
    v = Seen(net, **how)
    same = lambda w: refit(net, v.st, v.h.trees, v.proof, v.h.h, *w, v.h.entries(), net.has) == v.proof
    return same(v.true), same(v.other), v.s.broken(*v.other, v.st.shifts, v.st.weights, v.st.sums)


def beside(simulated, **how):
    """Two honest members, real or simulated, and a cheater whose trees are extracted."""
    def go(net):
        c = Cheat(net, honest=2, simulated=simulated)
        ready = c.run(**how), c.check(c.proof, to=1)
        return all(ready) and not c.lost() and all((a == t.long).all() for a, t in zip(c.held, c.trees))
    return go


def spoilt(i, errors=0, missing=0, words=1, value=0, passes=False):
    """The extractor on a tree with false leaves, missing leaves, more code words or a false value. It gives whether it named the columns, the size of its list, and whether the proof passed. Without passes the cheater makes no proof, and the third value is None."""
    def go(net):
        c, n = Cheat(net), 1 << LEN + RATE
        def tree(long, extra=()):
            word, good = encode(LEN, RATE, short(long) + [v[:, k] for v in extra for k in range(4)]), np.ones(n, bool)
            bad = net.rng.permutation(n)[:errors + missing]
            word[bad], good[bad] = c.d.fs(len(bad), word.shape[1]), False
            for k in range(1, words):
                at = np.arange(100 + 624 * k, 724 + 624 * k)
                word[at, 0] = (word[at, 0] + k * horner(vanish(points(LEN, RATE)[:100], 1 << LEN)[:, None], points(LEN, RATE)[at])[:, 0]) % p
            leaves = [pack(r) for r in word]
            made = Tree(net.o, c.ctx[i], leaves, [net.rng.bytes(48) if x in gone else net.o("leaf", c.ctx[i], leaves[x], size=48) for gone in [set(bad[errors:].tolist())] for x in range(n)])
            c.good = good
            return Commit(net, c.ctx[i], long, extra, word, joined(long, outside(net, c.ctx[i], made.root)) + value, made)
        a = c.one()
        c.list(tree(a) if i == 0 else Commit(net, c.ctx[0], a))
        b, extra = c.two(a), masks(c.s, c.d)
        c.input(tree(b, extra) if i else Commit(net, c.ctx[1], b, extra))
        named = c.held[i] is not None and bool((c.held[i] == c.trees[i].long).all())
        return named, c.sizes[i], c.check(prove(net, c.st, c.trees, want=c.good, budget=1 << 22)[0]) if passes else None
    return go
