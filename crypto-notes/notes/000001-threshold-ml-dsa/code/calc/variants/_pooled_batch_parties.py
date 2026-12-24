"""Parties of the toy of the batch proof: List, Toss, Input, Prove and Check on messages (specs/glaze-pooled-proof.md, section 6).
The engine and the check on MACs are ideal: each party gets shares of masks, and one call says whether four sums on the shared inputs are zero. So there are no pads of pairs and no steps after Check. The hedge of the coins holds no own key."""
import _inputs_kit as kit
from _pooled_batch_argument import *


class Net(kit.Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.o, n.masks = Oracle(seed), {}

    def has(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def session(n, s, members):
        pool = n.rng.bytes(64)
        n.masks[pool] = {i: n.rng.integers(0, p, s.inputs) for i in members}
        return pool

    def zero(n, s, pool, weights, opened, sums):
        return all((a - sum(t[k] for t in sums)) % p == 0 for k, a in enumerate(s.sums(weights, (opened + sum(n.masks[pool].values())) % p)))


def after(net, view, *parts): return net.o("view", view, b"".join(parts))
def pledge(net, pool, party, secret): return net.o("toss-commit", pool, bytes([party]), secret)


def shifts(net, view, party):
    d = net.o.stream("shifts", net.o("toss", view), bytes([party]) if net.has("party in shifts") else b"")
    return np.array([d.bits(INDEX) for _ in range(ROWS)])


def link(net, s, view):
    d = net.o.stream("link", view)
    return d.fs(LINKS, s.nonces), d.fs(LINKS, N), d.fs(LINKS, s.inputs - s.nonces * N - LINKS)


def remask(s, one, values):
    for k in range(LINKS):
        one[1][PLACE[s.at(5, k) + np.arange(len(s.ranges[5]))]] = split(s.ranges[5], int(values[k]))


class Member(kit.Party):
    """An honest party, or the simulator in its place."""

    def __init__(m, net, pool, s, me, members, simulated=False, fault=None):
        super().__init__(net, me)
        m.pool, m.s, m.me, m.members, m.simulated, m.fault = pool, s, me, members, simulated, fault
        m.key, m.place, m.turn, m.view = s.key(net.rng), members.index(me), 0, net.o("start", pool)

    def enter(m, turn, *lists):
        due, m.turn = m.turn, None
        if any(len(x) != len(m.members) for x in lists):
            raise kit.Refused("fields")
        if due != turn:
            m.need(**{"one_proof_a_commitment" if turn == 3 else "order": False})

    def coins(m, turn): return m.net.o.stream("coins", m.pool, m.net.o("hedge", bytes([m.me, turn]), m.view, m.fresh() if m.keeps("fresh seeds") else b"", size=32))
    def entries(m): return RANDOM * m.keeps("random blocks") if m.keeps("random entries past the positions") else POSITIONS

    @kit.step()
    def list(m):
        m.enter(0)
        d, ctx = m.coins(0), context(m.net, m.pool, m.me, 1)
        m.secret = d.bytes(32)
        if m.simulated:
            m.trees = [Blank(m.net, ctx, d)]
        else:
            one = first(m.s, m.key, d)
            if not m.keeps("uniform indices"):
                one[0] = 0
            if not m.keeps("link masks"):
                remask(m.s, one, [0] * LINKS)
            blind(one, d, m.entries())
            m.trees = [Commit(m.net, ctx, one)]
        m.own, m.turn = m.trees[0].listed + pledge(m.net, m.pool, m.me, m.secret), 1
        return m.own

    @kit.step("entries")
    def toss(m, entries):
        m.enter(1, entries)
        m.need(own_entry=entries[m.place] == m.own)
        m.lists, m.view, m.turn = [entries], after(m.net, m.view, *entries), 2
        return m.secret

    @kit.step("secrets")
    def input(m, secrets):
        m.enter(2, secrets)
        m.need(own_secret=secrets[m.place] == m.secret, secrets_open=lambda: all(pledge(m.net, m.pool, i, x) == e[48:] for i, x, e in zip(m.members, secrets, m.lists[0])))
        m.tossed = m.view = after(m.net, m.view, *secrets)
        d, ctx, s = m.coins(2), context(m.net, m.pool, m.me, 2), m.s
        if m.simulated:
            m.trees.append(Blank(m.net, ctx, d))
            m.inputs, m.draw = d.fs(s.inputs), d
        else:
            one = m.trees[0].long
            two = second(s, m.key, one, shifts(m.net, m.view, m.me), d)
            if m.fault:
                m.fault(two)
            m.need(range_verdict=count(s, one, two, looks(m.net), m.net.has("tags")))
            blind(two, d, m.entries())
            m.trees.append(Commit(m.net, ctx, two, masks(s, d, m.keeps)))
            m.inputs = s.held_inputs(one, two)
        m.turn = 3
        return m.trees[1].listed, (m.inputs - m.net.masks[m.pool][m.me]) % p

    def statement(m, s, place, sums, lists, given=None):
        party = m.members[place]
        given = shifts(m.net, m.tossed, party) if given is None else given
        return Statement(s, m.pool, party, m.view, given, m.weights, sums, [lists[0][place][:48], lists[1][place]])

    @kit.step("digests", "opened", "weights?")
    def prove(m, digests, opened, weights=None):
        m.enter(3, digests)
        m.need(own_digest=digests[m.place] == m.trees[1].listed)
        m.lists, m.opened, m.view = m.lists[:1] + [digests], opened, after(m.net, m.view, *digests, pack(opened))
        m.weights = link(m.net, m.s, m.view) if m.keeps("weights formed") or weights is None else weights
        m.sums = m.s.sums(m.weights, m.inputs)
        st = m.st = m.statement(m.s, m.place, m.sums, m.lists)
        if m.simulated:
            proof = simulate(m.net, st, m.trees, m.draw)
        else:
            proof, ch = prove(m.net, st, m.trees)
            m.h = ch.seen["h"]
            m.need(own_test=ch.good)
        m.turn = 4
        return m.sums, proof

    @kit.step("sums", "proofs", "lists?", "shifts?", "shape?")
    def check(m, sums, proofs, lists=None, shifts=None, shape=None):
        m.enter(4, sums, proofs)
        m.need(own_sums=sums[m.place] == m.sums, sums_below_p=all(0 <= t < p for four in sums for t in four))
        lists = m.lists if m.keeps("kept digests") or lists is None else lists
        shifts = None if m.keeps("shifts formed") else shifts
        s = m.s if m.keeps("shape formed") or shape is None else Setup(m.s.nonces, m.s.kinds, *shape)
        for place in range(len(m.members)):
            if place != m.place and m.keeps("each proof"):
                ch = verify(m.net, m.statement(s, place, sums[place], lists, shifts), proofs[place])
                if not ch.good:
                    raise kit.Refused(ch.why[0])
        m.need(four_sums=lambda: m.net.zero(m.s, m.pool, m.weights, m.opened, sums))
        return "ready"


class Cheat:
    """A corrupt member with the coordinator, beside honest members. It reads only messages, and the game extracts its trees when a list is accepted."""

    def __init__(c, net, honest=1, nonces=3, **how):
        c.net, c.s, c.me = net, Setup(nonces), honest
        c.members = list(range(honest + 1))
        c.pool = net.session(c.s, c.members)
        c.hs, c.key, c.d = [Member(net, c.pool, c.s, i, c.members, **how) for i in range(honest)], c.s.key(net.rng), net.o.stream("cheater", net.rng.bytes(32))
        c.ctx, c.secret, c.trees, c.held, c.sizes = [context(net, c.pool, c.me, i) for i in (1, 2)], net.rng.bytes(32), [None, None], [], []

    def read(c, i, listed):
        got, size = extract(c.net.o, c.ctx[i], listed, (2, WIDE)[i] * PARTS, (2 * PARTS, WIDE * PARTS + 12)[i], lambda x, r: outside(c.net, x, r))
        c.held.append(got)
        c.sizes.append(size)

    def one(c, change=None):
        one = first(c.s, c.key, c.d)
        if change:
            change(one)
        blind(one, c.d)
        return one

    def two(c, one, change=None, index=None, counts=None):
        two = second(c.s, c.key, one, c.shifts, c.d, index)
        if change:
            change(two)
        two %= p
        count(c.s, one, two, looks(c.net))
        if counts:
            counts(two)
        blind(two, c.d)
        return two

    def list(c, tree=None, listed=None, secret=None):
        """List and Toss. secret() may pick another secret after the honest ones."""
        c.trees[0] = tree
        c.theirs = [h.list() for h in c.hs]
        c.entries = c.theirs + [(tree.listed if listed is None else listed(c.theirs)) + pledge(c.net, c.pool, c.me, c.secret)]
        c.secrets = [h.toss(entries=c.entries) for h in c.hs]
        c.read(0, c.entries[-1][:48])
        c.view = after(c.net, c.net.o("start", c.pool), *c.entries)
        return None not in c.secrets and c.toss(c.secrets + [secret(c) if secret else c.secret])

    def toss(c, secrets):
        """The request of Input with these secrets, on the view after the last list."""
        c.secrets, c.view = secrets, after(c.net, c.view, *secrets)
        c.tossed, c.shifts = c.view, shifts(c.net, c.view, c.me)
        c.second = [h.input(secrets=secrets) for h in c.hs]
        return None not in c.second

    def input(c, tree=None, inputs=None, listed=None, weights=None):
        """Input and the honest proofs."""
        c.trees[1], c.inputs = tree, c.s.held_inputs(c.trees[0].long, tree.long) if inputs is None else inputs % p
        c.digests = [x[0] for x in c.second] + [tree.listed if listed is None else listed]
        c.opened = (sum(x[1] for x in c.second) + c.inputs - c.net.masks[c.pool][c.me]) % p
        c.read(1, c.digests[-1])
        c.view = after(c.net, c.view, *c.digests, pack(c.opened))
        c.weights, c.proved = weights or link(c.net, c.s, c.view), [h.prove(digests=c.digests, opened=c.opened, weights=weights) for h in c.hs]
        c.st = Statement(c.s, c.pool, c.me, c.view, c.shifts, c.weights, c.s.sums(c.weights, c.inputs), [c.entries[-1][:48], c.digests[-1]])
        return None not in c.proved

    def check(c, proof, to=0, theirs=None, **more):
        """True if the honest member calls the pool ready."""
        proved = theirs or c.proved
        return c.hs[to].check(sums=[x[0] for x in proved] + [c.st.sums], proofs=[x[1] for x in proved] + [proof], **more) == "ready"

    def lost(c):
        """True if the extractor named nothing, or values that break the relation or differ from the inputs."""
        if any(x is None for x in c.held):
            return True
        return bool(c.s.broken(*c.held, c.shifts, c.weights, c.st.sums)) or (c.s.held_inputs(*c.held) != c.inputs)[:-LINKS].any()

    def run(c, one=None, two=None, counts=None, index=None, inputs=None, false=None, site=None, sent=None, true=False, **more):
        """A pool with these changes of columns, and a prover that tries to close its gap at the site."""
        a = c.one(one)
        if not c.list(Commit(c.net, c.ctx[0], a)):
            return False
        b = c.two(a, two, index and index(a), counts)
        x = c.s.held_inputs(a, b)
        if not c.input(Commit(c.net, c.ctx[1], b, masks(c.s, c.d, false=false)), x if inputs is None else inputs(x)):
            return False
        if true:
            c.st.sums = c.s.sums(c.weights, x)
        c.proof, c.ch = prove(c.net, c.st, c.trees, site, false=false and false[1])
        return c.check(sent(c.proof) if sent else c.proof, **more)
