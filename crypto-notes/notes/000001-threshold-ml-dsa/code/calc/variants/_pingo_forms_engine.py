"""The engine of proofs/pingo-coin.md on messages, for the plays of pingo_forms_inputs.py in which the engine decides the outcome."""
import _coin_inputs as coin
from _pingo_forms_parts import np
from _shared_coin import ROUNDS, weight_at


class Engine(coin.Signer):
    """The part of signer s in the engine, under all rules of the engine. It reads the seeds, the name, the turns and the numbers of attempts that s formed in step 1.
    Fair bits and masks of places lie at the number of their attempt in one stream (specs/pingo.md, section 6). Two choices matter only once a rule of Table A is dropped.
    Wires and values d stand block by block, or at the numbers if net.how names "wires". A signer has one mask for its score, or one in each of its slots if net.how names "slots"."""

    def __init__(e, s, numbers, far, rank=None, seeds=None):
        super().__init__(s.net, s.i, None, s.corrupt)
        e.view, e.numbers, e.T, e.f, e.K, e.j, e.pid = s.view, numbers, len(s.S), s.f, sum(s.sizes), s.me if rank is None else rank, s.pid
        e.chain, e.far, e.form, e.plan, e.turns = s.d["chain"], far, "merged", [], s.turns
        e.sets, e.pairs, e.reads = seeds or s.view.seed, s.view.pair, range(e.K) if "wires" in s.net.how else numbers
        e.phi, e.L = {U: weight_at(e.j, 0, (0,) + U) for U in e.sets}, weight_at(0, e.j, range(1, e.T + 1))

    def keeps(e, rule): return not e.corrupt
    def forms(e, rule): return True

    def rows(e, kind, r, count, at):
        size = -(-e.K // 8)
        get = e.read(kind, r, count * size, at)
        return e.point(lambda *x: coin.unpack(get(*x), None).reshape(count, 8 * size)[:, list(e.reads)])

    def masks(e, slot):
        """Points of the 13 bits behind the mask of the score in this slot, for each attempt. Steps 7 to 9 read the bits of the first slot of a signer."""
        v = e.view
        bits = lambda b, A, size, a: lambda *x: coin.unpack(v.st(x, "bit", (v.pid, b), 2 * len(A) * size), None).reshape(size, len(A), 16)[:, a, :13].T
        out = np.concatenate([e.point(bits(b, A, size, slot if "slots" in e.net.how else A.index(A[slot])), v.place[A[slot]]) for b, (A, size) in enumerate(zip(v.turns, v.sizes))], axis=1)
        if "wires" in e.net.how:
            placed = np.zeros_like(out)
            for k, at in enumerate(e.numbers):
                placed[:, at] = out[:, k]
            return placed
        return out

    def drawn(e): return coin.wires(e.rows("fair", 0, 94 + e.chain, 0), [e.masks(a) for a in range(len(e.turns[0]))], e.chain, e.K)
    def begin(e): return e.send(dict(r=1, g=e.pid, w=e.drawn(), shown=[], rows=[], at=(94 + e.chain) * -(-e.K // 8)))


def in_order(net, numbers, d):
    """The value d of each attempt."""
    return {x: int(d[at if "wires" in net.how else r]) for r, (x, at) in enumerate(numbers.items())}


def relay(who, count, slots, chain, far):
    """The coordinator adds the messages of the signers in who, by place, round by round. Gives the values d that its replies show, or None if a signer stops."""
    sent, d, r, places = {j: x.coin_round() for j, x in who.items()}, np.zeros(count, int), 1, coin.names(slots, chain, far)
    while None not in sent.values() and True not in sent.values():
        if isinstance(sent[1], dict):
            reply = {v: coin.add(*[m[v] for j, m in sent.items() if j != v]) for v in who}
        else:
            reply = dict.fromkeys(who, coin.add(*sent.values()))
        if 13 <= r <= ROUNDS:
            d += coin.unpack(reply[1], len(places[r - 1]) * count)[-count:].astype(int) << r - 13  # the open place comes last
        sent, r = {j: x.coin_round(reply=reply[j]) for j, x in who.items()}, r + 1
    return None if None in sent.values() else d


def true_coins(lead, numbers, far):
    """For the judges: the coin E at each number, by its definition, from all set seeds."""
    e = Engine(lead, list(numbers.values()), far, 0, {U: x for p in lead.who.values() for U, x in p.view.seed.items()})
    return dict(zip(e.reads, map(int, coin.coins(e.drawn(), e.chain, far)[0])))
