"""Limits 1 and 2 of the engine for the coins of Pingo, and further plays for four rows of Table 4 (proofs/pingo-coin.md, section 8).

Run: python3 shared_coin_limits.py   (about three minutes)

The parties are those of shared_coin_inputs.py: true sizes, packed bits, dealt stores, and SHAKE256 for all hashes.
A move reads messages and the stores of cheaters 1 and 2, unless its line names other stores. The limits keep all rules and leave the model. Each line has a control in which the move must fail.
Grants: bytes of step 1 that repeat, where a line says so; a pool that the judge picks, in reread and guessed; and 96 true bits, in guessed.
"""
import sys

from shared_coin_inputs import *
from _inputs_kit import Net

value = lambda bits: sum(np.asarray(b).astype(int) << l for l, b in enumerate(bits))
truth = lambda p: coins(p.judge.first, p.judge.chain, p.judge.far)


def pair(text, move, control, drop=()):
    """move and control are lists of plays. All plays of move run with the rules in drop left out and must work, and no play of control may work."""
    won, lost = [bool(x(Net(n, drop))) for n, x in enumerate(move)], [bool(x(Net(n))) for n, x in enumerate(control)]
    check("%s: %d of %d; control %d of %d" % (text, sum(won), len(won), sum(lost), len(lost)), all(won) and not any(lost))


def held(row, stores_of, forge):
    """The adversary holds the named stores and plays those of them that sign. It reads all coins and masks, or with forge it passes a d of its choice."""
    def play(net):
        stores = key(net, row)
        spy, want = thief(net, stores, stores_of), net.rng.integers(0, 2, (13, 16), dtype=np.uint8)
        p = Pool(net, stores, FIVE, (16,), stores_of, readers=[spy])

        def move(p, reply):
            if 13 <= p.r <= ROUNDS:
                reply.update(dict.fromkeys(reply, pack(want[p.r - 13])))
            if p.last:
                reply.update({v: add(reply[v], times(spy.blind(spy.st["g"], v), spy.st["delta"]).tobytes()) for v in p.honest})
        if forge:
            return p.run(move) == p.honest and p.false() and all((p.who[v].passed[0] == value(want)).all() for v in p.honest)
        return p.run() == p.honest and all((x == p.judge.first[n]).all() for n, x in spy.first.items())
    return play


def later(stores_of):
    """A pool with no cheater passes. Then stores leak, and the reader has the request and the list."""
    def play(net):
        p = pool(net, 16, corrupt=())
        if len(p.run()) < 5:
            return False
        spy = thief(net, p.stores, stores_of)
        spy.name_pool(**p.ask(0)), spy.start(strings=p.strings)
        return (coins(spy.first, 12, 21)[0] == truth(p)[0]).all()
    return play


def reborn(p, repeat):
    """The same request after a restart. The bytes of step 1 repeat at the signers in repeat."""
    who = {r: thief(p.net, p.stores, C, r) if x.corrupt else Signer(p.net, r, p.stores[r]) for r, x in p.who.items()}
    for r in repeat:
        who[r].stuck = p.strings[r - 1]
    return Pool(p.net, p.stores, p.S, p.blocks, who=who)


def replay(repeat):
    """Signer 3 gets the old list and the old replies, and passes again on the old name, which fixes the masks."""
    def play(net):
        p, log = pool(net, 8), []
        p.run(lambda p, reply: log.append(reply[3]))
        x = reborn(p, repeat).who[3]
        if x.start(strings=p.strings) is None:
            return False
        [x.take(reply=e) for e in log]
        return x.passed and x.pid == p.who[3].pid and (x.passed[0] == p.who[3].passed[0]).all()
    return play


def changed(repeat):
    """The share of 400 hidden bits that the messages of round 2 give after a true and after a changed reply, summed over the signers in repeat."""
    net = Net(0)
    stores, sums = key(net, "5 of 5"), []
    part = {j: thief(net, stores, C, j) for j in (0, *repeat)}
    p = Pool(net, stores, FIVE, (400,), readers=part.values())
    p.start()
    true = p.total()
    false = dict(true)
    flip(p, false, [(("p", 0, 0, 2), k) for k in range(400)])
    assert xor([MUL[part[j].L, part[j].phi[C]] for j in repeat]) & 1  # the sum holds the hidden piece
    for e in (true[3], false[3]):
        q = reborn(p, repeat)
        for j in repeat:
            q.who[j].start(strings=p.strings)
            m = q.who[j].take(reply=e)
            sums.append(add(m, part[j].cover(len(m), 2, p.spy.link(1, p.spy.pid, e, 0)[0])))
    seen = dict(zip(p.places(2), p.rows(2, add(*sums))))["p", 0, 0, 3] ^ xor([MUL[part[j].L, part[j].first["r", 0, 0, 2]] for j in repeat]) & 1
    return np.mean(seen == p.judge.first["r", 0, 0, 2] ^ part[0].first["r", 0, 0, 2])


def reread(repeat, corrupt):
    """A pool runs up to round 25. The signers in repeat then run twice on its list and replies, the second time with all bits of E flipped. The two sums of their messages,
    less the parts that the stores in corrupt give, differ by the low twelve bits of the sum of the masks. The move wins if it reads each E and, if all honest signers repeat, a last true run passes.
    The play takes a pool in which both K = 5 and K* = 21 occur, since these agree in their low four bits."""
    def play(net):
        p = pool(net, 100, corrupt=corrupt)
        while not p.start() or not {5, 21} <= set(truth(p)[0] >> 8):
            p = pool(net, 100, corrupt=corrupt)
        p.go(until=ROUNDS + 1)
        marks, gap = [(n, k) for n in [("E", b) for b in range(8)] + [("q", 5), ("q", 12)] for k in range(100)], {}  # q_5 moves bit 8, and q_12 moves bits 9 to 12
        for flips in ((), marks):
            q, part = reborn(p, repeat), [thief(net, p.stores, corrupt, j) for j in (0, *repeat)]
            [x.name_pool(**p.ask(0)) for x in part]
            every = [q.who[j] for j in repeat] + part
            sent = [x.start(strings=p.strings) for x in every]
            for p.r in range(1, ROUNDS + 1):
                gap |= {n: x ^ gap.get(n, 0) for n, x in zip(p.places(p.r), p.rows(p.r, add(*sent)))}
                reply = {0: p.sums[p.r]}
                flip(p, reply, flips)
                sent = [x.take(reply=reply[0]) for x in every]
        d = [replies(p, 13 + l)["s", l] for l in range(13)]
        E = (value(d) - value([gap["s", l + 1] ^ d[l] for l in range(12)])) % 2**12
        E += 2**12 * ((E >> 8 == 5) & (gap["q", 6] == 1))  # the sixth bit of the chain tells the two apart
        t = reborn(p, repeat)
        return (E == truth(p)[0]).all() and (list(repeat) != p.honest or t.start(p.strings) and t.go() == t.honest and not t.false() and (E == truth(t)[0]).all())
    return play


def gives(p, left): return (int(p.who[3].passed[0][0]) - value(left[-12:])) % 2**12 == truth(p)[0][0] % 2**12  # the last twelve left factors are bits of the sum of the masks


def twelve(p):
    """The reply to Open gives the left factors, and d less the last twelve of them gives the low twelve bits of E."""
    left = lefts(p)
    return left and gives(p, left)


def opens(repeat):
    """A pool of one attempt passes. The signers in repeat run four times more on the old list and replies, with random replies at the levels.
    Their messages at Open are linear in the hidden parts of 252 left factors, of the last mask and of one pad."""
    def play(net):
        p, log, sums, states = pool(net, 1), [], [], []
        p.run(lambda p, reply: log.append(reply[3]))
        for _ in range(4):
            q, part = reborn(p, repeat), {j: thief(net, p.stores, C, j) for j in (0, *repeat)}
            [x.name_pool(**p.ask(0)) for x in part.values()]
            every = [q.who[j] for j in repeat] + [part[j] for j in (*repeat, 0)]
            sent = [x.start(strings=p.strings) for x in every]
            for r, e in enumerate(log[:ROUNDS + 3], 1):
                e = e if r <= ROUNDS else net.rng.bytes(len(e))
                sent = [x.take(reply=e) for x in every]
            sums.append(add(*sent[:-1])), states.append(part[0].st)
        scale, unit = xor([MUL[part[j].L, part[j].phi[C]] for j in repeat]), [MUL[1 << n % 8, np.roll(ONE, n // 8)] for n in range(256)]
        columns = np.concatenate([[MUL[scale, weighted(st)] for st in states], [times(factors(st)[252], np.array(unit)) for st in states], [unit] * 4], axis=1)
        found = solve([number(columns[:, n]) for n in range(252 + 512)], number(elements(b"".join(sums))))
        left = found and [x ^ y[0][0] for x, y in zip(found, [y for terms, _ in states[0]["rows"] for y in terms])]
        return left == [y[0][0] for terms, _ in p.judge.st["rows"] for y in terms] and gives(p, left)
    return play


def guessed(wrong):
    """A false x on a guess of 84 + 12 fair bits, in a pool of one attempt with one honest active signer. The luck is granted in two steps: the play takes a pool
    in which both cells are always kept and each block has a zero after its first bit, and it hands the move the true bits but the first of each block. With wrong, one handed bit is false."""
    def play(net):
        stores = key(net, "5 of 5")
        while True:
            spy = thief(net, stores, C)
            p = Pool(net, stores, FIVE, (1,), readers=[spy])
            p.start()
            cell = [sum(int(p.judge.first["m", t, 1 << b][0]) << b for b in range(4)) for t in range(2)]
            if all(TABLES[t][1][c] == c for t, c in enumerate(cell)) and not any(all(p.judge.first["r", t, B, n][0] for n in range(1, BLOCKS[B])) for t in range(2) for B in range(5)):
                break
        guess = {n: x * (n[0] != "r" or n[3] > 0) for n, x in fair(p).items()}
        assert sum(n[0] != "r" or n[3] > 0 for n in guess) == 84 + 12
        if wrong:
            guess[wrong] = guess[wrong] ^ 1

        def move(p, reply):
            flip(p, reply, [(TOP, 0)])
            if p.r == ROUNDS + 1 + len(p.spy.plan):
                d = [replies(p, 13 + l)["s", l] for l in range(13)]
                beta = [[spy.first["b", a, l] * (a < 2) for l in range(13)] for a in range(3)]
                E, masks = coins(wires(guess.values(), beta, 12, 1), 12, 21)
                beta[2] = [((value(d) - E - masks) >> l & 1).astype(np.uint8) for l in range(13)]
                w, right = wires(guess.values(), beta, 12, 1), []
                for r in range(1, ROUNDS + 1):
                    for name, terms, rest, _ in circuit(w, r, p.spy.turns, 12, 21, d):
                        w[name], right = xor([x & y for x, y in terms] + [rest]), right + [y[0] for _, y in terms]
                put(reply, 0, times(error(p), inverse(xor(factors(p.spy.st)[np.flatnonzero(right)]))))
        return len(p.go(move)) == 3 and p.false()
    return play


def under(drop, play): return lambda net: play(Net(net.rng.integers(2**32), drop))


if __name__ == "__main__":
    for forge, text in ((False, "read all coins and masks"), (True, "pass a d of their choice")):
        pair("limit 1: three signers of five %s, against two" % text, [held("5 of 5", x, forge) for x in ((1, 2, 3), (2, 4, 5))], [held("5 of 5", x, forge) for x in ((1, 2), (4, 5))])
        pair("limit 1: at 5 of 7 with three active, three parties, two of them outside S, %s, against two" % text, [held("5 of 7, 3", (1, 6, 7), forge)], [held("5 of 7, 3", x, forge) for x in ((1, 6), (6, 7))])
    pair("limit 1: three stores that leak after a pool open its coins, against two", [later((1, 2, 3))], [later((1, 2))])
    pair("limit 2: with repeated bytes the old run passes again, against fresh bytes", [replay((3,))], [replay(())])
    rates = [changed(x) for x in ((4,), (3, 4), (3, 4, 5))]
    check("limit 2: hidden bits read after a changed reply, with one, two and all three honest signers repeating: %.2f, %.2f, %.2f" % tuple(rates), max(abs(x - 0.5) for x in rates[:2]) < 0.08 and rates[2] == 1)
    pair("limit 2: all repeat, and a pool passes with 100 coins that the coordinator has read, against all but one", [reread((3, 4, 5), C), reread(FIVE, ())], [reread((3, 4), C), reread((4, 5), C)])
    pair("without the digest in the pads this move reads all 100 coins with bytes that repeat at signer 4 alone, or at 3 and 4, against all rules", [reread((4,), C), reread((3, 4), C)], [reread((4,), C)], ["view in pads"])
    pair("limit 2: all repeat, and four more runs of a pool of one attempt give 252 left factors and the low twelve bits of E, against one or two that repeat", [opens((3, 4, 5))], [opens(x) for x in ((3,), (4,), (5,), (3, 4), (3, 5), (4, 5))])
    pair("without the digest in the pads these four runs work with bytes that repeat at signer 3, 4 or 5 alone, against all rules", [opens((j,)) for j in (3, 4, 5)], [opens((j,)) for j in (3, 4, 5)], ["view in pads"])
    pair("without the last mask the low twelve bits of E show, against all rules", [reads(1, twelve)] * 20, [reads(1, twelve)] * 3, ["last mask"])
    pair("without the term with gamma a false x passes on 96 handed bits of a picked pool, against all rules and against one false bit", [guessed(None)] * 3,
         [guessed(None)] + [under(["gamma"], guessed(x)) for x in (("m", 0, 1), ("r", 1, 4, 8), ("c", 0), ("c", 11))], ["gamma"])
    pair("without the last digest in the labels of Verdict and with gamma of one byte the split reply passes, against gamma of one byte alone", [split_open(True)] * 2,
         [under(["gamma width"], split_open(True))] * 2, ["digest in verdict", "gamma width"])
    sys.exit(1 if bad else 0)
