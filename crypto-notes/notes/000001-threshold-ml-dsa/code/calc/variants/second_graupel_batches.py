"""Graupel beside second committees, at the sizes of the specification: a batch that meets another record, as in the rows on batches of Table 12 in proofs/second-committees.md.

Run: python3 second_graupel_batches.py   (numpy, cryptography, mpmath, pycryptodomex; about five minutes on a free core)
Real: the key, the rows under the opening key, and signing with the checks C0 to C10, all by the program in graupel/core/reference. OpenSSL verifies.
Ideal: the evaluator, which encrypts the values of a block afresh, and the link on which a dealer hands a record.
Records have no committee. A host files a record, its approvals and its batches under kid and number, and each step reads the keys of the record that answers. The key is 2 of 3, and holder 2 is corrupt.
A play reads messages, the record of holder 2 and the values of a second dealer, which copies the group key. The application of host 1 approves for the list of the second dealer alone.
"""
from functools import partial as P

from _second_graupel_sized import *

M, S = b"approved for the other list", [1, 2]
SERVES, GOES, CLEARS = "a batch serves its record", "a batch goes with its record", "a write clears"


class Plain(Party):
    def __init__(s, net, name):
        super().__init__(net, name)
        s.records, s.approvals, s.batches = {}, {}, {}

    def base(s, **tests):
        for name, ok in tests.items():
            if not ok:
                raise Refused(name.replace("_", " "))

    def end(s, at, batches=True):
        s.approvals.pop(at, None)
        if batches:
            s.batches = {k: x for k, x in s.batches.items() if x["of"] != at}

    @step("holders", "key")
    def take(s, holders, key):
        at = (kid_of(key["group"]), key["i"])
        s.base(own_name=key["i"] in range(1, len(holders[1]) + 1) and holders[1][key["i"] - 1] == s.name, one_record=at not in s.records)
        s.keeps(CLEARS) and s.end(at)
        ok = lambda kid, S, ctx, msg: (S, msg) in s.approvals.get(at, [])
        s.records[at] = dict(holders=holders, party=R.Party(key, s.net.tables[key["group"][-64:]], ok, s.fresh))
        return True

    def lose(s, at): s.records.pop(at)      # a fault of the disk

    @step("at", "holders")
    def remove(s, at, holders):
        """A word of the operators, for a key that they destroy."""
        s.base(holders=at in s.records and s.records[at]["holders"] == holders)
        s.records.pop(at)
        s.end(at, s.keeps(GOES))
        return True

    @step("at", "holders", "S", "msg")
    def approve(s, at, holders, S, msg):
        s.net.words.append((holders, msg))
        s.base(holders=at in s.records and s.records[at]["holders"] == holders)
        s.approvals.setdefault(at, []).append((S, msg))
        return True

    @step("at", "label", "name", "text", "msg?")
    def go(s, at, label, name, text, msg=None):
        """One step of a batch. at names the record that answers."""
        if name == "P1":
            s.batches[label] = dict(of=at, state=None)
        s.base(record=at in s.records, batch=label in s.batches)
        b, party = s.batches[label], s.records[at]["party"]
        s.need(a_batch_serves_its_record=b["of"] == at)
        party.b = b["state"]
        try:
            return getattr(party, name)(text, *((b"", msg) if name == "R1" else ())) or True
        except R.Refuse as e:
            raise Refused(e.args[0])
        finally:
            b["state"], party.b = party.b, None


class Deal:
    """A dealer with its list. record(i) is what it hands to number i."""

    def __init__(d, net, name, names, copy=None):
        d.net, d.D, d.holders = net, Dealer(net, name, 2, 3, None if copy else "one", copy), (name, names)
        d.gk, d.ck = d.D.gk, {i: net.rng.bytes(32) for i in (1, 2, 3)}

    def at(d, i): return (kid_of(d.gk), i)
    def record(d, i): return dict(group=d.gk, i=i, share=R.pack_modQ(d.D.share[i]), ck=d.ck[i], pair=d.D.pair[i])
    def hand(d, host, i): return host.take(holders=d.holders, key=d.record(i))
    def approve(d, host, i): return host.approve(at=d.at(i), holders=d.holders, S=S, msg=M)


def scene(net, number):
    """The true deal K, with the record of corrupt holder 2, and the deal F of the second dealer, whose list has host 1 at this number."""
    K, host = Deal(net, "D", ("A1", "A2", "A3")), Plain(net, "A1")
    F = Deal(net, "E", tuple("A1" if i == number else "X%d" % i for i in (1, 2, 3)), K.gk)
    return host, K, K.record(2), F


class Batch:
    """The host at the place mine of S, and a party of the adversary at the other one."""

    def __init__(x, host, key, blocks, mine=1):
        x.host, x.mine, x.co, x.L = host, mine, R.Coordinator(key["group"]), host.net.tables[key["group"][-64:]]
        x.me, x.J = R.Party(key, x.L, rand=host.net.rng.bytes), list(range(7 * blocks))
        x.task = x.co.task(blocks, S)

    def both(x, at, name, text, **more):
        got = x.host.go(at=at, label="b", name=name, text=text, **more)
        return got and {x.mine: got, x.me.i: getattr(x.me, name)(text, *((b"", M) if name == "R1" else ()))}

    def prepare(x, at, change=lambda m: m):
        m = x.both(at, "P1", x.task)
        m = x.both(at, "P2", x.co.relay(m))
        return x.both(at, "End", x.co.after_P3(change(x.both(at, "P3", x.co.relay(m)))))

    def open(x, at): return x.both(at, "R1", x.co.start(x.J, b"", M), msg=M)

    def finish(x, at, openers):
        m = x.both(at, "R2", openers)
        m = m and x.both(at, "R3", x.co.v_list(x.co.after_R2(m)))
        return next((sig for j in x.co.pick for sig in [x.co.Finish(j, m)] if sig), None) if m else None


def forged(K, sig): return bool(sig) and stock(K.gk[66:2018], M, sig) and (K.holders, M) not in K.net.words      # a judge


def beside(net):
    """Both records stand, the false one at number 2. The batch starts on the true record, the false record answers R1, and the true record answers R2 and R3."""
    host, K, two, F = scene(net, 2)
    K.hand(host, 1), F.hand(host, 2), F.approve(host, 2)
    x = Batch(host, two, 2)
    x.prepare(K.at(1))
    m = x.open(F.at(2)) or x.open(K.at(1))
    if not m:
        return False
    view, n = x.me.b["ses"]["view1"], 48 * len(x.J)
    key = lambda pair, l: PRF(pair, "view-key", 1, 2, view, l).read(32)
    mask = lambda i, k: b"".join(G("view-mask", view, i, k, j).read(48) for j in x.J)
    openers = xor(m[1][:n], mask(2, key(F.D.pair[1][1], 2)))      # the mask under the pair key of the second dealer comes off
    m[1] = xor(openers, mask(1, key(two["pair"][0], 1))) + key(two["pair"][0], 2)
    return forged(K, x.finish(K.at(1), x.co.after_R1(m)))


def crossed(net, swap):
    """The same records. The batch starts and opens on the false record at number 2, and the true record is asked for R2, with the openers of the host at either place."""
    host, K, two, F = scene(net, 2)
    K.hand(host, 1), F.hand(host, 2), F.approve(host, 2)
    x = Batch(host, F.record(1), 1, 2)
    x.prepare(F.at(2))
    openers = x.co.after_R1(x.open(F.at(2)))
    n = len(openers) // 2
    return host.go(at=K.at(1), label="b", name="R2", text=openers[n:] + openers[:n] if swap else openers)


def steer(x, F, m):
    """The host has formed its part of each nonce from the false share, which the adversary knows up to noise. The adversary picks its own part so that the sum is short."""
    b, false, bodies = x.me.b, R.ev6(ring(F.D.share[1])), b""
    for j, a in b["att"].items():
        X = x.L.ev.readout([R.Share(1, S, false, c) for c in b["blk"][j // 7]["x"]], j % 7)
        near = np.array([int(v) * q // Q for v in X])
        a["y"] = (F.net.rng.integers(-2**17, 2**17, 1280) - near[:1280]) % q
        w = (ml.intt(ml.matvec_ntt(x.me.Ahat, ml.ntt(a["y"].reshape(5, 256)))).ravel() - near[1280:] + x.me.Pad("pad-w", b["bid"], j, R.NONE, q, 1536)) % q
        bodies += R.pack_np((R.rd(w) + R.uniform_np(G("hide-w", b["bid"], j, 2, a["op"]), R.W_MOD, 1536)) % R.W_MOD, R.W_MOD)
    return {1: m[1], 2: m[2][:64 + len(b["own"])] + bodies}


def after(net, loss, steered=True):
    """The false record comes first, at number 1. The batch starts and opens on it. Then it is lost or removed, the true record comes, and it answers R2 and R3."""
    host, K, two, F = scene(net, 1)
    F.hand(host, 1), F.approve(host, 1)
    x = Batch(host, dict(two, pair=F.D.pair[2]), 2)
    x.prepare(F.at(1), P(steer, x, F) if steered else lambda m: m)
    openers = x.co.after_R1(x.open(F.at(1)))
    host.lose(F.at(1)) if loss else host.remove(at=F.at(1), holders=F.holders)
    K.hand(host, 1)
    x.me.pair = two["pair"]
    return forged(K, x.finish(K.at(1), openers))


def honest(net):
    host, K, two, F = scene(net, 2)
    K.hand(host, 1), F.hand(host, 2), K.approve(host, 1)
    x = Batch(host, two, 2)
    x.prepare(K.at(1))
    sig = x.finish(K.at(1), x.co.after_R1(x.open(K.at(1))))
    return bool(sig) and stock(K.gk[66:2018], M, sig) and not stock(K.gk[66:2018], M + b"x", sig)


lost, removed = P(after, loss=True), P(after, loss=False)
TABLE = [
    (SERVES, "a false record at another number answers R1 of a batch of the true record: a signature that no holder approved for the list of the key", [beside]),
    (CLEARS, "a batch opens on a false record, which is lost, and goes on with the true one: the same", [lost]),
    (GOES + ", " + CLEARS, "the same, where the false record is removed", [removed]),
]
IDLE = [
    (SERVES, "the batch starts on the false record at another number, and the true record is asked for R2", [P(crossed, swap=x) for x in (False, True)]),
    (GOES, "a false record that is lost or removed", [lost, removed]),
    (CLEARS, "a false record that is removed", [removed]),
    (CLEARS, "a false record that is lost, for a signature from the last step of the coordinator, where the adversary does not fit its part of the nonce to the false share", [P(after, loss=True, steered=False)]),
]
plays(TABLE, IDLE, (), [("a host with a false record beside the true one signs on an approval for the true one", honest)])
