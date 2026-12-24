"""The whole runs: runs.txt, lattice-run.txt, carried-run.txt and varied-run.txt of moulin-unaided."""
from moulin import fips204 as fips, online as on, party, plain, signing
from moulin.encoding import join
from moulin.world import World
from .tapes import seed, show

MESSAGE = fips.format_message(bytes(8))


class Lines:
    """The lines of the run with this name."""

    def __init__(self, name, rounds=True):
        self.name, self.rounds, self.out = name, rounds, []

    def put(self, what, value):
        self.out.append((self.name + " " + what, show(value, -1)))

    def committee(self, T, N, order, key_set):
        return party.new_committee(T, order, key_set, [seed(self.name, "identity", p, order) for p in range(N)], bytes(32), order == 0)

    def coins(self, places, purpose, first, c):
        for p in places:
            p.rand = lambda n, s=seed(self.name, purpose, first + p.i - 1, c): s

    def wire(self, what, opens, res):
        if self.rounds:
            self.put(what + " opens", join(opens))
            for rno, messages, replies in res.wire:
                self.put("%s round %d messages" % (what, rno), b"".join(messages.values()))
                if replies is not None:
                    self.put("%s round %d replies" % (what, rno), b"".join(replies.values()))

    def session(self, what, opens, res, good):
        self.wire(what, opens, res)
        self.put(what, "passes" if good else "fails")
        return good

    def shares(self, what, w):
        self.put(what + " public part", w.public.public())
        for p in w.places:
            self.put("%s share %d" % (what, p.i), p.shares[w.name].bytes())

    def keys(self, T, N, key_set, old):
        """Key generations until one passes, and a resharing by the parties old to a committee of the same size."""
        made = [self.committee(T, N, o, key_set) for o in (0, 1)]
        w = World(made[0])
        for c in range(9):
            self.coins(w.places, "keygen", 0, c)
            res = w.keygen()
            if self.session("key generation %d" % c, w.task, res, not res.aborts):
                break
        self.shares("key generation", w)
        self.coins(w.places, "reshare", 0, 0)
        self.coins(made[1][1], "reshare", N, 0)
        res = w.reshare(old, made[1])
        assert self.session("resharing 0", w.task, res, not res.aborts)
        self.shares("resharing", w)
        return w

    def batch(self, w, S, c):
        self.coins(w.places, "batch", w.com.N, c)
        res = w.batch(S, 4)
        assert self.session("batch %d" % c, w.task, res, not res.aborts)
        return res.out[0], sorted(w.coord.batches[res.out[0]].att)

    def sign(self, what, w, S, sid, which, Mp):
        res = w.sign(S, sid, which, Mp)
        sigs = signatures(w, res, which, Mp)
        self.session(what, on.request(sid, which, Mp), res, sigs)
        return sigs


def signatures(w, res, which, Mp):
    """The signatures of a request, each under the verifier."""
    sigs = [s for s in (res.out[0].get(a, {}).get("sig") for a in which) if s]
    assert all(fips.Verify_internal(signing.public_key(w.public.rho, w.public.t), Mp, s) for s in sigs)
    return b"".join(sigs)


def whole(name, key_set, rounds):
    run = Lines(name, rounds)
    w = run.keys(2, 3, key_set, [1, 3])
    sid, left = run.batch(w, [2, 3], 0)
    for a in left:
        sig = run.sign("batch 0 attempt %d" % a, w, [2, 3], sid, [a], MESSAGE)
        if sig:
            run.put("signature", sig)
            break
    return run.out


def on_plain():
    return whole("standard", 0, True) + whole("lopsided", 1, False)


def on_lattice():
    plain.LATTICE = True
    return whole("lattice", 0, True)


def by_carries():
    plain.LATTICE, party.FORM = True, b"moulin-c"
    return whole("carried", 0, True)


def varied():
    run, S = Lines("varied 6"), [1, 2, 3, 4]
    w = run.keys(3, 4, 0, S)
    sid, left = run.batch(w, S, 952)
    run.put("attempts left", str(left))
    run.put("signatures", run.sign("two attempts", w, S, sid, left[:2], MESSAGE))
    file = party.key_file(w.com, w.name, w.public.rho, w.public.t)
    run.put("signature on the key file", run.sign("key file", w, S, sid, left[2:3], file))
    return run.out
