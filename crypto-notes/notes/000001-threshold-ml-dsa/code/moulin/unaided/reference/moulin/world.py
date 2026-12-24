"""Opens sessions as an honest application and coordinator would."""
from . import party
from .batch import batch
from .keygen import keygen
from .net import drive
from .online import online
from .reshare import reshare


class World:
    def __init__(self, made):
        self.coord, (self.com, self.places), self.name = party.Place(), made, None

    def keygen(self):
        tk = self.task = party.task(party.KEYGEN, 0, self.com, range(1, self.com.N + 1), b"")
        for p in self.places:
            p.told.append(("keygen", self.com))
        res = drive({p.i: keygen(p, self.com, tk) for p in [self.coord] + self.places})
        self.name = res.out.get(0, self.name)
        return res

    @property
    def public(self):
        return self.coord.shares[self.name]

    def batch(self, S, n_a, kind=party.BATCH, keep=bytes):
        tk = self.task = party.task(kind, n_a, self.com, S, self.name)
        return drive({0: batch(self.coord, tk)} | {i: batch(self.places[i - 1], tk) for i in S}, keep=keep)

    def sign(self, S, name, which, Mp):
        for i in S:
            self.places[i - 1].told.append(("sign", name, Mp))
        return drive({0: online(self.coord, name, which, Mp)} | {i: online(self.places[i - 1], name, which, Mp) for i in S})

    def reshare(self, S, made):
        (new, places), k = made, self.public
        tk = self.task = party.task(party.RESHARE, 0, self.com, S, self.name, new, party.key_hash(k.rho, k.t, k.img))
        for p in places + [self.places[i - 1] for i in S]:
            p.told.append(("reshare", self.com, new, self.name))
        told = (tk, self.com, new, self.name, k.rho, k.t)
        gens = {0: reshare(self.coord, "coordinator", *told)}
        gens |= {i: reshare(self.places[i - 1], "old", *told) for i in S}
        gens |= {128 + p.i: reshare(p, "new", *told) for p in places}
        res = drive(gens, new={128 + p.i for p in places})
        if 0 in res.out and not res.aborts:
            self.com, self.places, self.name = new, places, res.out[0]
        return res
