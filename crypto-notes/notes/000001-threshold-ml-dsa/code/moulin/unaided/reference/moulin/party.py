"""Sections 1 and 2 of moulin-unaided.md: committees, tasks, stored shares and consent."""
from dataclasses import dataclass, field
import numpy as np
from . import fips203 as kem, signing
from .encoding import G, Hash, PRF, enc, join, pack
from .field import P, q

KEYGEN, BATCH, RESHARE, BATCH3, BLOCK = 1, 2, 3, 4, 5
DESIGN = b"moulin-u"
FORM = DESIGN             # the first part of a task, from the caller: moulin-c where products go by carries


@dataclass(frozen=True)
class Committee:
    T: int
    eks: tuple
    label: bytes
    order: bytes
    key_set: int = 0

    @property
    def N(self):
        return len(self.eks)

    def bytes(self):
        return bytes([self.T, self.N, self.key_set]) + b"".join(self.eks) + self.label + self.order

    def hash(self):
        return Hash("committee", self.bytes())

    def number(self):
        return int.from_bytes(self.order, "little")

    def well_formed(self):          # the form of section 1 with key sets 5 and 6 of moulin-block.md, but no cap of 32 on T at key set 1; C8 tests the keys' lengths
        return (2 <= self.T <= self.N <= 128 and len(set(self.eks)) == self.N
                and len(self.label) == 32 and len(self.order) == 8 and self.key_set in (0, 1, 2, 3, 5, 6) and (self.key_set != 5 or self.T <= 40))


def task(kind, n_a, committee, S, name, new=None, key=None):
    """The parts of a task."""
    return task_parts(kind, n_a, committee.hash(), S, name, *([new.hash(), key] if new else []))


def task_parts(kind, n_a, com_hash, S, name, *more):
    S = list(S)
    return [FORM, bytes([kind]), bytes([n_a]), com_hash, bytes([len(S)]) + b"".join(map(enc, S)), name, *more]


def read_task(tk):
    """(kind, n_a, hash of the committee, S, name). It tests the first part and the length of S, and trusts the form of the rest."""
    S = [int.from_bytes(tk[4][k:k + 2], "little") for k in range(1, len(tk[4]), 2)]
    ok = tk[0] == FORM and len(tk[4]) == 1 + 2 * tk[4][0]
    return tk[1][0] if ok else None, tk[2][0], tk[3], S, tk[5]


def image(rho, t):
    y = np.concatenate([t[:5], np.zeros_like(t)])
    return Hash("image", pack(signing.matrix(rho).abar(y), q))


def key_hash(rho, t, img):
    return Hash("key", rho, pack(t, q), img)


def key_file(committee, name, rho, t):
    return b"\xff" + Hash("holds", committee.hash(), committee.order, name, rho, pack(t, q))


def stored_mark(hk, file, i):
    mark = b"\xfe" + file + bytes([i])
    return mark + PRF(hk, "mark", mark).read(32)


@dataclass
class Share:
    name: bytes
    committee: Committee
    i: int
    rho: bytes
    t: np.ndarray
    img: bytes
    crs: bytes
    sh: np.ndarray = None
    sq: np.ndarray = None
    keys: dict = None
    mark: bool = False

    def public(self):
        return join([DESIGN, self.committee.hash(), self.name, self.rho, pack(self.t, q), self.img, self.crs])

    def bytes(self):
        public = self.public()
        keys = b"".join(self.keys.get(j, bytes(32)) for j in range(1, self.committee.N + 1))
        body = join([public, self.committee.bytes(), bytes([self.i]), pack(self.sh, P), pack(self.sq, q), keys])
        return body + Hash("stored", body)


@dataclass
class Place:
    """One party's place in one committee. The coordinator has i = 0 and no secrets."""
    i: int = 0
    ek: bytes = None
    dk: object = None
    hk: bytes = None
    rand: object = None                             # gives the seed st of a session
    told: list = field(default_factory=list)        # consents of the application; one to sign names sid and M', and no sharing
    shares: dict = field(default_factory=dict)
    batches: dict = field(default_factory=dict)
    for_keygen: bool = True                         # the keys were drawn for a key generation

    def spend(self, consent):
        self.told.remove(consent)


def identity(i, seed, for_keygen=True):
    s = G("identity", seed)
    ek, dk = kem.keygen(s.read(64))
    return Place(i, ek, dk, s.read(64), for_keygen=for_keygen)


def new_committee(T, order, key_set, seeds, label, for_keygen=True):
    places = [identity(i, seed, for_keygen) for i, seed in enumerate(seeds, 1)]
    return Committee(T, tuple(p.ek for p in places), label, order.to_bytes(8, "little"), key_set), places
