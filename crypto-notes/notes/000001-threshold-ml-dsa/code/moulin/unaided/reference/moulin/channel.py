"""Section 3 of moulin-unaided.md: rounds, digest, coins, pairwise keys, echo, encryption,
zero-shares, commitments and tosses."""
import numpy as np
from . import fips203 as kem
from .encoding import Abort, G, Hash, PRF, pack, packed_len, unpack
from .field import P, q

RAW = "bytes"


class Field:
    """One field of a round. fmt is a list of (modulus or RAW, count), or a map from sender to one."""

    def __init__(self, kind, name, senders, fmt, value=None, receivers=None, for_new=False, only_new=False):
        self.kind, self.name, self.senders, self.fmt = kind, name, list(senders), fmt
        self.value, self.receivers, self.for_new, self.only_new = value, receivers, for_new, only_new

    def read_by(self, idx):
        """Old parties read all fields but those for new parties alone. New parties read marked fields,
        handed entries, and the tags of echoes whose values are empty."""
        if idx > 128:
            return self.for_new or self.kind == "hand"
        return idx == 0 or not self.only_new

    def fmt_of(self, j):
        return self.fmt[j] if isinstance(self.fmt, dict) else self.fmt


def parse(data, fmt):
    """C3 on one entry."""
    if len(data) != sum(n if m == RAW else packed_len(n, m) for m, n in fmt):
        raise Abort("C3", "length")
    out, at = [], 0
    for m, n in fmt:
        size = n if m == RAW else packed_len(n, m)
        out.append(data[at:at + size] if m == RAW else unpack(data[at:at + size], n, m))
        at += size
    return out[0] if len(out) == 1 else out


def common_bytes(kind, payload):
    if kind == "decode":
        return payload[0]
    return payload if kind == "sum" else b"".join(payload if kind == "list" else payload[0])


def xor(a, b):
    return bytes(x ^ y for x, y in zip(a, b))


class Run:
    """The memory of one party in one session. Index 0 is the coordinator, which holds shares of zero."""

    def __init__(self, idx, S, hk=None, rand=None, keys=None, split=False, new=False):
        self.idx, self.S, self.hk, self.keys = idx, list(S), hk, dict(keys or {})
        self.coord, self.computes, self.lead = idx == 0, idx in S, idx == min(S)
        self.split, self.new = split, new
        self.st = rand(64) if rand else None
        self.rno, self.sid, self.dg, self.names = 0, None, None, set()

    def need(self, ok, check, why=""):
        if not ok:
            raise Abort(check, why)

    # 3.1
    def draw(self, key, step, number, *inp):
        return PRF(self.ck[key], "draw", step, number, *inp)

    def engine_key(self, rno):
        return self.draw("early", "engine", rno).read(64)

    def start(self, task, everyone):
        nonce = None if self.coord else PRF(self.hk, "nonce", self.st, *task).read(64)
        got = yield from self.round(Field("list", "nonce", everyone, [(RAW, 64)], nonce, for_new=True))
        self.begin(task, got["nonce"], self._seen)

    def begin(self, task, nonces, seen):
        self.sid = Hash("sid", *task, *nonces)
        self.dg = Hash("view", self.sid, *seen)
        if not self.coord:
            self.ck = {n: PRF(self.hk, "coins", self.st, self.sid, n).read(64) for n in ("early", "dither", "check")}
        self.st = None

    def round(self, *fields):
        sent = {}
        for f in fields:
            if self.idx in f.senders:
                sent[f.name] = self._echo_out(f) if f.kind == "echo" else f.value
        reply = yield ("round", self.rno, fields, sent)
        mine = [f for f in fields if f.read_by(self.idx)]
        out = {}
        for f in mine:                                                     # C3
            x = reply[f.name]
            if f.kind == "sum":
                out[f.name] = f.read(x) if hasattr(f, "read") else parse(x, f.fmt)
            elif f.kind == "decode":
                out[f.name] = f.take(x, self.idx)
            elif f.kind == "hand":
                want = [j for j in f.senders if j != self.idx and self.idx in f.receivers[j]]
                self.need(sorted(x) == want, "C3", "handed entries")
                out[f.name] = {j: parse(x[j], f.fmt_of(j)) for j in want}
            else:
                vals = x if f.kind == "list" else x[0]
                self.need(len(vals) == len(f.senders), "C3", "entries")
                out[f.name] = [f.read(v) if hasattr(f, "read") else parse(v, f.fmt_of(j)) for j, v in zip(f.senders, vals)]
                if f.kind == "echo":
                    want = [j for j in f.senders if j != self.idx and self.idx in f.receivers]
                    self.need(sorted(x[1]) == want and all(len(t) == 32 for t in x[1].values()), "C3", "tags")
        if self.new:
            self.need(len(reply["other"]) == 64, "C3", "hash of the other fields")
        for f in mine:                                                     # C2
            if f.kind in ("list", "echo") and f.name in sent:
                got = reply[f.name] if f.kind == "list" else reply[f.name][0]
                own = getattr(f, "own", sent[f.name]) if f.kind == "list" else sent[f.name][0]
                self.need(got[f.senders.index(self.idx)] == own, "C2", f.name)
        for f in mine:                                                     # C4
            if f.kind == "echo":
                vals, tags = reply[f.name]
                for j, tag in tags.items():
                    self.need(tag == self._tag(f.name, j, self.idx, vals[f.senders.index(j)]), "C4", f.name)
        self._seen = self._common(mine, reply)
        if self.dg:
            self.dg = Hash("view", self.dg, *self._seen)
        self.rno += 1
        return out

    def _common(self, fields, reply):
        """The common part as one part. A resharing has the marked fields and the hash of the rest."""
        shared = [f for f in fields if f.kind != "hand"]
        if not self.split:
            return [b"".join(common_bytes(f.kind, reply[f.name]) for f in shared)]
        other = reply["other"] if self.new else other_hash(fields, reply)
        return [b"".join(common_bytes(f.kind, reply[f.name]) for f in shared if f.for_new), other]

    # 3.2
    def kem_out(self, peers):
        """peers maps an index to its encapsulation key."""
        self._ss, cts = {}, {}
        for j, ek in peers.items():
            self.need(kem.check_ek(ek), "C8", "encapsulation key")
            self._ss[j], cts[j] = kem.Encaps_internal(ek, self.draw("early", "kem", j).read(32))
        return cts

    def kem_in(self, dk, sent, got, context):
        i = self.idx
        for j, ct in got.items():
            self.need(kem.check_ct(ct), "C8", "ciphertext")
            ctx = [context] + ([sent[j], ct] if i < j else [ct, sent[j]])
            self.keys[j] = xor(PRF(self._ss[j], "pair", i, j, *ctx).read(32),
                               PRF(kem.decaps(dk, ct), "pair", j, i, *ctx).read(32))
        self._ss = None

    def stored_key(self, j):
        return PRF(self.keys[j], "stored", min(self.idx, j), max(self.idx, j), self.sid).read(32)

    def _tag(self, name, i, j, x):
        return PRF(self.keys[j if i == self.idx else i], "echo", name, i, j, self.dg, x).read(32)

    def _echo_out(self, f):
        assert f.name not in self.names, "a name serves once"
        self.names.add(f.name)
        return f.value, {j: self._tag(f.name, self.idx, j, f.value) for j in f.receivers if j != self.idx}

    def _pad(self, i, j, n_p, n_q):
        s = PRF(self.keys[j if i == self.idx else i], "encrypt", self.sid, i, j)
        return s.uniform(n_p, P), s.uniform(n_q, q)

    def Encrypt(self, j, vp, vq):
        a, b = self._pad(self.idx, j, len(vp), len(vq))
        return pack((vp + a) % P, P) + pack((vq + b) % q, q)

    def Decrypt(self, i, cp, cq):
        a, b = self._pad(i, self.idx, len(cp), len(cq))
        return (cp - a) % P, (cq - b) % q

    def zs(self, n, m, purpose, *inp):
        z = np.zeros(n, dtype=np.int64)
        if self.computes:
            for j in self.S:
                if j != self.idx:
                    z += (1 if j > self.idx else -1) * PRF(self.keys[j], purpose, min(self.idx, j), max(self.idx, j), *inp).uniform(n, m)
        return z % m

    def padded_sums(self, named, purpose, *inp):
        """Sum fields of one round under one pad. named holds (name, vector, for_new)."""
        z = self.zs(sum(v.size for _, v, _ in named), P, purpose, *inp)
        out, at = [], 0
        for name, v, for_new in named:
            val = pack((v.ravel() + z[at:at + v.size]) % P, P) if self.computes else None
            out.append(Field("sum", name, self.S, [(P, v.size)], val, for_new=for_new))
            at += v.size
        return out

    # 3.3
    def commit(self, name, x, rnd):
        s = G("commit", self.sid, self.idx, name, rnd)
        return s.read(64) + xor(s.read(len(x)), x)

    def uncommit(self, j, name, com, rnd):
        s = G("commit", self.sid, j, name, rnd)
        self.need(s.read(64) == com[:64], "C5", name)
        return xor(s.read(len(com) - 64), com[64:])

    def toss_commit(self, numbers, senders, for_new=False):
        """One field holds a party's commitments in a row."""
        com = b""
        if self.idx in senders:
            for n in numbers:
                rnd = self.draw("early", "toss-rnd", n).read(64)
                self.__dict__.setdefault("_rnd", {})[n] = rnd
                com += self.commit("toss-%d" % n, self.draw("early", "piece", n).read(64), rnd)
        return Field("list", "commit-%d" % numbers[0], senders, [(RAW, 128 * len(numbers))], com, for_new=for_new)

    @staticmethod
    def commitments(got, numbers):
        entries = got.get("commit-%d" % numbers[0], [])
        return {n: [e[128 * k:128 * k + 128] for e in entries] for k, n in enumerate(numbers)}

    def toss_echo(self, n, senders, receivers, joiners=(), for_new=False):
        """joiners send an empty value with their tags."""
        name = "toss-%d" % n
        val = self._rnd.pop(n) if self.idx in senders else b""
        fmt = {j: [(RAW, 64)] for j in senders} | {j: [(RAW, 0)] for j in joiners}
        return Field("echo", name, list(senders) + list(joiners), fmt, val, receivers, for_new)

    def toss_total(self, n, senders, coms, rnds):
        pieces = [self.uncommit(j, "toss-%d" % n, c, r) for j, c, r in zip(senders, coms, rnds)]
        total = sum(int.from_bytes(p, "little") for p in pieces) % 2**512
        return total.to_bytes(64, "little")


def other_hash(fields, reply):
    return Hash("rest", b"".join(common_bytes(f.kind, reply[f.name]) for f in fields if f.kind != "hand" and not f.for_new))
