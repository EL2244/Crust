"""Hosts of Graupel at the sizes of the specification, for second_graupel_sized.py and second_graupel_false_share.py.

Real: the key, the rows under the opening key, and signing with the checks C0 to C10, all by the program in graupel/core/reference. Resharing runs steps 1 to 7 of specs/graupel-keygen.md, section 8,
with its hashes, tags, streams, pads, blinds and weights. Hosts keep places, records, approvals, batches, runs and key files as in Table 4a of proofs/second-committees.md and Table A of proofs/graupel-keygen.md. OpenSSL verifies.
Ideal: the evaluator, which encrypts the values of a block afresh, ML-KEM, and the exchange that gives a dealer and a host the key of their link. Not modelled: key generation, reports to a dealer, the ledgers of operators, timers and restarts.
"""
import copy
import functools
import importlib
import sys
from pathlib import Path

import Cryptodome  # noqa: F401 (the reference program needs these two)
import mpmath  # noqa: F401
import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _inputs_kit import Net, Party, Refused, flow, rising, step, wire

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "graupel/core/reference"))
R, ml, gauss = importlib.import_module("vec_run"), importlib.import_module("mldsa"), importlib.import_module("samplers").gauss_many
G, PRF, Hash, Q, q, PRIMES = R.G, R.PRF, R.Hash, R.Q, R.q, R.QS[:6]
PC, DEG, BL = np.array(PRIMES)[:, None], 15360, 40
CHAIN = functools.reduce(lambda w, _: w + [7 * w[-1] - w[-2]], range(24), [1, 6]) + [542 << 61]


class Filed(bytes):
    """The string that a key file signs. It takes the place of a formatted message."""


ml.format_message = lambda M, ctx=b"", plain=ml.format_message: bytes(M) if isinstance(M, Filed) else plain(M, ctx)


def xor(a, b): return (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()
def residues(x): return np.array([[v % p for v in x] for p in PRIMES], dtype=np.int64)
def lift(a): return [int(x) for x in R.crt(a, range(6))]
def centred(x, m=Q): return (x + m // 2) % m - m // 2
def ring(a): return a.reshape(6, 60, 256)
def lag(points, i, x=0): return np.array([functools.reduce(lambda a, j: a * (x - j) * pow(i - j, -1, p) % p, (j for j in points if j != i), 1) for p in PRIMES])[:, None]
def through(points, x): return sum(lag(points, i, x) * y % PC for i, y in points.items()) % PC
def kid_of(gk): return Hash("key", gk)
def com_of(c): return R.committee_hash(c["T"], c["order"], c["keys"])
def key_of(gk): return gk[66:]      # the public key and the hash of the table
def pair_key(tid, a, b, sa, sb, ca, cb):
    """The key of a and b from the secrets and ciphertexts that each has sent."""
    two = (ca, cb) if a < b else (cb, ca)
    return xor(PRF(sa, "pair", a, b, tid, *two).read(32), PRF(sb, "pair", b, a, tid, *two).read(32))
def tag(k, rid, a, b, name, sender, view): return PRF(k, "echo", rid, min(a, b), max(a, b), name, sender, view).read(32)
def stream(k, rid, j, me, name): return np.array([R.uniform_np(PRF(k, "reshare-point", rid, j, me, name, n), p, DEG + BL) for n, p in enumerate(PRIMES)])
def weights(rid, fresh): return np.frombuffer(G("reshare-weights", rid, fresh).read(BL * 3 * DEG), np.uint8).reshape(BL, 3 * DEG).astype(np.int64) - 128
def phases(L, share):
    """The three zero rows on a share, by coefficient."""
    e = R.ev6(ring(share))
    return np.concatenate([R.co6((c0 + c1 * e) % R.MODS).reshape(6, DEG) for c0, c1 in L.rows["zero"]], 1)
def weighed(wt, x): return (x @ wt.T) % PC


@functools.lru_cache(None)
def born(name):
    """The secrets of a dealer, and what a host loads: the rows under the opening key and the evaluator."""
    sec = R.secrets(flow(64, "dealer", name))
    return sec, R.Loaded(R.small_rows(sec), R.Clear(sec))


def stock(pk, msg, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg)
        return True
    except InvalidSignature:
        return False


def forges(L, pk, ok, rng, msg=b"never approved"):
    """Opens the signing-key row with this guess of the opening key, and signs from s1 and the public key alone."""
    c0, c1 = L.rows["signing-key"][0]
    s1 = np.array([centred((2 * q * x + Q) // (2 * Q), q) for x in lift(R.co6((c0 + c1 * R.ev6(ring(ok))) % R.MODS)[:, :5].reshape(6, 1280))]).reshape(5, 256)
    if abs(s1).max() > 4:
        return False
    (rho, t1), mu = ml.pk_decode(pk), ml.mu_of(pk, ml.format_message(msg, b""))
    A = ml.expand_a(rho)
    for _ in range(300):
        y = rng.integers(-2**18, 2**18, (5, 256))
        w1 = ml.high_bits(ml.intt(ml.matvec_ntt(A, ml.ntt(y))))
        ct = ml.H(mu + ml.w1_encode(w1), 48)
        c = ml.ntt(ml.sample_in_ball(ct))[None]
        z = y + ml.mod_pm(ml.intt(c * ml.ntt(s1) % q), q)
        h = (ml.high_bits(ml.intt((ml.matvec_ntt(A, ml.ntt(z)) - c * ml.ntt(t1 * 2**13) % q) % q)) != w1).astype(np.int64)
        if h.sum() <= 55 and stock(pk, msg, ml.sig_encode(ct, z, h)):
            return True
    return False


class World(Net):
    """The network sees each message. tables holds what anyone can load, words the words of honest applications and operators."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.tables, n.words, n.handed, n.lasting, n.by_place = {}, [], [], False, False


class Dealer:
    def __init__(s, net, name, T, N, key=None, copy=None):
        """An honest dealer shares the opening key of a table. A corrupt one takes any group key and deals values of its own."""
        s.net, s.name, rng = net, name, net.rng
        if key:
            sec, L = born(key)
            net.tables[L.hash] = L
        s.gk = copy or L.hash + bytes([T, N]) + sec["key"]["pk"] + L.hash
        poly = [rng.integers(0, PC, (6, DEG)) if copy else sec["ok"].reshape(1, DEG) % PC] + [rng.integers(0, PC, (6, DEG)) for _ in range(T - 1)]
        s.share = {i: sum(c * np.array([pow(i, d, p) for p in PRIMES])[:, None] % PC for d, c in enumerate(poly)) % PC for i in range(1, N + 1)}
        pair = {(i, j): rng.bytes(32) for i in s.share for j in s.share if i < j}
        s.pair = {i: [pair.get((min(i, j), max(i, j)), bytes(32)) for j in s.share] for i in s.share}

    def hand(s, host, i, com, held=False, order=0, origin=bytes(64)):
        """Seals the record for number i under the key of a link. With held the network keeps the string back."""
        key = host.link(s.name, com_of(com), i)
        if key:
            body = R.pack_modQ(s.share[i]) + b"".join(s.pair[i]) + s.net.rng.bytes(32)
            m = dict(dealer=s.name, gk=s.gk, number=i, com=com_of(com), order=order, origin=origin, body=xor(body, G("link", key).read(len(body))))
            m["tag"] = flow(32, key, m)
            s.net.handed.append(m)
            return held or host.take(**m)


def unseal(key, m):
    body, n = xor(m["body"], G("link", key).read(len(m["body"]))), 53760
    if m["tag"] == flow(32, key, {k: v for k, v in m.items() if k != "tag"}):
        return dict(share=np.array([R.unpack_np(body[n * k:n * (k + 1)], p, DEG) for k, p in enumerate(PRIMES)]), pair=R.split(body[6 * n:-32], 32), ck=body[-32:])


def ends(f):
    """A failed check ends the run."""
    @functools.wraps(f)
    def go(s, tid, me, **m):
        try:
            return f(s, tid, me, **m)
        except Refused:
            s.mem["runs"].pop((tid, me), None)
            raise
    return go


class Host(Party):
    """A machine with a disk and a memory. A test in base() is always made, and a test in need() or keeps() is a rule that a play may drop. A corrupt host makes no test and erases nothing."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.disk, s.mem = dict(places=[], records=[], by_kid=[], files=[], links={}), dict(batches={}, runs={}, links={})

    def base(s, **tests):
        for name, ok in tests.items():
            if not ok and not s.corrupt:
                raise Refused(name.replace("_", " "))

    def fall(s):
        s.corrupt = True
        return s

    def place(s, com, number): return next((p for p in s.disk["places"] if p["com"] and (com_of(p["com"]), p["number"]) == (com, number)), None)
    def above(s, key, order): return all(k != key or o <= order for k, o in s.disk["files"])

    def record(s, at):
        for r in s.disk["records"]:
            if (r["kid"], r["number"], r["com"]) == tuple(at):
                return s.load(r)
        raise Refused("no such record")

    def load(s, r):
        s.need(the_checksum_at_a_load=lambda: r["sum"] == checksum(r))
        return r

    @step("kind", "order", "key")
    def draw(s, kind, order, key):
        dk, ek = s.net.pair("kem")
        s.disk["places"].append(dict(dk=dk, ek=ek, hk=s.fresh(), kind=kind, order=order, key=key, com=None, number=None, told=False))
        return ek

    @step("com", "number", "kind", "key")
    def join(s, com, number, kind, key):
        p = next((p for p in s.disk["places"] if 1 <= number <= len(com["keys"]) and p["ek"] == com["keys"][number - 1]), None)
        s.base(own_key=p)
        s.need(one_place_for_a_key=p["com"] is None)
        s.need(binding_at_the_draw=(p["kind"], p["order"]) == (kind, com["order"]) and (kind == "dealing" or p["key"] == key))
        if p["com"]:      # a second place under this key, with the binding of the first
            s.disk["places"].append(p := dict(p, hk=s.fresh(), told=False))
        if not s.keeps("binding at the draw"):
            p.update(kind=kind, order=com["order"], key=key)
        p.update(com=com, number=number)
        return True

    def link(s, dealer, com, number):
        """The key lies in memory until the handing is stored or refused. With lasting set it lies on disk, serves one record and goes with its share."""
        if s.place(com, number):
            return (s.disk if s.net.lasting else s.mem)["links"].setdefault((dealer, com, number), s.net.rng.bytes(32))

    def clear(s, gone, runs=True):
        s.mem["batches"] = {k: x for k, x in s.mem["batches"].items() if not gone(x["of"])}
        if runs:
            s.mem["runs"] = {k: x for k, x in s.mem["runs"].items() if not (x["of"] and gone(x["of"]))}

    def write(s, p, **rec):
        records, key, at = s.disk["records"], key_of(rec["gk"]), (kid_of(rec["gk"]), rec["number"], rec["com"])
        s.base(no_share_at_the_place=all((r["number"], r["com"]) != at[1:] for r in records), no_higher_key_file=s.above(key, rec["order"]))
        s.need(one_record=all((r["kid"], r["number"]) != at[:2] for r in records), binding_at_a_write=p["key"] in (None, key))
        if s.keeps("a write clears"):
            s.clear(lambda r: all(r is not x for x in records) and ((r["kid"], r["number"]) == at[:2] or (r["number"], r["com"]) == at[1:]))
        p["key"] = key
        records.append(dict(rec, kid=at[0], approvals=[], sum=checksum(rec)))

    @step("dealer", "gk", "number", "com", "order", "origin", "body", "tag")
    def take(s, **m):
        at, p, gk = (m["dealer"], m["com"], m["number"]), s.place(m["com"], m["number"]), m["gk"]
        key = s.disk["links"].get(at) if s.net.lasting else s.mem["links"].pop(at, None)
        got = key and unseal(key, m)
        s.base(link=got, place=p)
        s.need(the_form_of_a_dealt_record=gk[:64] == gk[-64:] and m["order"] == 0 and not any(m["origin"]))
        s.base(a_told_place=p["kind"] == "dealing" and not p["told"], sizes=(gk[64], gk[65], m["order"]) == (p["com"]["T"], len(p["com"]["keys"]), p["order"]))
        s.write(p, gk=gk, number=m["number"], com=m["com"], order=0, origin=m["origin"], mark=True, **got)
        return True

    def lose(s, at): s.disk["records"][:] = [r for r in s.disk["records"] if (r["kid"], r["number"], r["com"]) != at]      # a fault of the disk

    def overwrite(s, at, values, n=DEG):
        """A blind write over the first n values of a stored share."""
        next(r for r in s.disk["records"] if (r["kid"], r["number"], r["com"]) == at)["share"][:, :n] = values

    @step("at")
    def remove(s, at):
        """A word of the operators, for a key that they destroy."""
        r = s.record(at)
        s.lose(at)
        s.disk["links"] = {k: x for k, x in s.disk["links"].items() if k[1:] != (r["com"], r["number"])}
        s.clear(lambda x: x is r, s.keeps("a removal ends runs"))
        return True

    @step("at", "S", "msg")
    def approve(s, at, S, msg):
        """The word names kid, number and committee. Where it does not stay with its record, the host keeps what C7 reads: kid, S and the message."""
        s.corrupt or s.net.words.append(("approve", s.name, at[2], msg))
        r = s.record(at) if s.keeps("an approval names a stored record") or s.keeps("an approval stays with its record") else None
        (r["approvals"] if s.keeps("an approval stays with its record") else s.disk["by_kid"]).append((at[0], list(S), msg))
        return True

    def call(s, f, *a):
        try:
            return f(*a) or True
        except R.Refuse as e:
            raise Refused(None if s.corrupt else e.args[0])

    @step("at", "label", "task")
    def P1(s, at, label, task):
        r = s.record(at)
        ok = lambda kid, S, ctx, M: s.corrupt or (r["mark"] if isinstance(M, Filed) else (kid, S, M) in r["approvals"] + s.disk["by_kid"])
        party = R.Party(dict(group=r["gk"], i=r["number"], share=R.pack_modQ(r["share"]), ck=r["ck"], pair=r["pair"]), s.net.tables[r["gk"][-64:]], ok, s.fresh)
        s.mem["batches"][label] = dict(of=r, party=party)
        return s.call(party.P1, task)

    @step("label", "name", "text", "msg?")
    def go(s, label, name, text, msg=None):
        """P2, P3, End, R1, R2 or R3 of this batch. A request for R1 with no message asks for the key file, which the host forms from its record."""
        b = s.mem["batches"].get(label)
        s.base(batch=b and any(b["of"] is r for r in s.disk["records"]))
        more = (b"", report_of(b["of"])[1] if msg is None else msg) if name == "R1" else ()
        return s.call(getattr(b["party"], name), text, *more)

    @step("report", "sig")
    def file(s, report, sig):
        """Step 3 of section 9 of key generation."""
        order, key, places = int.from_bytes(report[:8], "little"), key_of(report[72:-64]), s.disk["places"]
        s.base(signature=ml.verify_internal(key[:1952], R.key_file_form(report), sig), key_of_a_place=any(p["key"] == key for p in places))
        s.disk["files"].append((key, order))
        if not s.corrupt:
            old = [p for p in places if p["key"] == key and p["order"] < order]
            gone = {(com_of(p["com"]), p["number"]) for p in old if p["com"]}
            s.clear(lambda r: (r["com"], r["number"]) in gone)
            s.mem["runs"] = {k: x for k, x in s.mem["runs"].items() if all(x["p"] is not p for p in old)}
            s.disk["places"] = [p for p in places if all(p is not x for x in old)]
            s.disk["records"] = [r for r in s.disk["records"] if (r["com"], r["number"]) not in gone]
            for where in (s.disk, s.mem):
                where["links"] = {k: x for k, x in where["links"].items() if k[1:] not in gone}
            if s.keeps("no copy stays"):
                [p.update(dk=None) for p in s.disk["places"] if p["ek"] in {x["ek"] for x in old}]
        return True

    # A move. Old party j has the number j, and new party i the number 128 + i.
    def coins(s, r, me, use, n, view): return PRF(r["coin"], "reshare-draw", me, r["fresh"], use, n, view)

    @step("request", "gk", "old", "new", "side", "number")
    def tell(s, request, gk, old, new, side, number):
        """Admission and step 1, on a word of the operator."""
        s.corrupt or s.net.words.append(("tell", s.name, request, side))
        S, keys, p = list(request[192:]), old["keys"] + new["keys"], s.place(com_of(old if side == "old" else new), number)
        s.base(hashes=request[:192] == kid_of(gk) + com_of(old) + com_of(new), sizes=(gk[64], gk[65]) == (old["T"], len(old["keys"])), R1=rising(S) and len(S) >= old["T"] and 1 <= S[0] and S[-1] <= gk[65],
               R2=new["order"] > old["order"], distinct_keys=len(set(keys)) == len(keys), no_higher_key_file=s.above(key_of(gk), old["order"]), place=p)
        rec = s.record((kid_of(gk), number, com_of(old))) if side == "old" else None
        if rec:
            s.base(R1=number in S)
        else:
            s.base(binding=(p["kind"], p["key"]) == ("resharing", key_of(gk)), no_share_at_the_place=all((r["com"], r["number"]) != (com_of(new), number) for r in s.disk["records"]), table=gk[-64:] in s.net.tables)
            p["told"] = True
        me, tid = number + 128 * (not rec), Hash("reshare-task", request)
        r = s.mem["runs"][tid, me] = dict(p=p, of=rec, S=S, gk=gk, new=new, fresh=s.fresh(48), coin=rec["ck"] if rec else p["hk"], stage=1)
        to = {j: old["keys"][j - 1] for j in S if not rec} | {128 + i: k for i, k in enumerate(new["keys"], 1) if 128 + i != me}
        r["nonce"], r["sent"] = s.coins(r, me, "nonce", 0, tid).read(64), {j: s.net.encaps(k, s.coins(r, me, "capsule", j, tid).read(32)) for j, k in to.items()}
        return dict(nonce=r["nonce"], cts={j: x[0] for j, x in r["sent"].items()})

    def run(s, tid, me, stage):
        r = s.mem["runs"].get((tid, me))
        s.base(no_such_run=r and r["stage"] == stage)
        r["stage"] = stage + 1
        return r

    def source(s, r, me):
        """The record that an old run reads. With the rule dropped the host finds one by kid and number, or by the place of the run."""
        same = (lambda x: x is r["of"]) if s.keeps("a run reads its record alone") else (lambda x: s.place(x["com"], x["number"]) is r["p"]) if s.net.by_place else (lambda x: (x["kid"], x["number"]) == (r["of"]["kid"], me))
        for x in s.disk["records"]:
            if same(x):
                return s.load(x)
        raise Refused("the record of the run")

    @step("tid", "me", "nonces", "cts")
    @ends
    def joined(s, tid, me, nonces, cts):
        r = s.run(tid, me, 1)
        s.base(own_nonce=nonces[me] == r["nonce"], a_key_to_decapsulate=r["p"]["dk"])
        r["rid"] = rid = Hash("reshare-id", tid, bytes(r["S"]), b"".join(nonces[x] for x in sorted(nonces)))
        r["k"] = {j: pair_key(tid, me, j, ss, s.net.decaps(r["p"]["dk"], cts[j]), ct, cts[j]) for j, (ct, ss) in r["sent"].items()}
        if me < 128:
            r["k"].update({j: s.source(r, me)["pair"][j - 1] for j in r["S"] if j != me})
        return {j: tag(r["k"][j], rid, me, j, "joined", me, rid) for j in r["S"] if j != me}

    @step("tid", "me", "tags")
    @ends
    def deal(s, tid, me, tags):
        r = s.run(tid, me, 2)
        rid, T, good = r["rid"], r["new"]["T"], lambda j: tags.get(j) == tag(r["k"][j], r["rid"], me, j, "joined", j, r["rid"])
        s.base(tags_of_new_parties=all(good(j) for j in r["k"] if j > 128))
        s.need(tags_among_dealers=all(good(j) for j in r["k"] if j < 128))
        rec = s.source(r, me)
        draws = gauss(PRF(rec["ck"], "reshare-draw", me, r["fresh"], "blinds", 0, rid).read(16 * 27 * BL)).reshape(BL, 27)
        fix = {0: np.concatenate([lag(r["S"], me) * rec["share"] % PC, residues(draws.astype(object) @ np.array(CHAIN, object))], 1)}
        fix.update({i: stream(r["k"][128 + i], rid, me, 128 + i, "point") for i in range(1, T)})
        new = range(1, len(r["new"]["keys"]) + 1)
        s.corrupt or s.mem["runs"].pop((tid, me))
        return dict(tags={i: tag(r["k"][128 + i], rid, me, 128 + i, "dealt", me, rid) for i in new}, points={i: (through(fix, i) + stream(r["k"][128 + i], rid, me, 128 + i, "pad")) % PC for i in new if i >= T})

    @step("tid", "me", "tags", "points")
    @ends
    def add(s, tid, me, tags, points):
        r = s.run(tid, me, 2)
        rid = r["rid"]
        s.need(tags_on_a_dealing=all(tags.get(j) == tag(r["k"][j], rid, j, me, "dealt", j, rid) for j in r["S"]))
        r["x"] = sum(stream(r["k"][j], rid, j, me, "point") if me - 128 < r["new"]["T"] else points[j] - stream(r["k"][j], rid, j, me, "pad") for j in r["S"]) % PC
        r["own"] = s.coins(r, me, "weights", 0, rid).read(64)
        return r["own"]

    def among(s, r, me, name, view, sent): return {j: tag(k, r["rid"], me, j, name, me if sent else j, view) for j, k in r["k"].items() if j > 128}

    @step("tid", "me", "fresh")
    @ends
    def weigh(s, tid, me, fresh):
        r = s.run(tid, me, 3)
        s.base(own_bytes=fresh[me - 129] == r["own"])
        r["list"], r["view"] = b"".join(fresh), Hash("reshare-view", r["rid"], b"".join(fresh))
        return s.among(r, me, "weights", r["view"], True)

    @step("tid", "me", "tags")
    @ends
    def lists(s, tid, me, tags):
        r = s.run(tid, me, 4)
        s.base(tags_on_the_weights=tags == s.among(r, me, "weights", r["view"], False))
        r["mine"] = (weighed(weights(r["rid"], r["list"]), phases(s.net.tables[r["gk"][-64:]], r["x"][:, :DEG])) + r["x"][:, DEG:]) % PC
        return r["mine"]

    @step("tid", "me", "lists")
    @ends
    def store(s, tid, me, lists):
        r = s.run(tid, me, 5)
        i, new, first = me - 128, r["new"], {n: lists[n] for n in range(1, r["new"]["T"] + 1)}
        s.base(R3=(lists[i] == r["mine"]).all(), R4=all((through(first, n) == x).all() for n, x in lists.items()), R5=all(abs(centred(v)) < 2**85 for v in lift(through(first, 0))))
        handle = Hash("reshare-handle", r["view"], b"".join(R.pack_modQ(lists[n]) for n in sorted(lists)))
        share, N = r["x"][:, :DEG], len(new["keys"])
        pair = [PRF(r["k"][128 + n], "stored", r["rid"], min(i, n), max(i, n)).read(32) if n != i else bytes(32) for n in range(1, N + 1)]
        ck = PRF(r["coin"], "coin-key", handle, Hash("record", R.pack_modQ(share), b"".join(pair))).read(32)
        s.write(r["p"], gk=handle + bytes([new["T"], N]) + key_of(r["gk"]), number=i, com=com_of(new), order=new["order"], origin=r["gk"][:64], mark=False, share=share, pair=pair, ck=ck,
                expected=s.among(r, me, "stored", handle, False))
        s.corrupt or s.mem["runs"].pop((tid, me))
        return dict(handle=handle, tags=s.among(r, me, "stored", handle, True))

    @step("at", "tags")
    def mark(s, at, tags):
        s.base(last_tags=tags == s.record(at)["expected"])
        s.record(at)["mark"] = True
        return True


def checksum(r): return Hash("stored", r["gk"], r["number"], R.pack_modQ(r["share"]), *r["pair"], r["ck"], r["order"], r["com"], r["origin"])[:32]


def report_of(r):
    report = r["order"].to_bytes(8, "little") + r["com"] + r["gk"] + r["origin"]
    return report, Filed(R.key_file_form(report))


# The network. It relays, holds back or makes up messages, and reads only hosts that are corrupt.
def seen(host):
    assert host.corrupt, "an honest host is read"
    return host


def machines(net, letter, N, bad=()): return [Host(net, letter + str(i), i in bad) for i in range(1, N + 1)]


def committee(hosts, T, order, key=None, listed={}):
    """New places. listed names keys that the list takes from other places, and a host that refuses such a key draws a new one."""
    kind = "resharing" if key else "dealing"
    for keys in (listed, {}):
        com = dict(T=T, order=order, keys=tuple(keys.get(i) or h.draw(kind=kind, order=order, key=key) for i, h in enumerate(hosts, 1)))
        if all([h.join(com=com, number=i, kind=kind, key=key) for i, h in enumerate(hosts, 1)]):
            return com


class Held:
    def __init__(k, gk, com, hosts, origin=bytes(64)): k.gk, k.com, k.hosts, k.origin, k.net, k.pk, k.T = gk, com, hosts, origin, hosts[0].net, gk[66:2018], com["T"]
    def at(k, i): return (kid_of(k.gk), i, com_of(k.com))
    def rec(k, i): return seen(k.hosts[i - 1]).record(k.at(i))
    def approve(k, S, msg, who=None): return [k.hosts[i - 1].approve(at=k.at(i), S=S, msg=msg) for i in who or S]


def scene(net, bad=(), T=2, N=3, skip=(), key="one", hosts=None, com=None):
    """An honest dealer hands out a key, but for the numbers in skip."""
    hs, D = hosts or machines(net, "A", N, bad), Dealer(net, "dealer of " + key, T, N, key)
    K = Held(D.gk, com or committee(hs, T, 0), hs)
    K.late = lambda i, held=False: D.hand(hs[i - 1], i, K.com, held)
    [K.late(i) for i in range(1, N + 1) if i not in skip]
    return K


def planted(K, com, hosts, numbers, gk=None):
    """A corrupt dealer takes the group key of K, which is published or known to a corrupt holder, or gk, and hands records on this list. took tells which hosts stored them."""
    E = Dealer(K.net, "second dealer", K.gk[64], K.gk[65], copy=gk or K.gk)
    F = Held(E.gk, com, hosts)
    F.dealer, F.took = E, {i: E.hand(hosts[i - 1], i, com) for i in numbers}
    return F


def stranger(K, host, number, *more):
    """The same on a list whose other lines are the adversary's."""
    hs = [host if i == number else Host(K.net, "X%d" % i, True) for i in range(1, K.gk[65] + 1)]
    return planted(K, committee(hs, K.T, 0), hs, (number, *more))


class Session:
    """One batch of seven attempts under the group key gk. who gives host and record for each signer, and passed the steps that all of them took."""

    def __init__(x, gk, who):
        x.gk, x.who, x.co, x.passed, x.sent, x.label = gk, who, R.Coordinator(gk), [], 0, next(iter(who.values()))[0].net.rng.bytes(16)
        task = x.co.task(1, sorted(who))
        m = x.took("P1", {i: h.P1(at=at, label=x.label, task=task) for i, (h, at) in who.items()})
        m = m and x.all("P2", x.co.relay(m))
        m = m and x.all("P3", x.co.relay(m))
        x.live = bool(m and x.all("End", x.co.after_P3(m)))

    def took(x, name, m):
        if all(m.values()):
            x.passed.append(name)
            return m

    def all(x, name, text, **more): return x.took(name, {i: h.go(label=x.label, name=name, text=text, **more) for i, (h, _) in x.who.items()})
    def party(x, i): return seen(x.who[i][0]).mem["batches"][x.label]["party"]

    def attempt(x, j, msg, probe=None):
        """R1 to R3 on attempt j. probe names a corrupt signer, from which the public values of R2 are kept. sent counts the attempts on which all sent lock and response."""
        m = x.all("R1", x.co.start([j], b"", msg), **({} if isinstance(msg, Filed) else dict(msg=msg)))
        x.two = m = m and x.all("R2", x.co.after_R1(m))
        if m and probe and x.co.pick:
            b = x.party(probe).b
            x.kept = (j, b["ses"]["view2"], b["att"][j]["hv"], b["att"][j]["cv"])
        m = m and x.all("R3", x.co.v_list(x.co.after_R2(m)))
        x.live, x.sent = bool(m), x.sent + bool(m and x.co.pick)
        return m and x.co.pick and x.co.Finish(j, m)

    def spend(x, msg, count, probe=None): return [bool(x.attempt(j, msg, probe)) for j in range(count) if x.live]


def sign(K, S, msg, who=None):
    """Attempts until one signs or a step is refused."""
    for _ in range(3):
        x = Session(K.gk, who or {i: (K.hosts[i - 1], K.at(i)) for i in S})
        for j in range(7):
            if not x.live:
                return None
            if sig := x.attempt(j, msg):
                return sig


def signs(K, S, msg):
    K.approve(S, msg)
    sig = sign(K, S, msg)
    return bool(sig) and stock(K.pk, msg, sig) and not stock(K.pk, msg + b"x", sig)


class Move:
    def __init__(m, K, hosts, T=2, S=(1, 2), order=None):
        m.K, m.net, m.hosts, m.S, m.T = K, K.net, hosts, list(S), T
        m.com = committee(hosts, T, order or K.com["order"] + 1, key_of(K.gk))
        m.request = kid_of(K.gk) + com_of(K.com) + com_of(m.com) + bytes(S)
        m.tid, m.news, m.dealt = Hash("reshare-task", m.request), list(range(129, 129 + len(hosts))), {}

    def host(m, x): return m.K.hosts[x - 1] if x < 128 else m.hosts[x - 129]
    def agreed(m): return sum(h.corrupt or ("tell", h.name, m.request, "old") in m.net.words for h in m.K.hosts) >= m.K.T

    def tell(m, *old):
        """The operators of these old parties and of all new ones give their word."""
        got = {x: m.host(x).tell(request=m.request, gk=m.K.gk, old=m.K.com, new=m.com, side="old" if x < 128 else "new", number=x % 128) for x in [*old, *m.news]}
        m.first = {x: y for x, y in got.items() if y}
        return m

    def join(m):
        """The reply of step 1, and step 2. The network makes up nonce and ciphertexts of a dealer with no run, and knows their secrets."""
        m.made = {(j, i): m.net.encaps(m.com["keys"][i - 129], m.net.rng.bytes(32)) for j in m.S if j not in m.first for i in m.news}
        m.ct = lambda a, b: m.first[a]["cts"][b] if a in m.first else m.made[a, b][0]
        nonces = {x: m.first[x]["nonce"] if x in m.first else m.net.rng.bytes(64) for x in m.S + m.news}
        m.rid = Hash("reshare-id", m.tid, bytes(m.S), b"".join(nonces.values()))
        m.two = {x: m.host(x).joined(tid=m.tid, me=x, nonces=nonces, cts={y: m.ct(y, x) for y in m.first[x]["cts"]}) for x in m.first}
        return m

    def forged(m, j, to, key): return {j: tag(key, m.rid, j, to, "joined", j, m.rid)}

    def deal(m, j, more={}):
        r = m.host(j).deal(tid=m.tid, me=j, tags={**{x: y[j] for x, y in m.two.items() if y and x != j}, **more})
        m.dealt.update({j: r} if r else {})
        return r

    def lists(m):
        """Steps 4 to 6. Zeros stand for the points of a dealer that has not dealt."""
        each = lambda f: (lambda r: r if all(y is not None for y in r.values()) else None)({x: f(m.host(x), x) for x in m.news})
        zero = np.zeros((6, DEG + BL), np.int64)
        r = each(lambda h, x: h.add(tid=m.tid, me=x, tags={j: d["tags"][x - 128] for j, d in m.dealt.items()}, points={j: m.dealt[j]["points"].get(x - 128) if j in m.dealt else zero for j in m.S}))
        m.fresh = r and list(r.values())
        r = r and each(lambda h, x: h.weigh(tid=m.tid, me=x, fresh=m.fresh))
        r = r and each(lambda h, x: h.lists(tid=m.tid, me=x, tags={y: t[x] for y, t in r.items() if y != x}))
        m.listed = r and {x - 128: y for x, y in r.items()}
        return m.listed

    def store(m, lists, who=None):
        r = {i: m.hosts[i - 1].store(tid=m.tid, me=128 + i, lists=lists) for i in who or lists}
        if all(r.values()):
            K = Held(r[min(r)]["handle"] + bytes([m.T, len(m.hosts)]) + key_of(m.K.gk), m.com, m.hosts, m.K.gk[:64])
            who or [m.hosts[i - 1].mark(at=K.at(i), tags={128 + n: y["tags"][128 + i] for n, y in r.items() if n != i}) for i in r]
            return K

    def whole(m):
        m.tell(*m.S).join()
        return all([m.deal(j) for j in m.S]) and m.lists() and m.store(m.listed)

    def key(m, j, i): return seen(m.hosts[i - 1]).mem["runs"][m.tid, 128 + i]["k"][j]      # toward a corrupt new party

    def point(m, j, i, k=None):
        """The point of dealer j at new party i, from the key of the two."""
        k = k or m.key(j, i)
        return (stream(k, m.rid, j, 128 + i, "point") if i < m.T else m.dealt[j]["points"][i] - stream(k, m.rid, j, 128 + i, "pad"))[:, :DEG] % PC

    def opened(m, j): return through({i: m.point(j, i) for i in range(1, m.T + 1)}, 0)      # what j dealt to a list of the adversary


def retire(K, S, hosts):
    """The key file of K, signed by S and handed to these hosts."""
    report = K.com["order"].to_bytes(8, "little") + com_of(K.com) + K.gk + K.origin
    sig = sign(K, S, Filed(R.key_file_form(report)))
    return bool(sig) and all([h.file(report=report, sig=sig) for h in hosts])


# Judges. They alone read the true key and the words of honest parties.
def the_key(K, guess, name="one"):
    sec, L = born(name)
    return bool((guess % PC == sec["ok"].reshape(1, DEG) % PC).all()) and forges(L, K.pk, guess % PC, K.net.rng)


def unapproved(K, msg, sig): return bool(sig) and stock(K.pk, msg, sig) and not any(w[0] == "approve" and w[2:] == (com_of(K.com), msg) for w in K.net.words)
def untold(K): return not any(w[0] == "tell" and w[2][:128] == kid_of(K.gk) + com_of(K.com) for w in K.net.words)


def plays(table, idle=(), always=(), honest=()):
    """table and idle hold rows (rules, text, plays). A row of table passes if each play works with the rules dropped and none under all rules, and a row of idle if none works with its rules dropped.
    always holds rows (text, play, outcome) under all rules, and honest holds runs. Each line names the tests at which honest hosts refused."""
    bad, met, done = [], set(), {}

    def run(play, drop=()):
        if (play, drop) not in done:
            net = World(len(done), drop)
            done[play, drop] = bool(play(net)), list(dict.fromkeys(r for _, _, r in net.refused if r))
            met.update(net.met)
        return done[play, drop]

    def say(ok, text, runs):
        why = list(dict.fromkeys(r for _, rs in runs for r in rs))
        bad.append(not ok)
        print("ok  " if ok else "FAIL", text + ("; refused at " + ", ".join(why) if why else ""), flush=True)

    for text, play in honest:
        say(run(play)[0], "honest run: " + text, [run(play)])
    for rules, text, ps in table:
        gone, kept = [run(p, tuple(rules.split(", "))) for p in ps], [run(p) for p in ps]
        say(all(o for o, _ in gone) and not any(o for o, _ in kept), "%s [dropped: %s]: %d of %d, and %d under all rules" % (text, rules, sum(o for o, _ in gone), len(ps), sum(o for o, _ in kept)), kept)
    for rules, text, ps in idle:
        gone = [run(p, tuple(rules.split(", "))) for p in ps]
        say(not any(o for o, _ in gone), "no gain: %s [dropped: %s]: %d of %d" % (text, rules, sum(o for o, _ in gone), len(ps)), gone)
    for text, play, want in always:
        say(run(play)[0] == want, "under all rules: %s: %s" % (text, "yes" if run(play)[0] else "no"), [run(play)])
    named = {r for rules, _, _ in (*table, *idle) for r in rules.split(", ")}
    say(named <= met, "each rule that a row drops is a rule of the hosts", [])
    sys.exit(any(bad))
