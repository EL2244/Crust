"""The roles of the dealt wrap for dealt_wrap_inputs.py (proofs/dealt-wrap.md, Tables A to D), at full size.

A dealer, signers and a coordinator take messages and make most tests of the tables. Most tests and some formed values have a name, and a net can drop what has one. Step 3 reads c, w1, k and dgV from the record with no name.
Signatures and sealed boxes are ideal, streams come from a generator that a hash seeds, and a set is named in messages by a hash of its name.
The dealer keeps no cap or count for the filter, draws again with no bound of 64 and stores whole corrections.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import copy
import functools
import hashlib
import numpy as np
import _fips204 as fips
from _fips204 import Q, BETA, G1, G2, OMEGA, centre, challenge, expand_a, high_bits, pk_encode, power2round, sample_in_ball, sig_encode
from _inputs_kit import H, Net, Party, Refused, controls, flow, rising, step, wire, xor
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

M, Y0, V0, P, TOP = 1047997, G1 - 288, 261880, 397, 2 ** 64
SLOTS, NONE = (8, 21, 24, 28, 32), "no vector"      # those of the text, and 8 for short plays
FWD, BACK = (f(np.eye(256, dtype=np.int64)).astype(float) for f in (fips.ntt, fips.intt))
IDX = (np.arange(256)[None] - np.arange(256)[:, None]) % 256
SGN = np.where(np.arange(256)[None] < np.arange(256)[:, None], -1, 1)
SHIFTS = np.arange(-BETA, BETA + 1)
TERMS = dict(D="response term", Dh="digest term", O="request term", d="filter term")


def by(v, W):
    v = v % Q
    return ((((v >> 12).astype(float) @ W).astype(np.int64) % Q << 12) + ((v & 4095).astype(float) @ W).astype(np.int64)) % Q


def neg(a): return a[..., IDX] * SGN      # row i holds X^i times a
def gen(*a): return np.random.default_rng(np.frombuffer(flow(16, *a), np.uint32))
def G64(*a): return flow(64, "G", *a)
def limbs(b): return np.array([int.from_bytes(b, "little") >> 19 * i & 2 ** 19 - 1 for i in range(27)])
def pad(use, at, key): return gen(use, at, key).integers(0, *dict(w=(16, (6, 256)), V=(2 ** 19, (6, 256)), m=(576, (5, 256)), xi=(M, (5, 256)))[use])
def label(nid, alpha): return nid, alpha % TOP      # a number fills 8 bytes
def weight(i, S): return functools.reduce(lambda w, j: w * j * pow(j - i, -1, Q) % Q, (j for j in S if j != i), 1)
def form_m(ctx, msg): return bytes([0, len(ctx) & 255]) + ctx + msg
@functools.lru_cache(8)
def matrix(rho): return expand_a(rho)
@functools.lru_cache(32)
def _neg(b, n): return neg(np.frombuffer(b, np.int64).reshape(n, 256)).astype(float)
def Av(pk, v): return by((matrix(pk[:32]) * by(v, FWD)[None]).sum(1), BACK)
def cm(c, v): return (v.astype(float) @ _neg(c.tobytes(), 1)[0]).astype(np.int64)
def star(D, a): return (D.reshape(11, 1280).astype(float) @ _neg((a % M).tobytes(), 5).transpose(0, 2, 1).reshape(1280, 256)).astype(np.int64) % M


def on(net, rule):
    net.met.add(rule)
    return rule not in net.drop


def fields(net, *pairs): return [x for rule, x in pairs if on(net, rule)]
def dg_of(net, at, k, ctw, dgV): return G64("dg", at, *fields(net, ("k in dg", k), ("ctw in dg", ctw), ("dgV in dg", dgV)))
def dgv_low(net, at, kap, ctV): return G64("dgV low", at, *fields(net, ("key in dgV", kap), ("ctV in dgV", ctV)))
def rq_of(net, at, Mp, mu, dg): return G64("rq", at, Mp if on(net, "message in rq") else mu, dg)
def mu_of(net, pk, Mp): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + net.alias.get(Mp, Mp)).digest(64)      # alias plants a collision of H


def test_a(psi): return bool(psi.min() >= BETA and psi.max() < M - BETA)      # on the integers that are shown


def tests(pk, t, w1, c, psi, Vh):
    v = ((16 * (Av(pk, psi - Y0) - cm(c, t) + V0 + Vh) % Q + w1) >> 4) - V0
    e = centre(cm(c, power2round(t)[1]))
    return test_a(psi), bool(v.min() >= -261683 and v.max() <= 261681), bool(((v + 10 + e > G2) | (v - 8 + e <= -G2)).sum() <= OMEGA)


def second(pk, t, D): return (t - Av(pk, D - 4) + 4) % Q


def taylor(net, pk, t, D):
    """The coefficients in X of the product over b of E - b - X, for the loaded key and two rows of t - A s."""
    E = np.concatenate([(D - 4).ravel(), (second(pk, t, D)[:2] - 4).ravel()]) % Q
    c = np.zeros((10, 1792), np.int64)
    c[0] = 1
    for b in range(-4, 5):
        c = (c * ((E - b) % Q) - np.vstack([0 * c[:1], c[:-1]])) % Q
    c[:, :1280] *= on(net, "short part")
    c[:, 1280:] *= on(net, "rows part")
    return c


def shape(use, J):
    return dict(D=(M, (11, 5, 256)), Dh=(M, (11, 27)), O=(M, (11, 27)), r=(Q, (5, 256)), rM=(M, (5, 256)), Dr=(M, (11, 256)), kS=(Q, (9,)), g=(Q, (9, 10, 1792)), r2=(Q, (6, 256)),
                s=(M, (5, 256)), U=(M, (11, 256)), kw=(256, (32,)), xi=(M, (5, 256)), R=(M, (11,)), k2=(M, (11,)), x=(Q, (6, 256)), a=(P, (J, 256)), e=(P, (J, 2816)), rr=(P, (J,)),
                T=(P, (J, P)), d=(P, (J,)), u=(P, (256,)), ue=(P, (2816,)), u0=(P, ()))[use]


class Shares:
    """What a seed gives under the name of a set or an attempt."""
    pub = 0

    def __init__(s, net, seed, nid, J): s.net, s.seed, s.nid, s.J, s.memo, s.last = net, seed, nid, J, {}, {}

    def __call__(s, use, alpha=None):
        if alpha is not None and len(s.last) > 60:
            s.last = {}
        memo, k = s.memo if alpha is None else s.last, (use, alpha)
        if k not in memo:
            m, sh = shape(use, s.J)
            memo[k] = gen(s.seed, use, s.nid if alpha is None else label(s.nid, alpha)).integers(0, m, sh) * (use not in TERMS or on(s.net, TERMS[use]))
        return memo[k]

    def key(s, bit, D):
        """Shares of the key modulo M and of its tag."""
        if bit:
            return s("s"), s("U")
        k = "key", D.tobytes()
        if k not in s.memo:
            s.memo[k] = (s.pub * (D - 4) - s("rM")) % M, ((0 if s.pub else star(s("D"), D - 4)) - s("Dr")) % M
        return s.memo[k]


class Corrections(Shares):
    """The part of the store. Free values have none."""
    pub = 1

    def __init__(s, J, once): s.J, s.memo, s.att = J, {(k, None): v for k, v in once.items()}, {}
    def __call__(s, use, alpha=None): return s.memo.get((use, None), 0) if alpha is None else s.att[alpha % TOP].get(use, 0) if alpha % TOP in s.att else 0


def e_load(g, lam, point): return (lam * point + g("r")) % Q
def e_check(g, pi): return (g("kS") + g("g").reshape(9, -1) @ pi.ravel()) % Q
def e_resp(g, a, c, bit, D): return (g("xi", a) + cm(c, g.key(bit, D)[0])) % M
def e_low(g, a, c, pk, t, D): return (g("x", a) - 16 * cm(c, ((second(pk, t, D) - 4 if g.pub else 0 * t) - g("r2")) % Q)) % Q
def public(pk, t, D, c): return cm(c, np.concatenate([D - 4, second(pk, t, D) - 4])).ravel() % P


def e_lock(g, a, c, bit, D, psi, dg, rq):
    o = g("R", a) + g.key(bit, D)[1] @ c + g("O") @ limbs(rq)
    return (o if g.pub else o - g("D").reshape(11, -1) @ (psi.ravel() % M) % M - g("Dh") @ limbs(dg)) % M


def e_f1(g, a, c, cF): return (g("a", a) @ c + g("rr", a) + (0 if cF is None else g("e", a) @ cF)) % P


def e_f2(g, a, c, cF, v):
    T, d = g("T", a).ravel(), g("d", a) + np.zeros(g.J, np.int64)      # the tables lie in one stream
    return int(sum(T[(j * P + x) % len(T)] - d[j] * x for j, x in v) + g("u", a) @ c + g("u0", a) + (0 if cF is None else g("ue", a) @ cF)) % P


class Wire(Net):
    """A net with sealed boxes. Whoever holds a link opens the boxes toward it, and anyone seals."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.boxes, n.alias = {}, {}

    def seal(n, link, content):
        box = n.rng.bytes(16)
        n.boxes[box] = link, wire(content)
        return box

    def unseal(n, link, box):
        if n.boxes.get(box, (None,))[0] != link:
            raise Refused("link")
        return wire(n.boxes[box][1])


def held(d, k):
    if d.get(k) is None:
        raise Refused("not held")
    return d[k]


class Dealer(Party):
    """desc comes from its operator: pk, t, T, links of the group, J, and the key if it holds one."""

    def __init__(s, net, desc):
        super().__init__(net, "dealer")
        (s.sk, s.vk), s.desc, s.sets, s.truth = net.pair("sig"), desc, {}, {}
        s.beside = {}      # links from a start for another key

    @step("S", "form", "links?", "J?")
    def serve(s, S, form, links=None, J=None):
        d = s.desc if s.keeps("own start") else dict(s.desc, links={**s.beside, **s.desc["links"]})
        s.need(list_size=len(S) == d["T"], list_distinct=len(set(S)) == len(S), list_members=all(j in d["links"] for j in S))
        J = (d["J"] if s.keeps("dealer slots") or J is None else J) * (form == 7)
        links = {**d["links"], **({} if s.keeps("links") or links is None else links)}
        ends = [held(links, j) for j in S]
        name = dict(pk=d["pk"], th=G64("t", d["t"]), dealer=s.vk, S=tuple(S), form=form, J=J, bit=d["key"] is not None and form != 6, salt=s.fresh(64))
        nid, seeds = H("name", name), [s.fresh() for _ in S]
        Y = [Shares(s.net, x, nid, J) for x in seeds]
        dgS = H("dgS", nid, sum(y("kS") for y in Y) % Q)
        texts = [dict(name=name, to=j, seed=x, dgS=dgS, sig=s.net.sign(s.sk, "seed", nid, j, x, dgS)) for j, x in zip(S, seeds)]
        s.sets[nid] = dict(name=name, Y=Y, mark=0, texts=texts)
        return dict(name=name, boxes=[s.net.seal(x, y) for x, y in zip(ends, texts)])

    @step("set")
    def resend(s, set):
        """No table has this step."""
        s.need(no_old_seed=False)
        return [s.net.seal(s.desc["links"][x["to"]], x) for x in held(s.sets, set)["texts"]]

    def sums(s, st, a=None): return lambda use: sum(y(use, a) for y in st["Y"]) % shape(use, 0)[0]

    @step("set")
    def publish(s, set):
        st = held(s.sets, set)
        nm, Sm, d = st["name"], s.sums(st), s.desc
        out = dict(O=-Sm("O") % M)
        if nm["bit"]:
            return dict(out, s=(d["key"][0] - Sm("s")) % M, U=(star(Sm("D"), d["key"][0]) - Sm("U")) % M)
        r = Sm("r")
        r2 = -Av(nm["pk"], r) % Q
        g, rho = Sm("g"), np.concatenate([r.ravel(), r2[:2].ravel()])
        pw = [np.ones_like(rho)]
        for _ in range(9):
            pw.append(pw[-1] * rho % Q)
        out.update(rM=(r - Sm("rM")) % M, Dr=(star(Sm("D"), r) - Sm("Dr")) % M, g=(g[:, :1] * np.stack(pw)[None] - g) % Q)
        if nm["form"] == 6 or not s.keeps("one form"):
            out["r2"] = (r2 - Sm("r2")) % Q
        return out

    @step("set", "alpha?")
    def write(s, set, alpha=None):
        st = held(s.sets, set)
        a = st["mark"] + 1 if s.keeps("dealer number") or alpha is None else alpha
        s.need(number_fits=a < TOP)
        st["mark"] = max(a, st["mark"])
        nm, rng, at, Sm, So = st["name"], s.net.rng if s.keeps("fresh draws") else gen(set), label(set, a), s.sums(st, a), s.sums(st)
        pk, form, J, out = nm["pk"], nm["form"], nm["J"], dict(alpha=a)
        while True:
            sigma, kap, m2, u = rng.bytes(32), rng.integers(0, M, 11), rng.integers(-9, 9, (6, 256)), rng.integers(0, 16, (6, 256))
            xi = (Sm("xi") + (pad("xi", at, sigma) if form == 7 else 0)) % M
            m = pad("m", at, kap if form != 6 else np.append(kap * s.keeps("both keys"), Sm("k2"))) - 288
            x, V = (16 * (Av(pk, xi - Y0 - m) + m2 + V0) + u) % Q, (16 * (m2 - Av(pk, m)) + u) % Q
            xh = (x - V % 16) % Q
            near = np.nonzero(np.append((xi < 2 * BETA) | (xi >= M - 2 * BETA), (xh < 6288) | (xh >= 8373841)))[0]
            if form != 7 or len(near) <= J:
                break
        w1, kw = (u - x) % 16, functools.reduce(np.bitwise_xor, (y("kw", a) for y in st["Y"])).astype(np.uint8).tobytes()
        ctw, ctV = w1 ^ pad("w", at, kw), V >> 4 ^ pad("V", at, kap if form == 6 else kw)
        dgV = dgv_low(s.net, at, kap, ctV) if form == 6 else G64("dgV", at, ctV)
        dg = dg_of(s.net, at, kw, ctw, dgV)
        out.update(ctw=ctw, ctV=ctV, dgV=dgV, dg=dg, R=(kap + So("D").reshape(11, -1) @ xi.ravel() + So("Dh") @ limbs(dg) - Sm("R")) % M)
        if form == 6 or not s.keeps("one form"):
            out["x"] = (x - Sm("x")) % Q
        if form == 6 and not s.keeps("one form"):
            out["ctV4"] = V >> 4 ^ pad("V", at, kw)      # the stored value as section 4 hides it
        true = dict(xi=xi, m=m, w1=w1, Vh=V >> 4, kap=kap, dg=dg)
        if form == 7:
            if "polys" not in st:
                r = So("r")
                st["polys"] = np.concatenate(s.desc["key"]) if nm["bit"] else -np.concatenate([r, -Av(pk, r) % Q]) % P
            aa, ee, Tab, rr, dd, place = np.zeros((J, 256), np.int64), np.zeros((J, 2816), np.int64), np.zeros((J, P), np.int64), Sm("rr"), Sm("d"), [-1] * J
            for j, n in zip(rng.permutation(J), near):
                if n < 1280:
                    z = (xi.flat[n] + SHIFTS) % M
                    ok = (z >= BETA) & (z < M - BETA)
                else:
                    z = (((xh.flat[n - 1280] - 16 * SHIFTS) % Q + w1.flat[n - 1280]) >> 4) - V0
                    ok = (z >= -261683) & (z <= 261681)
                aa[j], ee[j, n], Tab[j], place[j] = neg(st["polys"][n // 256])[:, n % 256] % P, 1, rng.integers(0, P, P), int(n)
                Tab[j, (SHIFTS[ok] + rr[j]) % P] = 0
            out.update(sigma=sigma, a=(aa - Sm("a")) % P, T=(Tab - Sm("T")) % P, u=(dd @ aa - Sm("u")) % P, u0=(dd @ rr - Sm("u0")) % P)
            if not nm["bit"]:
                out.update(e=(ee - Sm("e")) % P, ue=(dd @ ee - Sm("ue")) % P)
            true.update(Tab=Tab, rr=rr, place=place)
        if len(s.truth) > 8:
            s.truth.pop(next(iter(s.truth)))
        s.truth[at] = true      # for the judge of a play, for the run on different digests under all rules and for what the dealer itself can read
        return out

    def restart(s):
        for st in s.sets.values():
            st["mark"] -= st["mark"] > 0 and not s.keeps("dealer mark lasts")      # an older file


class Signer(Party):
    def __init__(s, net, me):
        super().__init__(net, me)
        s.link, s.words, s.keys, s.sets, s.ok, s.recs, s.kept, s.shared = s.fresh(16), {}, {}, {}, set(), {}, {}, 0

    def expect(s, pk, source, dealer): s.words[pk] = source, dealer      # a word of its operator

    @step("pk", "ctx", "msg")
    def approve(s, pk, ctx, msg):      # a word of its caller
        s.need(context_length=len(ctx) <= 255)
        s.ok.add((pk, ctx, msg))
        return True

    @step("box")
    def key(s, box):
        x = s.net.unseal(s.link, box)
        pk = x["pk"]
        s.need(key_source=s.net.valid(held(s.words, pk)[0], x["sig"], "key", pk, x["T"], x["group"], s.name, x["point"]), one_record=pk not in s.keys)
        s.keys[pk] = x
        return True

    @step("box", "t", "dgS?")
    def take(s, box, t, dgS=None):
        x = s.net.unseal(s.link, box)
        nm = x["name"]
        nid, k, S = H("name", nm), held(s.keys, nm["pk"]), nm["S"]
        mine = [s.words[nm["pk"]][1]] if s.keeps("dealer of this key") else [w[1] for w in s.words.values()]
        s.need(dealer=nm["dealer"] in mine, sender=s.net.valid(nm["dealer"], x["sig"], "seed", nid, x["to"], x["seed"], x["dgS"]), receiver=x["to"] == s.name,
               own_list=s.name in S and len(S) == len(set(S)) == k["T"] and set(S) <= set(k["group"]),
               name_form=(nm["J"] in SLOTS if nm["form"] == 7 else nm["form"] in (4, 6) and nm["J"] == 0) and not (nm["form"] == 6 and nm["bit"]),
               new_name=nid not in s.sets, hash_of_t=t.shape == (6, 256) and G64("t", t) == nm["th"])
        s.sets[nid] = dict(name=nm, g=Shares(s.net, x["seed"], nid, nm["J"]), dgS=x["dgS"] if s.keeps("digest with the seed") or dgS is None else dgS, t=t, mark=0, D=NONE, ready=nm["bit"])
        s.shared = 0
        return True

    def set_(s, nid):
        st = held(s.sets, nid)
        return st, st["name"], held(st, "g")

    @step("set")
    def drop(s, set):
        held(s.sets, set).update(dict(g=None, dgS=None, t=None) if s.keeps("drop erases what was taken") else {}, D=None, ready=False)
        s.recs = {k: r for k, r in s.recs.items() if k[0] != set}
        if not s.keeps("names last"):
            del s.sets[set]

    @step("set", "S?", "pk?")
    def load1(s, set, S=None, pk=None):
        st, nm, g = s.set_(set)
        s.need(bit_unset=not nm["bit"])
        S, pk = nm["S"] if s.keeps("weights") or S is None else S, nm["pk"] if s.keeps("point") or pk is None else pk
        return e_load(g, weight(s.name, S), held(s.keys, pk)["point"])

    @step("set", "D")
    def load2(s, set, D):
        st, nm, g = s.set_(set)
        s.need(bit_unset=not nm["bit"], D_range=D.shape == (5, 256) and D.min() >= 0 and D.max() < Q, D_from_8=D.min() >= 8,
               D2_from_8=lambda: nm["form"] != 7 or second(nm["pk"], st["t"], D).min() >= 8, lost_vector=st["D"] is not None,
               D_once=lambda: st["D"] is None or st["D"] is NONE or (st["D"] == D).all())      # without the rule on a lost vector, it reads as the word
        st["D"] = D
        return e_check(g, taylor(s.net, nm["pk"], st["t"], D))

    @step("set", "kap", "dgS?")
    def load3(s, set, kap, dgS=None):
        st, nm, g = s.set_(set)
        if held(st, "D") is NONE:
            raise Refused("not held")
        s.need(check_digest=H("dgS", set, kap) == (st["dgS"] if s.keeps("stored digest") or dgS is None else dgS))
        st["ready"] = True
        return True

    @step("set", "ctx", "msg", "pairs", "mu?")
    def request(s, set, ctx, msg, pairs, mu=None):
        st, nm, g = s.set_(set)
        nums, own = [a for a, _ in pairs], s.keeps("mark for each name")
        ok = (nm["pk"], ctx, msg) in s.ok if s.keeps("key in the approval") else any(x[1:] == (ctx, msg) for x in s.ok)
        s.need(ready=st["ready"], approved=ok, not_empty=len(nums) > 0, eight_bytes=all(0 <= a < TOP for a in nums), digest_length=all(len(d) == 64 for _, d in pairs),
               rising=rising(nums), above_the_mark=all(a > (st["mark"] if own else s.shared) for a in nums[:1]))
        if any((set, a) in s.recs for a in nums):      # each field of a record is written once; under all rules the mark refuses first
            raise Refused("an open record")
        st["mark"] = s.shared = nums[-1] if nums else 0
        Mp = form_m(ctx, msg) if s.keeps("signed string") else msg
        mu = mu_of(s.net, nm["pk"], Mp) if s.keeps("own mu") or mu is None else mu
        for a, dg in pairs:
            s.recs[set, a] = dict(mu=mu, dg=dg, rq=rq_of(s.net, label(set, a), Mp, mu, dg), sent=False, c=None, lock=False, psi=None, F=0)
        return True

    def rec(s, at, fixed=True):
        r = held(s.recs, at)
        if fixed:
            held(r, "c")
        return (r,) + s.set_(at[0])

    def shut(s, at, **tests):
        """A failed test closes the attempt."""
        try:
            s.need(**tests)
        except Refused:
            if s.keeps("close"):
                del s.recs[at]
            raise

    @step("at")
    def close(s, at): s.recs.pop(at, None)

    @step("at")
    def one(s, at):
        r, st, nm, g = s.rec(at, False)
        r["sent"] = True
        return g("kw", at[1])

    @step("at", "k", "ctw", "dgV")
    def fix(s, at, k, ctw, dgV):
        r, st, nm, g = s.rec(at, False)
        s.need(share_first=r["sent"], c_once=r["c"] is None)
        s.shut(at, digest=dg_of(s.net, label(*at), k, ctw, dgV) == r["dg"])
        w1 = (ctw ^ pad("w", label(*at), k)) & 15
        r.update(k=k, dgV=dgV, w1=w1, c=sample_in_ball(challenge(r["mu"], w1)))
        s.kept = {at: copy.deepcopy(r)}      # only a party without both rules on records reads this copy
        return True

    @step("at", "part", "cut", "c?", "alpha?", "set?")
    def two(s, at, part, cut, c=None, alpha=None, set=None):
        r, st, nm, g = s.rec(at)
        if not s.keeps("set of the record") and set is not None:
            st, nm, g = s.set_(set)
        c, a = r["c"] if s.keeps("c of the record") or c is None else c, at[1] if s.keeps("number of the record") or alpha is None else alpha
        if part == "low":
            s.need(low_form=nm["form"] == 6)
            return e_low(g, a, c, nm["pk"], st["t"], 0) >> cut
        return e_resp(g, a, c, nm["bit"], st["D"]) >> cut

    def test_a(s, psi): return test_a(psi if s.keeps("a on integers") else psi % M)

    def whole(s, at, r, st, psi, Vh):
        _, b, c = tests(st["name"]["pk"], st["t"], r["w1"], r["c"], psi, Vh)
        s.shut(at, test_a=s.test_a(psi), test_b=b, test_c=c)

    def lock(s, at, r, st, psi, rq=None, dg=None):
        r["lock"] = True
        dg, rq = r["dg"] if s.keeps("dg of the record") or dg is None else dg, r["rq"] if s.keeps("rq of the record") or rq is None else rq
        return e_lock(st["g"], at[1], r["c"], st["name"]["bit"], st["D"], psi, dg, rq)

    @step("at", "psi", "ctV", "rq?", "dg?")
    def three(s, at, psi, ctV, rq=None, dg=None):
        r, st, nm, g = s.rec(at)
        s.need(form=nm["form"] != 6, lock_once=not r["lock"])
        s.shut(at, psi_range=psi.shape == (5, 256) and psi.min() >= 0 and psi.max() < M, V_digest=G64("dgV", label(*at), ctV) == r["dgV"])
        s.whole(at, r, st, psi, ctV ^ pad("V", label(*at), r["k"]))
        return s.lock(at, r, st, psi, rq, dg)

    @step("at", "psi")
    def three_low(s, at, psi):
        r, st, nm, g = s.rec(at)
        if not s.keeps("psi written once"):
            r["psi"] = psi
        s.need(form=nm["form"] == 6, lock_once=not r["lock"])
        s.shut(at, psi_range=psi.shape == (5, 256) and psi.min() >= 0 and psi.max() < M, test_a=lambda: s.test_a(psi))
        r["psi"] = psi
        return s.lock(at, r, st, psi)

    @step("at", "kap", "ctV", "psi?", "dgV?")
    def four(s, at, kap, ctV, psi=None, dgV=None):
        r, st, nm, g = s.rec(at)
        psi = held(r, "psi") if s.keeps("psi of the record") or psi is None else psi
        s.shut(at, key_digest=dgv_low(s.net, label(*at), kap, ctV) == (r["dgV"] if s.keeps("dgV of the record") or dgV is None else dgV))
        s.whole(at, r, st, psi, ctV ^ pad("V", label(*at), kap))
        return g("k2", at[1])

    def front(s, r, st, c, bit, cF):
        nm = st["name"]
        s.need(filter_form=nm["form"] == 7)
        c, bit = r["c"] if s.keeps("c in the filter") or c is None else c, nm["bit"] if s.keeps("bit of the name") or bit is None else bit
        return c, None if bit else public(nm["pk"], st["t"], st["D"], c) if s.keeps("own F") or cF is None else cF

    @step("at", "c?", "bit?", "cF?")
    def f1(s, at, c=None, bit=None, cF=None):
        r, st, nm, g = s.rec(at)
        c, cF = s.front(r, st, c, bit, cF)
        s.need(F1_once=r["F"] == 0)
        r["F"] = max(r["F"], 1)
        return e_f1(g, at[1], c, cF)

    @step("at", "v", "c?", "bit?", "cF?")
    def f2(s, at, v, c=None, bit=None, cF=None):
        r, st, nm, g = s.rec(at)
        c, cF = s.front(r, st, c, bit, cF)
        s.need(F1_first=r["F"] >= 1, F2_once=r["F"] < 2, slots=[j for j, _ in v] == list(range(nm["J"])), v_range=all(0 <= x < P for _, x in v))
        r["F"] = 2
        return e_f2(g, at[1], c, cF, v)

    def restart(s):
        s.recs = {} if s.keeps("records end") else s.recs if s.keeps("no older copy") else copy.deepcopy(s.kept)
        for st in s.sets.values():      # a value that does not last stayed in memory, and the file holds what was stored with the seed
            st["mark"] *= s.keeps("mark lasts")
            if not s.keeps("D lasts") and not st["name"]["bit"] and st["D"] is not None:
                st.update(D=NONE, ready=False)

    def damage(s, nid): s.sets[nid].update(D=None, ready=False)      # one field is lost

    def lose(s):
        """The store of names and marks is lost."""
        s.sets, s.recs = {}, {}
        if s.keeps("new link"):
            s.link = s.fresh(16)


def verifies(pk, sig, ctx, msg):
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg, ctx or None)
        return True
    except (InvalidSignature, ValueError):
        return False


class Key:
    """A key from outside, with Shamir points of degree T - 1 and a source that signs each record."""

    def __init__(k, net, T, N):
        rng, k.net, k.T, k.group = net.rng, net, T, tuple(range(1, N + 1))
        k.s1, k.s2, rho = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256)), rng.bytes(32)
        k.t = (Av(rho, k.s1) + k.s2) % Q
        k.pk, (k.sk, k.vk), co = pk_encode(rho, power2round(k.t)[0]), net.pair("sig"), [k.s1 % Q] + [rng.integers(0, Q, (5, 256)) for _ in range(T - 1)]
        number = {j: j if on(net, "numbers from 1") or j != T else 0 for j in k.group}
        k.point = {j: functools.reduce(lambda y, a: (y * number[j] + a) % Q, reversed(co)) for j in k.group}

    def record(k, j): return dict(pk=k.pk, T=k.T, group=k.group, point=k.point[j], sig=k.net.sign(k.sk, "key", k.pk, k.T, k.group, j, k.point[j]))


class World:
    """A key, its dealer and a group. The last parties of the list 1 to T are corrupt."""

    def __init__(w, net, T, N, bad, holds=False, J=8, parties=None, early=lambda w: 0):
        w.net, w.key, w.S = net, Key(net, T, N), tuple(range(1, T + 1))
        w.bad = set(w.S[T - bad:])
        w.p = parties or {j: Signer(net, j) for j in w.S if j not in w.bad}
        w.links = {j: w.p[j].link if j in w.p else b"link %d" % j for j in w.key.group}
        w.theirs = {w.links[j] for j in w.bad} | {b"theirs"}      # the links that the adversary holds
        w.dealer = Dealer(net, dict(pk=w.key.pk, t=w.key.t, T=T, links=w.links, J=J, key=(w.key.s1, w.key.s2) if holds else None))
        for j, p in w.p.items():
            p.expect(w.key.pk, w.key.vk, w.dealer.vk)
            early(w)
            p.key(box=net.seal(p.link, w.key.record(j)))

    def approve(w, msg, ctx=b""): return all([p.approve(pk=w.key.pk, ctx=ctx, msg=msg) for p in w.p.values()])


class Run:
    """One set, seen by the coordinator. It holds the seeds of the cheaters, reads the store and sends messages. A refusal gives None."""

    def __init__(r, w, form, S=None, t=None, kap=None, **order):
        r.w, r.net, r.S, r.pk, r.t = w, w.net, tuple(S or w.S), w.key.pk, w.key.t if t is None else t
        out = w.dealer.serve(S=r.S, form=form, **order)
        r.ok, r.D, r._corr = out is not None, None, None
        if r.ok:
            r.name, r.boxes = out["name"], out["boxes"]
            r.nid, r.bit, r.form, r.J = H("name", r.name), r.name["bit"], form, r.name["J"]
            r.good = [w.p[j] for j in r.S if j in w.p]
            r.seen = [(j, r.net.boxes[b][1]) for j, b in zip(r.S, r.boxes) if r.net.boxes[b][0] in w.theirs]
            r.bad = [Shares(r.net, x["seed"], r.nid, r.J) for _, x in r.seen]
            r.ok = r.deliver(**({} if kap is None else dict(dgS=H("dgS", r.nid, kap))))

    def deliver(r, **copy): return all([r.w.p[j].take(box=b, t=r.t, **copy) for j, b in zip(r.S, r.boxes) if j in r.w.p])

    @property
    def corr(r):
        r._corr = r._corr or Corrections(r.J, r.w.dealer.publish(set=r.nid))
        return r._corr

    def ask(r, name, **msg):
        out = [getattr(p, name)(**msg) for p in r.good]
        return None if any(x is None for x in out) else out

    def total(r, name, expr, mod, **msg):
        out = r.ask(name, **msg)
        return None if out is None else (sum(out) + sum(expr(g) for g in r.bad + [r.corr])) % mod

    def opened(r):
        out = r.ask("load1", set=r.nid)
        return None if out is None else (sum(out) + sum(e_load(g, weight(j, r.S), r.w.key.point[j]) for (j, _), g in zip(r.seen, r.bad)) + 4) % Q

    def check(r, D):
        r.D, pi = D, taylor(r.net, r.pk, r.t, D)
        return r.total("load2", lambda g: e_check(g, pi), Q, set=r.nid, D=D)

    def load(r, D=None):
        if r.bit:
            return r.ok
        D = r.opened() if D is None else D
        r.kap = None if D is None else r.check(D)
        return r.kap is not None and r.ask("load3", set=r.nid, kap=r.kap) is not None

    def write(r, **msg):
        e = r.w.dealer.write(set=r.nid, **msg)
        r.corr.att = dict(list(r.corr.att.items())[-3:])
        r.corr.att[e["alpha"] % TOP] = dict(e, **(dict(xi=pad("xi", label(r.nid, e["alpha"]), e["sigma"])) if r.form == 7 else {}))
        return e

    def view(r, e, msg, ctx=b"", alpha=None, Mp=None):
        Mp = Mp or form_m(ctx, msg)
        a = e["alpha"] if alpha is None else alpha
        mu = mu_of(r.net, r.pk, Mp)
        return dict(e=e, a=a, at=(r.nid, a), lab=label(r.nid, a), dg=e["dg"], mu=mu, rq=rq_of(r.net, label(r.nid, a), Mp, mu, e["dg"]), msg=msg, ctx=ctx)

    def shown(r, v, k, ctw, dgV):
        w1 = (ctw ^ pad("w", v["lab"], k)) & 15
        ct = challenge(v["mu"], w1)
        v.update(k=k, w1=w1, ct=ct, c=sample_in_ball(ct), ctV=v["e"]["ctV"])
        if r.form != 6:
            v["Vh"] = v["ctV"] ^ pad("V", v["lab"], k)
        return r.ask("fix", at=v["at"], k=k, ctw=ctw, dgV=dgV) and v

    def first(r, v):
        out = r.ask("one", at=v["at"])
        return out and functools.reduce(np.bitwise_xor, out + [g("kw", v["a"]) for g in r.bad]).astype(np.uint8).tobytes()

    def start(r, v):
        k = r.first(v)
        return k and r.shown(v, k, v["e"]["ctw"], v["e"]["dgV"])

    def open(r, msg, ctx=b"", e=None, alpha=None, **copies):
        v = r.view(e or r.write(), msg, ctx, alpha)
        return r.ask("request", set=r.nid, ctx=ctx, msg=msg, pairs=[(v["a"], v["dg"])], **copies) and r.start(v)

    def resp(r, v, **copies): return r.total("two", lambda g: e_resp(g, v["a"], v["c"], r.bit, r.D), M, at=v["at"], part="z", cut=0, **copies)
    def low(r, v): return r.total("two", lambda g: e_low(g, v["a"], v["c"], r.pk, r.t, r.D), Q, at=v["at"], part="low", cut=0)
    def tests(r, v, psi, Vh=None): return tests(r.pk, r.t, v["w1"], v["c"], psi, v["Vh"] if Vh is None else Vh)
    def fitted(r, v, psi): return 16 * (cm(v["c"], r.t) - Av(r.pk, psi - Y0)) % Q >> 4      # a stored value that passes beside this response

    def lock(r, v, psi, low=None, **msg):
        name, msg = ("three_low", {}) if (r.form == 6 if low is None else low) else ("three", dict(dict(ctV=v["ctV"]), **msg))
        return r.total(name, lambda g: e_lock(g, v["a"], v["c"], r.bit, r.D, psi, v["dg"], v["rq"]), M, at=v["at"], psi=psi, **msg)

    def last(r, v, kap, ctV, **copies): return r.total("four", lambda g: g("k2", v["a"]), M, at=v["at"], kap=kap, ctV=ctV, **copies)
    def mask(r, v, kap, k2=None): return None if kap is None else pad("m", v["lab"], kap if k2 is None else np.append(kap * on(r.net, "both keys"), k2)) - 288
    def cF(r, c): return None if r.bit else public(r.pk, r.t, r.D, c)
    def slots(r, v, x, xF, **copies): return r.total("f1", lambda g: e_f1(g, v["a"], x, xF), P, at=v["at"], **copies)
    def verdict(r, v, x, xF, pairs, **copies): return r.total("f2", lambda g: e_f2(g, v["a"], x, xF, pairs), P, at=v["at"], v=pairs, **copies)

    def release(r, v, psi):
        """The steps after the response, on true values. Gives the mask."""
        kap = r.lock(v, psi)
        if r.form != 6 or kap is None:
            return r.mask(v, kap)
        v["Vh"] = v["ctV"] ^ pad("V", v["lab"], kap)
        k2 = r.last(v, kap, v["ctV"]) if all(r.tests(v, psi)) else None
        return None if k2 is None else r.mask(v, kap, k2)

    def attempt(r, v):
        """What an honest coordinator asks after step 1. Gives a signature, not yet verified, or None. A list of more than OMEGA hints is cut."""
        if r.form == 7:
            cF = r.cF(v["c"])
            x = r.slots(v, v["c"], cF)
            v["zero"] = r.verdict(v, v["c"], cF, list(enumerate(x.tolist()))) == 0
            if not v["zero"]:
                return None
        r.ask("two", at=v["at"], part="low" if r.form == 6 else "z", cut=15)      # top bits first
        if r.form == 6:
            x = ((r.low(v) + v["w1"]) >> 4) - V0
            if x.min() < -261683 or x.max() > 261682:
                return None
        psi = r.resp(v)
        t = r.tests(v, psi, 0 if r.form == 6 else None)
        m = r.release(v, psi) if t[0] and (r.form == 6 or all(t)) else None
        if m is not None:
            v["z"] = z = psi - Y0 - m
            h = high_bits((Av(r.pk, z) - cm(v["c"], power2round(r.t)[0] << 13)) % Q) != v["w1"]
            v["hints"] = int(h.sum())
            return sig_encode(v["ct"], z, h & (np.cumsum(h).reshape(h.shape) <= OMEGA))

    def truth(r, v): return r.w.dealer.truth[v["lab"]]

    def passes(r, v, upto=3):
        """The judge: the attempt is the dealer's, and its true values pass."""
        x, k = r.truth(v), r.w.key
        return v["dg"] == x["dg"] and (v["w1"] == x["w1"]).all() and all(tests(k.pk, k.t, x["w1"], v["c"], (x["xi"] + cm(v["c"], k.s1)) % M, x["Vh"])[:upto])

    def broke(r, v, m): return m is not None and bool((m == r.truth(v)["m"]).all()) and not r.passes(v)


class Coordinator(Party):
    """An honest coordinator. It gives out a signature only if the encoding holds all its hints and the stock verifier accepts it, and counts those that it holds back."""
    back = 0

    def sign(s, r, msg, ctx=b"", tries=80, batch=1):
        for _ in range(tries):
            vs = [r.view(r.write(), msg, ctx) for _ in range(batch)]
            if not r.ask("request", set=r.nid, ctx=ctx, msg=msg, pairs=[(v["a"], v["dg"]) for v in vs]):
                return None
            for v in vs:
                sig = r.start(v) and r.attempt(v)
                r.ask("close", at=v["at"])
                if sig and (not s.keeps("hint bound") or v["hints"] <= OMEGA) and (not s.keeps("verify") or verifies(r.pk, sig, ctx, msg)):
                    s.last = v
                    return sig
                s.back += bool(sig)
