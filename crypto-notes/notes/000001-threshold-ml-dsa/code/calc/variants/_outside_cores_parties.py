"""Parties for outside_cores_inputs.py: helpers, holders, a dealer of pair keys and a publisher that take messages and make the tests of
Tables A to D in proofs/stored-value-cores.md and Tables E and F in proofs/outside-joined.md.

All values have full size. The engine, with its set-up, key generation and batches, is one ideal part, which draws from the set-up and the name.
A field that ends in ? is a copy that a party drops while it keeps the rule which forms the value. A corrupt party runs the same code with no test, and plays read its state.
"""
from functools import lru_cache
from itertools import combinations

from cryptography.exceptions import InvalidSignature
from stored_value_cores_toy import *
from _inputs_kit import H, Net, Party, Refused, controls, step

FIT = dict(form="cores", extra=1, panel=1, margin=BETA, W=144, I=2, W2=18, n2=24, cut=None, most=4)
MOD = dict(q=Q, k=32, b=256, n=2)      # residues, coordinates in GF(32), bytes, bits
raw = lambda kind, shape, *lab: stream(*lab).integers(0, MOD.get(kind, kind), shape)
plus = lambda kind, xs: xor(list(xs)) if kind in ("k", "b", "n") else sum(xs) % MOD.get(kind, kind)
less = lambda kind, x, y: x ^ y if kind in ("k", "b", "n") else (x - y) % MOD.get(kind, kind)
times = lambda kind, l, x: MUL[x, l] if kind == "k" else l * x % Q
same = lambda a, b: np.shape(a) == np.shape(b) and bool(np.all(np.asarray(a) == np.asarray(b)))
mac = lambda key, *x: np.frombuffer(H(key, *x), np.uint8).astype(np.int64)
none = np.zeros(32, np.int64)
matrix = lru_cache(maxsize=None)(expand_a)
times_A = lambda rho, v: intt(mat(matrix(rho), ntt(v % Q)))
tr_of = lambda rho, t: hashlib.shake_256(pk_encode(rho, power2round(t)[0])).digest(64)
mu_of = lambda rho, t, m: hashlib.shake_256(tr_of(rho, t) + m).digest(64)
formatted = lambda ctx, msg: bytes([0, len(ctx) % 256]) + ctx + msg
cell = lambda Dv: (32 * Dv * 2 ** B2 + Q) // (2 * Q)      # J
@lru_cache(maxsize=None)
def weights(kind, S, at=0):
    if kind == "k": return tuple(lag_2(list(dict.fromkeys(S)))[list(dict.fromkeys(S)).index(x)] for x in S)
    return tuple(int(np.prod([(at - y) * pow(x - y, -1, Q) % Q for y in set(S) if y != x], dtype=object)) % Q for x in S)
def on(net, rule): net.met.add(rule); return rule not in net.drop      # a rule on labels or programs, which all parties read alike
def held(d, k):
    if k not in d: raise Refused("not held")
    return d[k]


class Prof:
    """A profile with both lists, and what follows from it. Helpers and holders are numbered from 1."""
    def __init__(p, **d):
        p.__dict__.update(FIT | d); p.hash, p.lists = H("profile", FIT | d), H("lists", p.helpers, p.holders)
        p.M, p.N, n = len(p.helpers), len(p.holders), p.h + 1; p.A, p.J, p.n = tuple(range(1, p.M + 1)), tuple(range(1, p.N + 1)), n
        p.cut = p.cut or tuple(tuple(range(6 // p.nb * b, 6 // p.nb * (b + 1))) for b in range(p.nb))
        p.kp, p.kp2, p.R1, p.R2 = n * 2 ** (23 - BY) - Q // 2 ** BY, n * 2 ** (23 - BW) - Q // 2 ** BW, n * (p.W - 1) + p.W * (p.I - 1), n * (p.W2 - 1)
        p.C0, p.C2, p.ring = (8 * p.R1 + 7 * n - p.kp + n) // 16, (16 * p.R2 + 15 * n - p.kp2 + n) // 32, 1 << (8 * p.W - 1).bit_length()
        p.all = {("a", a): k for a, k in zip(p.A, p.helpers)} | {("j", j): k for j, k in zip(p.J, p.holders)}
    def arc(p, n, at): return tuple(sorted({1 + (at + i) % p.M for i in range(n)}))
    def makers(p, name): return p.arc(p.h + p.extra, H(name)[0])
    def pan(p, rid): return p.arc(2 * p.h + p.panel, H(rid)[1])
    def trials(p): first = p.J[:p.T - 1]; return [(*first, x) for x in p.J[p.T - 1:]] + [(*first[:-1], x, y) for x, y in combinations(p.J[p.T - 1:], 2) if p.T > 1]
    def window(p, w1, J, Dv, m=None):
        m = p.margin if m is None else m; rest = 16 * Dv - J * Q / 2 ** B2
        return (np.maximum(p.kp2 + rest + 16 * m, 16 * (m - G2 + p.R2 - p.C2) + 15 * p.n + 8 * G - w1), np.minimum(Q - p.n + rest - 16 * m, 16 * (G2 - m - p.C2) + 8 * G - w1))
    def test(p, t, w1, c, J, Dv, ps, pl, m=None):
        """(T1) with (T2), (T3) and (T4)."""
        m = p.margin if m is None else m; rest, v = 16 * Dv - J * Q / 2 ** B2, pl + w1 - 8 * G; hi, lo, e = v // 16 + p.C2, -((15 * p.n - v) // 16) - (p.R2 - p.C2), centre(mul(c, power2round(t)[1] % Q)); bz = G1 - m - 1
        return (bool(((pl >= p.kp2 + rest + 16 * m) & (pl < Q - p.n + rest - 16 * m) & (hi < G2 - m) & (lo > m - G2)).all()), bool(((hi + e > G2) | (lo + e <= -G2)).sum() <= OMEGA),
                bool(((ps >= max(p.kp + 8 * m, 8 * (G + p.R1 - p.C0 - bz) + 7 * p.n)) & (ps < min(Q - p.n - 8 * m, 8 * (G - p.C0 + bz) - 6))).all()))


FIELDS = {"kid", "setup", "S", "salts", "plan", "old"}      # old gives R, the digest of g and the wire for each carried item
def program(s, p, req, rid):
    """New items, and attempts with nonce, blocks and roles, read from the request and the profile."""
    if not FIELDS <= req.keys() <= FIELDS | {"index", "alpha", "R", "Pi"} or any(len(x) != 1 + p.nb for x in req["plan"]) or len(req["salts"]) != p.M + len(req["S"]): raise Refused("fields")
    plan = req["plan"]; old = [n for x in plan for n in x if n]
    if set(old) != req["old"].keys(): raise Refused("fields")
    s.need(largest_batch=len(plan) <= p.most)
    def own(f, rule):      # the request has no such field
        s.need(**{rule.replace(" ", "_"): f not in req}); return f in req
    idx = iter(req["index"] if own("index", "form item indices") else range(1, 99)); al = req["alpha"] if own("alpha", "form attempt indices") else range(1, 99)
    atts, new, told = [], [], own("R", "form R")
    for a, x in zip(al, plan):
        names = [n or (rid, next(idx)) for n in x]; new += [(m, at) for at, (n, m) in enumerate(zip(x, names)) if not n]
        R = tuple(req["R"]) if told else p.makers(names[0]) if on(s.net, "rule on the request") else p.arc(p.n, s.turn)
        atts.append(dict(name=(rid, a), items=names, old=[bool(n) for n in x], R=None if x[0] else R))
    names = [n for A in atts for n in A["items"]]; s.need(item_once=len(set(names)) == len(names))      # new or carried
    s.turn += 1      # read only where the rule reads a count of the party
    return new, old, atts, tuple(req["Pi"]) if own("Pi", "form panel") else p.pan(rid)
def key_label(net, rid, vec, owner, how): return ("keygen", rid if on(net, "key rid") else 0, vec if on(net, "key vector") else 0, owner if on(net, "key owner") else 0, how if on(net, "point or pad") else 0)
def label(net, name, vec, owner=None):
    index = name[1] if on(net, "label item" if vec == "xi" else "label attempt") else 0
    return ("hand", name[0] if on(net, "label rid") else 0, index, vec if on(net, "label vector") else 0, owner if on(net, "label owner") else 0)
def oracle(net, kind, shape, use, al, a, *x): return raw(kind, shape, "G", use, al[0], al[1] if on(net, "label attempt") else 0, a, *x)
def cover(net, n, d, j, g, g2):
    g, g2 = g * on(net, "first lock"), g2 * on(net, "second lock")
    return raw("b", (n, 32), "G", "cover", d, j, g, g2) if on(net, "slices") else np.tile(raw("b", 32, "G", "cover", d, j, g, g2), (n, 1))
def lock_seeds(net, own, d3):
    """g and g' of step 4."""
    return [raw(kind, n, "F", own, "g", d3 if on(net, "fresh g") else 0, kind if on(net, "g apart") else 0) for kind, n in (("q", 11), ("k", 52))]
def entry(al, Dv): return H("pub", al, Dv)
def verdict(net, key, rid, pub, a, j): return mac(key, "verdict", rid, pub if on(net, "mac pub") else 0, a, j)
def keymac(net, key, rid, kid0, rho, t, a, i): return mac(key, "key", rid, kid0, (rho, t) if on(net, "mac values") else 0, a, i)
def trial(net, kid, S): return H("trial", kid, S if on(net, "trial names its set") else 0)
def verifies(rho, t, sig, msg, ctx=b""):
    try: MLDSA65PublicKey.from_public_bytes(pk_encode(rho, power2round(t)[0])).verify(sig, msg, ctx or None); return True
    except InvalidSignature: return False
def outside(net, rid, kid0): return H("outside", rid, kid0) if on(net, "outside name") else kid0


class Engine:
    """Ideal set-ups, key generations and batches. A run goes on when all helpers have joined one name. Its values are a function of set-up, name and carried wires."""
    def __init__(e, net): e.net, e.setups, e.keys, e.items, e.runs = net, {}, {}, {}, {}
    def setup(e, p, run, dealt=False, f=None, read=False):
        """read says that the adversary dealt the pair keys of the run, from which seeds come."""
        name = H("setup", p.lists, run, e.net.rng.bytes(32)); f = p.h if f is None else f
        e.setups[name] = dict(run=run, origin="dealt" if dealt else "joint", known=dealt or read or f < p.h, secret=e.net.rng.bytes(32), M=p.M, f=f); return name
    def share(e, g, p, kind, v):
        co, out = [g.integers(0, MOD[kind], v.shape) for _ in range(p.h)], {}
        for a in p.A:
            y = np.zeros_like(v)
            for c in co: y = plus(kind, [times(kind, a, y), c])
            out[a] = plus(kind, [v, times(kind, a, y)])
        return out
    def join(e, a, name, su, **job):
        r = e.runs.setdefault(name, dict(su=su, who={}, out=None))
        if a in r["who"]: r.update(who={}, out=None)      # the same name again
        r["who"][a] = job
    def end(e, a, name):
        """The verdict and the values of helper a, which it gets once."""
        r = held(e.runs, name)
        if r["out"] is None: raise Refused("no end")
        return r["ok"], held(r["out"], a) and r["out"].pop(a)
    def run(e, name, spoil=False):
        """The adversary lets the run end, or spoils it. It gets the public values, and all values after a spoil or on a set-up that it knows."""
        r = e.runs.get(name)
        if not r or len(r["who"]) < e.setups[r["su"]]["M"]: return None
        su, job = e.setups[r["su"]], r["who"][max(r["who"])]; g, p = stream(su["secret"], name), job["p"]; out = {a: {} for a in r["who"]}
        pub, val = (e.key if "key" in job else e.batch)(g, p, name, r, job, out)
        r.update(out=out, ok=not spoil, val=val); return pub | ({"all": val} if su["known"] or spoil else {})
    def key(e, g, p, name, r, job, out):
        k = Key(g); K, K2 = {i: g.integers(0, Q, (256, 11)) for i in p.J}, {i: g.integers(0, 32, (p.n2, 52)) for i in p.J}
        pt = {("s1", 0): e.share(g, p, "q", k.s1 % Q)} | {("sig", i): e.share(g, p, "q", slotwise(K[i], packed(8 * k.s1, 16 * k.mul(k.s1)))) for i in p.J}
        pt |= {("K", i): e.share(g, p, "q", K[i]) for i in p.J} | {("K2", i): e.share(g, p, "k", K2[i]) for i in p.J}
        for a in out: out[a] = dict(kid0=H("keyname", name), rho=k.rho, t=k.t, pts={x: v[a] for x, v in pt.items()})
        k.K, k.K2 = K, K2; return dict(kid0=H("keyname", name), rho=k.rho, t=k.t), k
    def batch(e, g, p, name, r, job, out):
        pub, val, rho = dict(g={}, D=[]), {}, job["rho"]
        for a in out: out[a].update(items={}, atts=[])
        for A in job["atts"]:
            R, its = A["R"], []
            for at, (n, old) in enumerate(zip(A["items"], A["old"])):
                if not old:
                    k, b = (16, BW) if at else (8, BY); xi = g.integers(0, Q, (p.n, len(p.cut[at - 1]) if at else 5, 256))
                    it = dict(xi=xi.sum(0) % Q, I=((((-xi) % k) << b) + (np.minimum(xi + xi // 1023, (1 << 23) - 1) >> (23 - b))).sum(0)); it["pt"] = e.share(g, p, "q", it["xi"])
                    if not at: it["u"] = {a: g.integers(0, 8, (5, 256)) for a in R}; it["g"] = pub["g"][n] = ((it["I"] >> BY) + sum(it["u"].values())) % 8
                    e.items[n] = it
                    for a in out: out[a]["items"][n] = dict(pt=it["pt"][a]) | ({} if at else dict(g=it["g"], u=it["u"].get(a)))
                its.append(e.items[job["wires"].get(n, n)]); val[n] = its[-1]
            y_, xi2, I2 = its[0], np.zeros((6, 256), np.int64), np.zeros((6, 256), np.int64)
            for rows, it in zip(p.cut, its[1:]): xi2[list(rows)], I2[list(rows)] = it["xi"], it["I"]
            w1_ = p.W // (p.W & -p.W); m = {a: r["who"][a]["v"][A["name"]] % w1_ + w1_ * g.integers(0, p.W // w1_, (5, 256)) for a in R}
            m2, u2, m0 = g.integers(0, p.W2, (len(R), 6, 256)).sum(0), g.integers(0, 16, (len(R), 6, 256)).sum(0), g.integers(0, p.I, (5, 256))
            U = sum(y_["u"].get(a, 0) for a in R); y = ((y_["xi"] + y_["g"] - U) * inv(8) - G - sum(m.values()) - p.W * m0 + p.C0) % Q
            Dv = (times_A(rho, y) + m2 - p.C2 + G2 - (xi2 - u2) * inv(16)) % Q; J = cell(Dv); w1 = ((((I2 >> (BW - B2)) + J) >> B2) + u2) % 16
            Wp, m0p = e.share(g, p, "k", to_bits((w1 - (J >> B2)) % 16)), e.share(g, p, "q", np.append(m0.ravel(), [0] * 18).reshape(59, 22) @ 2 ** np.arange(22))
            pub["D"].append(Dv); val[A["name"], "att"] = e.items[A["name"], "att"] = dict(y=y, w1=w1, x=(xi2 + 16 * Dv) % Q, xi=y_["xi"], m=m, D=Dv)
            for a in out: out[a]["atts"].append(dict(D=Dv, W=Wp[a], m0=m0p[a], m=m.get(a)))
        return pub, val


def fit(s, p):
    s.need(distinct_keys=len({k[0] for k in p.all.values()}) == p.M + p.N, distinct_links=len({k[1] for k in p.all.values()}) == p.M + p.N, fit_form=p.form == "cores", fit_h=1 <= p.h < p.M / 2, fit_T=1 <= p.T <= p.N,
           fit_R=len(p.makers(0)) == p.h + 1, fit_panel=len(p.pan(0)) == 2 * p.h + 1, fit_blocks=sorted(sum(p.cut, ())) == list(range(6)), fit_cover=p.n2 == 24, fit_widths=p.W * p.I % 9 == 0 == p.W2 % 9, fit_margin=p.margin == BETA)


class Node(Party):
    """Lists, profiles and pair keys. Words of the caller are plain methods, and steps take messages."""
    def __init__(s, net, name, corrupt=False, keys=None):
        super().__init__(net, name, corrupt); (s.dk, s.ek), (s.sk, s.vk) = keys or (net.pair("kem"), net.pair("sig"))
        s.key, s.profs, s.runs, s.keys, s.admitted, s.turn = (s.ek, s.vk), {}, {}, {}, set(), 0; s.restart()
    def take_list(s, p, me):
        try: fit(s, p); s.need(own_KEM_key=p.all[me][0] == s.ek, own_link=p.all[me][1] == s.vk)
        except Refused as e: return s.net.refused.append((s.name, "take list", e.args[0]))
        s.profs[p.hash] = (p, me)
    def admit(s, name, p): s.admitted.add((name, p.hash))
    def admits(s, name, p):
        """The caller has admitted this run or set-up for the profile p."""
        return (name, p.hash) in s.admitted or not s.keeps("admission names the profile") and any(x == name for x, _ in s.admitted)
    @step("prof", "offer?")
    def run_salt(s, prof, offer=None):
        if offer and not s.keeps("set profile"): s.take_list(s.net.profs[prof], offer)
        s.open_run = dict(p=held(s.profs, prof), salt=s.fresh()); return s.open_run["salt"]
    @step("salts", "keys?")
    def run_name(s, salts, keys=None):
        r = held(vars(s), "open_run") or held({}, 0); p, me = r["p"]; s.need(run_salt=salts.get(me) == r.pop("salt", 0))
        peers = keys if keys and not s.keeps("peer keys") else p.all
        r["name"] = H("run", p.lists, salts); r["out"] = {v: s.net.encaps(k[0], s.fresh()) for v, k in peers.items() if v != me}
        return {v: x[0] for v, x in r["out"].items()}
    @step("cts")
    def run_keys(s, cts):
        r = s.open_run or held({}, 0); me = r["p"][1]
        r["keys"] = {v: H("pair", r["name"], sorted((me, v)), *[x for _, x in sorted([(me, ss), (v, s.net.decaps(s.dk, held(cts, v)))])]) for v, (_, ss) in r.pop("out").items()}
        return {v: mac(k, "echo", r["name"], me, v) for v, k in r["keys"].items()}
    @step("macs")
    def run_store(s, macs):
        r, s.open_run = s.open_run or held({}, 0), None; p, me = r["p"]
        s.need(echo=lambda: all(same(held(macs, v), mac(k, "echo", r["name"], v, me)) for v, k in r["keys"].items()))
        s.runs[r["name"]] = dict(lists=p.lists, keys=r["keys"], me=me, origin="joint"); return r["name"]
    @step("link", "salt", "prof", "keys", "name?")
    def take_pairs(s, link, salt, prof, keys, name=None):
        """link is the authentic key of the dealer at the other end of the private link, which no sender can choose."""
        p, me = held(s.profs, prof); name = name if name and not s.keeps("form dealt name") else H("dealt run", link, salt, p.lists)
        s.need(stored_run=name not in s.runs); s.runs[name] = dict(lists=p.lists, keys=keys, me=me, origin=link); return name
    def layer(s, r, v, run=None):
        x = held(s.runs, run or r["run"]); return H("layer", b"" if v == x["me"] else held(x["keys"], v), r["kid"] if on(s.net, "layer kid") else 0, run or r["run"], sorted((x["me"], v)))
    def key_name(s, req):
        """Step 1 of key generation, at both roles."""
        if req.keys() != {"prof", "lists", "setup", "run", "salts"}: raise Refused("fields")
        prof, salt = (*(s.salt_ or ()), None, None)[:2]; s.need(key_profile=req["prof"] == prof); p, me = held(s.profs, req["prof"]); s.need(key_lists=req["lists"] == p.lists)
        if len(req["salts"]) != p.M + p.N: raise Refused("fields")
        s.need(**{"helper_key_salt" if me[0] == "a" else "holder_key_salt": req["salts"][me[1] - 1 + p.M * (me[0] == "j")] == salt})
        rid = H("name", req); s.need(key_request_once=rid not in s.named); return p, me, rid
    @step("prof")
    def key_salt(s, prof): held(s.profs, prof); s.salt_ = (prof, s.fresh(64)); return s.salt_[1]
    @step("kid")
    def report(s, kid):
        r = held(s.keys, kid); p, me = s.profs[r["prof"]]
        x = (kid, tr_of(r["rho"], r["t"]), p.hash, p.lists, s.runs[r["run"]]["origin"], r.get("origin"), H(r["t"])); return x, s.net.sign(s.sk, "report", *x)
    def signers(s, p, S, at): s.need(**{at + "_size": len(S) == p.T, at + "_distinct": len(set(S)) == len(S), at + "_holders": all(j in p.J for j in S), "order_of_S": list(S) == sorted(S, key=lambda j: j if isinstance(j, int) else 99)})


class Dealer(Party):
    """It takes the profile and the links from its caller, deals pair keys and keeps nothing."""
    def __init__(s, net, p, corrupt=False): super().__init__(net, "dealer", corrupt); s.p, (s.sk, s.vk) = p, net.pair("sig")
    @step("more?")
    def deal(s, more=None):
        fit(s, s.p); salt, who = s.fresh(64), sorted(s.p.all); s.corrupt and s.net.liars.add(s.vk); k = {(u, v): s.fresh() for u in who for v in who if u < v}; s.kept = k if s.corrupt or not s.keeps("dealer erases") else {}
        out = {u: dict(link=s.vk, salt=salt, prof=s.p.hash, keys={v: k[min(u, v), max(u, v)] for v in who if v != u}) for u in who}
        return out | ({"stranger": out[more]} if more and not s.keeps("dealer links") else {})


class Publisher(Party):
    """It takes the profile with both lists and the origin from its caller."""
    def __init__(s, net, p, origin=("joint", "joint")): super().__init__(net, "publisher"); s.p, s.origin = p, origin
    @step("kid", "rho", "t", "reports", "prof?")
    def publish(s, kid, rho, t, reports, prof=None):
        p = s.net.profs[prof] if prof and not s.keeps("report lists") else s.p
        good = {v: y for v, (y, sig) in reports.items() if v in p.all and s.net.valid(p.all[v][1], sig, "report", *y)}
        fit(s, p); s.need(all_holders=all(("j", j) in good for j in p.J), all_helpers=all(("a", a) in good for a in p.A),
               report_kid=all(y[0] == kid for y in good.values()), report_tr=all(y[1] == tr_of(rho, t) for y in good.values()), report_t=all(y[6] == H(t) for y in good.values()), report_profile=all(tuple(y[2:4]) == (p.hash, p.lists) for y in good.values()),
               origin_of_the_run=all(y[4] == s.origin[0] for y in good.values()), origin_of_the_setup=all(y[5] == s.origin[1] for v, y in good.items() if v[0] == "a"))
        s.told = (kid, rho, t); return True
    @step("sigs")
    def trials(s, sigs): kid, rho, t = held(vars(s), "told"); s.need(trials=lambda: all(verifies(rho, t, held(sigs, S), trial(s.net, kid, S)) for S in s.p.trials())); return True


class Rows(dict):
    """Rows by name. A second row under one name is sent too."""
    def __setitem__(d, k, v): super().__setitem__(("again", *k) if k in d else k, v)


class Helper(Node):
    def restart(s): s.salt_, s.named, s.pending, s.passes, s.mem, s.open_run = None, set(), {}, {}, {}, None      # the store keeps profiles, runs, set-ups and keys
    def enter(s, a, rid, setup, **job): s.passes.pop(rid, None); s.net.eng.join(a, rid, setup, **job); return rid
    def ended(s, a, rid, rule):
        """The memory of a pass: what the engine gave at its end. The step that reads it erases it."""
        if rid not in s.passes: s.passes[rid] = s.net.eng.end(a, rid)
        return s.passes.pop(rid) if s.keeps(rule) else s.passes[rid]
    def __init__(s, *a, **k): super().__init__(*a, **k); s.setups, s.kept = {}, {}
    @step("setup", "prof")
    def take_setup(s, setup, prof):
        p, me = held(s.profs, prof); su = held(s.net.eng.setups, setup); s.need(lists_at_the_setup=lambda: held(s.runs, su["run"])["lists"] == p.lists, run_admitted_at_the_setup=s.admits(su["run"], p), terms_at_the_setup=(su["M"], su["f"]) == (p.M, p.h))
        s.setups[setup] = {x: su[x] for x in ("run", "origin", "M", "f")}; return True
    def admit(s, name, p):
        """By (S1) a helper that stores a key refuses a run or set-up of a later dealer. The profile stands for the kid."""
        su, kept = s.setups.get(name), {x for k in s.keys.values() if k["prof"] == p.hash for x in (k["origin"], s.runs[k["run"]]["origin"])}
        word = {su["origin"], s.runs[su["run"]]["origin"]} if su else {held(s.runs, name)["origin"]}
        if kept and s.keeps("later dealer") and not word <= kept | {"joint"}: return s.net.refused.append((s.name, "admit", "later dealer"))
        super().admit(name, p)
    def usable(s, p, setup):      # at both salts
        su = held(s.setups, setup); s.need(admitted_setup=s.admits(setup, p), helper_admits_the_run=s.admits(su["run"], p), setup_terms=(su["M"], su["f"]) == (p.M, p.h), setup_run=s.runs[su["run"]]["lists"] == p.lists); return su
    @step("prof", "setup")
    def key_salt(s, prof, setup): s.usable(held(s.profs, prof)[0], setup); s.salt_ = (prof, s.fresh(64), setup); return s.salt_[1]
    @step("req")
    def key_join(s, req):
        p, me, rid = s.key_name(req); s.need(setup_of_the_key_salt=req["setup"] == (s.salt_ or (None,))[-1]); su = held(s.setups, req["setup"]); s.need(run_of_the_setup=req["run"] == su["run"]); held(s.runs, req["run"])
        s.salt_, s.pending[rid] = None if s.keeps("forget key salt") else s.salt_, (p, req["setup"], req["run"]); s.named.add(rid); return s.enter(me[1], rid, req["setup"], p=p, key=True)
    @step("rid", "T?")
    def key_hand(s, rid, T=None):
        p, setup, run = held(s.pending, rid); a = s.profs[p.hash][1][1]; ok, out = s.ended(a, rid, "erase in step 3")
        if s.keeps("key hand once"): del s.pending[rid]
        s.need(key_pass=ok); T = T if T and not s.keeps("form degree") else p.T; R, k, rows = p.makers(rid), s.runs[run]["keys"], {i: {} for i in p.J}
        st = lambda i, kind, shape, *lab: raw(kind, shape, "F", k["j", i], *key_label(s.net, rid, *lab), kind, a, i)
        for (vec, l), x in out["pts"].items() if a in R else ():
            kind = "k" if vec == "K2" else "q"; v = times(kind, weights(kind, R)[R.index(a)], x)
            if vec[0] == "K": rows[l][vec, l] = plus(kind, [v, st(l, kind, x.shape, vec, l, "pad")]); continue
            nodes = [v] + [st(i, "q", x.shape, vec, l, "point") for i in range(1, T)]
            for i in range(T, p.N + 1): rows[i][vec, l] = (sum(w * y % Q for w, y in zip(weights("q", tuple(range(T)), i), nodes)) + st(i, "q", x.shape, vec, l, "pad")) % Q
        kid = outside(s.net, rid, out["kid0"]); s.need(helper_stored_key=kid not in s.keys); keep = {x: v for x, v in out["pts"].items() if x[0][0] == "K" or not s.keeps("store lock keys only")}
        s.keys[kid] = dict(kid=kid, prof=p.hash, run=run, rho=out["rho"], t=out["t"], pts=keep, own=s.fresh(), origin=s.setups[setup]["origin"])
        return dict(kid=kid, rows=rows, macs={i: keymac(s.net, k["j", i], rid, out["kid0"], out["rho"], out["t"], a, i) for i in p.J})
    def end(s, j): return j if isinstance(j, tuple) else ("j", j)
    def rs(s, r, j, kind, shape, lab): return raw(kind, shape, "F", s.layer(r, s.end(j)), *lab, kind, s.runs[r["run"]]["me"][1], j)
    @step("kid", "setup")
    def salt(s, kid, setup): r = held(s.keys, kid); s.usable(s.profs[r["prof"]][0], setup); s.salt_ = (kid, setup, s.fresh(64)); return s.salt_[2]
    @step("req", "tag", "by?")
    def join(s, req, tag, by=None):
        kid, setup, salt = (*(s.salt_ or ()), None, None, None)[:3]; r = held(s.keys, req.get("kid")); p, (_, a) = s.profs[r["prof"]]; rid = H("name", req); new, old, atts, Pi = program(s, p, req, rid); S = req["S"]
        s.need(request_kid=req["kid"] == kid, request_setup=req["setup"] == setup, helper_salt=req["salts"][a - 1] == salt); held(s.setups, req["setup"]); s.signers(p, S, "batch"); s.need(join_once=rid not in s.named)
        by = by if by is not None and not s.keeps("vouches of all") else S
        if not s.corrupt and not same(tag, plus("b", [none] + [mac(s.layer(r, s.end(j)), "vouch", rid, j, a) for j in by])): raise Refused("vouches of all")
        wires = {}
        for A in atts:
            for at, (n, o) in enumerate(zip(A["items"], A["old"])):
                if not o: continue
                told = req["old"][n]; s.need(address=told["wire"] == n); x = held(s.mem, told["wire"]); wires[n] = told["wire"]
                s.need(helper_kid=x["kid"] == r["kid"], item_setup=x["setup"] == req["setup"], helper_S=x["S"] == S, helper_places=x["at"] == at)
                if not at: s.need(helper_R=tuple(told["R"]) == x["R"], helper_g=told["g"] == H(x["g"])); A["R"] = tuple(told["R"])
        v = {A["name"]: raw(9, (5, 256), "F", r["own"], "v", rid if on(s.net, "private value") else 0, A["name"][1]) for A in atts}
        s.salt_, s.pending[rid] = None if s.keeps("forget salt") else s.salt_, dict(r=r, S=S, setup=req["setup"], old=list(wires.values()), atts=atts, Pi=Pi, wires=wires); s.named.add(rid)
        return s.enter(a, rid, req["setup"], p=p, rho=r["rho"], atts=atts, wires=wires, v=v)
    @step("rid", "D?")
    def hand(s, rid, D=None):
        b = held(s.pending, rid); r, S, n = b["r"], b["S"], s.net; p, (_, a) = s.profs[r["prof"]]; ok, out = s.ended(a, rid, "erase at the hand-off")
        if s.keeps("hand once"): del s.pending[rid]
        before = dict(s.mem)
        if not ok and s.keeps("stop drops"): [s.mem.pop(x, None) for x in b["old"]]
        s.need(own_pass=ok); rows, pub = Rows(), []
        st = lambda kind, shape, lab: plus(kind, [np.zeros(shape, np.int64)] + [s.rs(r, j, kind, shape, lab) for j in S])
        for t, (A, o) in enumerate(zip(b["atts"], out["atts"])):
            al, R, Dv = A["name"], A["R"], D[t] if D and not s.keeps("D from the pass") else o["D"]; pub.append(entry(al, Dv))
            for at, m in enumerate(A["items"]):
                if A["old"][at]: continue
                s.mem[m] = out["items"][m] | dict(kid=r["kid"], S=S, at=at, R=R, setup=b["setup"])
                if not at and a in R: rows[m, "xi"] = (weights("q", R)[R.index(a)] * s.mem[m]["pt"] - st("q", (5, 256), label(n, m, "xi"))) % Q
            y_, *bl = [held(before | s.mem, b["wires"].get(m, m)) for m in A["items"]]; x = np.zeros((6, 256), np.int64)
            for cut, it in zip(p.cut, bl): x[list(cut)] = it["pt"]
            x = (x + 16 * Dv) % Q
            if a in R:
                Lq, L2 = weights("q", R)[R.index(a)], weights("k", R)[R.index(a)]; e, o_ = st("b", 32, label(n, al, "top")), st("b", 32, label(n, al, "release"))
                V = x - 2 * times_A(r["rho"], y_["pt"]) - times_A(r["rho"], 2 * y_["g"] + 1) - 8 * G
                rows[al, "V"] = (Lq * (V % Q) - sum(oracle(n, "q", (6, 256), "V", al, a, j, s.rs(r, j, "b", 32, label(n, al, "subkey"))) for j in S)) % Q
                rows[al, "top"] = (MUL[o["W"], L2] & 1) ^ oracle(n, "n", 6240, "top", al, a, e)
                rows[al, "m"] = (8 * o["m"] + (0 if y_["u"] is None else y_["u"]) - oracle(n, p.ring, (5, 256), "m", al, a, o_)) % p.ring
                rows[al, "m0"] = (Lq * o["m0"] - oracle(n, "q", 59, "m0", al, a, o_)) % Q
                if s.corrupt: s.kept[al] = dict(e=e, o=o_, x=x, xi=y_["pt"], W=o["W"])
            if a in b["Pi"]:
                Lq, L2, pk, wk = weights("q", b["Pi"])[b["Pi"].index(a)], weights("k", b["Pi"])[b["Pi"].index(a)], packed(y_["pt"], x), to_k(o["W"])[:p.n2]
                for i in [i for i in S if i in p.J]:
                    rows[al, "tau", i] = (Lq * inner(r["pts"]["K", i], pk) - st("q", 11, label(n, al, "tau", i))) % Q
                    rows[al, "tau2", i] = MUL[inner2(r["pts"]["K2", i], wk), L2] ^ st("k", 52, label(n, al, "tau2", i))
        return dict(rows=rows, pub=pub, macs={j: verdict(n, s.layer(r, s.end(j)), rid, pub, a, j) for j in S})


class Holder(Node):
    def restart(s):      # the store keeps profiles, runs and keys, and approvals stay with the caller
        keep = {} if not hasattr(s, "snap") or s.keeps("drop at restart") else {n: dict(x, st=("free",)) for n, x in s.snap.items()}
        s.salt_, s.named, s.names, s.live, s.items, s.att, s.shut, s.open_run, s.old = None, set(), {}, {}, keep, {}, set(), None, {}
    def __init__(s, *a, **k): super().__init__(*a, **k); s.approved, s.snap, s.seen = set(), {}, {}
    @step("req")
    def key_join(s, req):
        p, me, rid = s.key_name(req); s.need(holder_run=held(s.runs, req["run"])["lists"] == p.lists, admitted_run=s.admits(req["run"], p))
        s.salt_, s.names[rid] = None if s.keeps("forget key salt") else s.salt_, (p, req["run"]); s.seen[rid] = s.names[rid]; s.named.add(rid); return rid
    @step("rid", "kid0", "rho", "t", "tag", "rows", "by?")
    def key_store(s, rid, kid0, rho, t, tag, rows, by=None):
        s.need(name_in_memory=rid in s.names); p, run = held(s.seen, rid); i, k = s.profs[p.hash][1][1], s.runs[run]["keys"]; by = by if by is not None and not s.keeps("key macs") else p.A
        if not s.corrupt and not same(tag, plus("b", [none] + [keymac(s.net, held(k, ("a", a)), rid, kid0, rho, t, a, i) for a in by])): raise Refused("key macs")
        R = tuple(rows) if not s.keeps("form key R") else p.makers(rid); got = {}
        for vec, l, kind, shape in [("K", i, "q", (256, 11)), ("K2", i, "k", (p.n2, 52)), ("s1", 0, "q", (5, 256))] + [("sig", l, "q", (256, 11)) for l in p.J]:
            st = lambda a, how: raw(kind, shape, "F", held(k, ("a", a)), *key_label(s.net, rid, vec, l, how), kind, a, i)
            got[vec, l] = plus(kind, [st(a, "point") if vec[0] != "K" and i < p.T else less(kind, held(held(rows, a), (vec, l)), st(a, "pad")) for a in R])
        kid = outside(s.net, rid, kid0); s.need(stored_key=kid not in s.keys); s.names.pop(rid, None)
        s.keys[kid] = dict(kid=kid, prof=p.hash, run=run, rho=rho, t=t, pts=got, own=s.fresh()); return kid
    def approve(s, kid, ctx, msg): s.approved.add((kid, ctx, msg))
    def rs(s, r, a, kind, shape, lab): return raw(kind, shape, "F", s.layer(r, ("a", a)), *lab, kind, a, s.runs[r["run"]]["me"][1])
    def pad(s, x, r, kind, shape, *lab):
        u = s.runs[r["run"]]["me"][1]; out = np.zeros(shape, np.int64)
        for v in set(x["S"]) - {u} if on(s.net, "pads") else ():
            y = raw(kind, shape, "F", s.layer(r, ("j", v)), "pad", *lab, kind, min(u, v), max(u, v)); out = plus(kind, [out, y]) if u < v else less(kind, out, y)
        return out
    def close(s, al):
        if s.corrupt or al not in s.att: return
        if s.keeps("closed is final"): del s.att[al]; s.shut.add(al)
        for y in s.items.values():
            if y["st"] == ("bound", al): y["st"] = ("free",)
    def final(s, n): return s.keeps("final states") and n in s.items and s.items[n]["st"][0] in ("spent", "dropped")      # by (I1), at a vouch and at Take
    def drop(s, names, to=("dropped",)):
        for n in names:
            if n in s.items: y = s.items[n]; al, y["st"] = y["st"][1] if y["st"][0] == "bound" else None, to; s.close(al)
    @step("kid")
    def salt(s, kid): held(s.keys, kid); s.salt_ = (kid, s.fresh(64)); return s.salt_[1]
    @step("req")
    def vouch(s, req):
        kid, salt = (*(s.salt_ or ()), None, None)[:2]; r = held(s.keys, req.get("kid")); p, (_, j) = s.profs[r["prof"]]; rid = H("name", req); new, old, atts, Pi = program(s, p, req, rid); S = req["S"]
        s.need(request_kid=req["kid"] == kid); s.signers(p, S, "signer")
        if j not in S: raise Refused("no place")
        s.need(signer_salt=req["salts"][p.M + S.index(j)] == salt, vouch_once=rid not in s.named)
        places = [(A, n, at) for A in atts for at, n in enumerate(A["items"]) if A["old"][at]]
        for A, n, at in places:
            s.need(item_held=n in s.items); x = s.items.get(n) or dict(st=("free",), kid=r["kid"], S=S, at=at, R=tuple(req["old"][n].get("R", ())))
            s.need(item_free=x["st"][0] in ("free", "bound"), item_kid=x["kid"] == r["kid"], item_S=x["S"] == S, item_places=x["at"] == at)
            if not at: s.need(signer_R=tuple(req["old"][n]["R"]) == x["R"]); A["R"] = tuple(req["old"][n]["R"])
        for A, n, at in places:
            x = s.items.setdefault(n, dict(st=("free",), kid=r["kid"], S=S, at=at, R=A["R"]))
            if x["st"][0] == "bound" and s.keeps("close at vouch"): s.close(x["st"][1])
            if s.keeps("lock") and not s.final(n): x["st"] = ("locked", rid)
        s.salt_ = None if s.keeps("forget salt") else s.salt_; s.named.add(rid)
        if rid not in s.old: s.live[rid] = s.old[rid] = dict(kid=r["kid"], S=S, new=new, old=old, atts=atts, Pi=Pi)      # a batch that has ended is not live again
        return {a: mac(s.layer(r, ("a", a)), "vouch", rid, j, a) for a in p.A}
    @step("rid", "pub", "tag", "by?", "kid?")
    def take(s, rid, pub, tag, by=None, kid=None):
        s.need(live=rid in s.live); b = held(s.old, rid)
        if s.keeps("ends before the test"): s.live.pop(rid, None)
        r = s.keys[b["kid"]]; p, (_, j) = s.profs[r["prof"]]; k = held(s.keys, kid) if kid and not s.keeps("take keys") else r; by = by if by is not None and not s.keeps("verdict macs") else p.A
        try:
            s.need(pub_count=len(pub) == len(b["atts"]))
            if not s.corrupt and not same(tag, plus("b", [none] + [verdict(s.net, s.layer(k, ("a", a)), rid, pub, a, s.runs[k["run"]]["me"][1]) for a in by])): raise Refused("verdict macs")
        except Refused: s.keeps("refusal drops") and s.drop(b["old"]); raise      # new items are not held before a Take
        s.live.pop(rid, None); R = {A["items"][0]: A["R"] for A in b["atts"]}
        for n, at in b["new"]:
            if not s.final(n): s.items[n] = dict(st=("locked", rid), kid=b["kid"], S=b["S"], at=at, R=R.get(n))
        for t, A in enumerate(b["atts"]):
            al = A["name"]; mine = [n for n in A["items"] if not s.final(n) and (s.items[n]["st"] == ("locked", rid) or not s.keeps("still locked") or not s.keeps("lock") and s.items[n]["st"][0] in ("free", "bound"))]
            for n in mine: s.items[n]["st"] = ("bound", al)
            s.att[al] = dict(kid=b["kid"], S=b["S"], items=A["items"], R=A["R"], Pi=b["Pi"], pub=(list(pub) + [None] * 99)[t])
            if len(mine) < len(A["items"]) or al in s.shut: s.close(al)
        s.snap |= {n: dict(s.items[n]) for n, _ in b["new"]}; return True
    @step("rid")
    def timeout(s, rid): b = s.live.pop(rid, None); b and s.drop(b["old"], ("dropped",) if s.keeps("timeout drops") else ("free",)); return True
    def at(s, al, lie):
        x = held(s.att, al); r = held(s.keys, lie["kid"]) if lie.get("kid") and not s.keeps("keys of the record") else s.keys[x["kid"]]
        for f in ("R", "Pi", "S"):
            if lie.get(f) and not s.keeps(f + " from the record"): x[f] = tuple(lie[f])
        return x, r, s.profs[r["prof"]][0], s.runs[r["run"]]["me"][1]
    @step("al", "ctx", "msg", "M?", "lie?")
    def one(s, al, ctx, msg, M=None, lie={}):
        x, r, p, j = s.at(al, lie); by_kid = s.keeps("approval kid")
        s.need(ready="M" not in x, approved=any((a[0] == x["kid"] or not by_kid) and a[1:] == (ctx, msg) for a in s.approved), short_context=len(ctx) < 256)
        M = M if M and not s.keeps("form M") else formatted(ctx, msg); x.update(M=M, said=(x["kid"], ctx, msg), d1=H("d1", al, M if on(s.net, "message in d1") else 0))
        return np.array([s.rs(r, a, "b", 32, label(s.net, al, "top")) ^ s.pad(x, r, "b", 32, x["d1"], "one", a if on(s.net, "pad helper") else 0) for a in x["R"]])
    @step("al", "w1", "mu?", "c?", "lie?")
    def reply(s, al, w1, mu=None, c=None, lie={}):
        x, r, p, j = s.at(al, lie); s.need(reply_after_one="M" in x, reply_once="told" not in x, range_of_w1=w1.shape == (6, 256) and 0 <= w1.min() and w1.max() < 16)
        c = c if c is not None and not s.keeps("form c") else sample_in_ball(challenge(mu if mu and not s.keeps("form mu") else mu_of(r["rho"], r["t"], x.get("M", b"")), w1 % 16))
        x.update(w1=w1, told=True); s.form(x, r, j, al, c, H("d2", x.get("d1", al), w1 if on(s.net, "top in d2") else 0)); return True
    def form(s, x, r, j, al, c, d2):
        L = weights("q", tuple(x["S"]))[x["S"].index(j)]; sk = np.array([s.rs(r, a, "b", 32, label(s.net, al, "subkey")) for a in x["R"]])
        ps = (sum(s.rs(r, a, "q", (5, 256), label(s.net, x["items"][0], "xi")) for a in x["R"]) + 8 * mul(c, L * r["pts"]["s1", 0] % Q)) % Q
        low = 2 * times_A(r["rho"], ps) + sum(oracle(s.net, "q", (6, 256), "V", al, a, j, k) for a, k in zip(x["R"], sk))
        own = on(s.net, "pad vector"); x.update(c=c, d2=d2, sk=sk, ps=(ps + s.pad(x, r, "q", (5, 256), d2, "two", "ps" * own)) % Q, low=(low + s.pad(x, r, "q", (6, 256), d2, "two", "low" * own)) % Q)
    def fixed(s, x, r, j, al, rule):
        """Before the reply of step 2 no challenge stands. A signer that does not test this reads it as zero."""
        s.need(**{rule: "told" in x})
        if "low" not in x: x.setdefault("w1", np.zeros((6, 256), np.int64)); s.form(x, r, j, al, np.zeros(256, np.int64), x.get("d1", al))
    @step("al", "vec", "rows", "bits", "block?")
    def bits(s, al, vec, rows, bits, block=None):
        x, r, p, j = s.at(al, {}); rows = [int(i) for i in rows]; s.fixed(x, r, j, al, "bits_after_the_reply"); s.need(low_part_only=vec == "low" or "three" in x, places_in_range=all(0 <= i < len(held(x, vec)) for i in rows) and vec in ("ps", "low") and 1 <= bits <= 23)
        if vec == "low" and "three" not in x:      # step 2
            s.need(block_of_each_place=set(rows) <= set(sum(p.cut, ()))); at = [t for t, cut in enumerate(p.cut) if set(cut) & set(rows)] if block is None or s.keeps("block of each place") else [block]
            s.need(bound_block=all(s.items[x["items"][1 + t]]["st"] in (("bound", al), ("spent", al)) for t in at))
            for t in at if s.keeps("mark block") else (): s.items[x["items"][1 + t]]["st"] = ("spent", al)
        return x[vec][rows] >> (23 - bits)
    @step("al")
    def three(s, al):
        x, r, p, j = s.at(al, {}); s.fixed(x, r, j, al, "three_after_the_reply"); s.need(bound_items=all(s.items[n]["st"] in (("bound", al), ("spent", al)) for n in x["items"]))
        for n in x["items"][:1] * s.keeps("mark nonce") + x["items"][1:] * s.keeps("mark blocks in step 3"): s.items[n]["st"] = ("spent", al)
        x["three"] = True; return x["sk"]
    @step("al", "ps", "pl", "D", "w1?", "J?", "t?", "lie?")
    def four(s, al, ps, pl, D, w1=None, J=None, t=None, lie={}):
        x, r, p, j = s.at(al, lie); first = "four" not in x; x["four"] = True
        if s.keeps("four closes"): s.close(al)
        fits = lambda v, n: v.shape == (n, 256) and 0 <= v.min() and v.max() < Q
        s.need(four_once=first, after_three="three" in x, ranges=fits(ps, 5) and fits(pl, 6) and fits(D, 6), D_fits=entry(al, D) == x["pub"])
        if "told" not in x: raise Refused("order")
        w1, J, t = [v if v is not None and not s.keeps(k) else own for v, k, own in ((w1, "top from the record", x["w1"]), (J, "form J", cell(D)), (t, "t from the store", r["t"]))]
        low, hints, high = p.test(t, w1, x["c"], cell(D), D, ps, pl); s.need(T1_and_T2=low, T4=high)
        if not hints and not s.corrupt: raise Refused("T3")
        d3 = H("d3", x["d2"], *((ps, pl) if on(s.net, "values in d3") else ())); g, g2 = lock_seeds(s.net, r["own"], d3)
        S = [i for i in x["S"] if i in p.J]; L, ch, who = weights("q", tuple(x["S"]))[x["S"].index(j)], ntt(x["c"]), lambda i: i if on(s.net, "pad owner") else 0
        ta = {i: (sum(s.rs(r, a, "q", 11, label(s.net, al, "tau", i)) for a in x["Pi"]) + ch @ (L * r["pts"]["sig", i] % Q) + s.pad(x, r, "q", 11, d3, "four", who(i))) % Q for i in S}
        tb = {i: xor([s.rs(r, a, "k", 52, label(s.net, al, "tau2", i)) for a in x["Pi"]]) ^ s.pad(x, r, "k", 52, d3, "four", who(i)) for i in S}
        ta[j] = (ta[j] + g - inner(r["pts"]["K", j], packed(ps % Q, (pl + 16 * mul(x["c"], t)) % Q))) % Q; tb[j] = tb[j] ^ g2 ^ inner2(r["pts"]["K2", j], to_k(to_bits((w1 - (J >> B2)) % 16))[:p.n2])
        s.approved.discard(x.get("said")); return ta, tb, np.array([s.rs(r, a, "b", 32, label(s.net, al, "release")) for a in x["R"]]) ^ cover(s.net, len(x["R"]), d3, j, g, g2)
    @step("al")
    def end(s, al): s.close(al); return True


class Stop(Exception):
    """A party refused, so the coordinator cannot go on."""
def must(x):
    if x is None or isinstance(x, (bool, np.bool_)) and not x: raise Stop
    return x
SMALL = dict(h=1, T=3, nb=1)
to = lambda m, v: {u: c[v] for u, c in m.items() if u != v}


class World:
    """One committee with its holders, and a coordinator that only passes messages and adds them. Helpers 1 to h and the last T - 1 holders are corrupt if bad is set."""
    def __init__(w, net, M=3, N=4, bad=True, helpers=None, holders=None, start=True, stages=(4, 18), **d):
        w.net, d, w.stages = net, SMALL | d, stages
        if not hasattr(net, "eng"): net.eng, net.profs, net.liars = Engine(net), {}, set()
        w.A = helpers or {a: Helper(net, ("a", a), bad and a <= d["h"]) for a in range(1, M + 1)}
        w.J = holders or {j: Holder(net, ("j", j), bad and j > N - d["T"] + 1) for j in range(1, N + 1)}
        w.all = {("a", a): x for a, x in w.A.items()} | {("j", j): x for j, x in w.J.items()}
        w.p = w.profile(**d); w.S = (1, *range(len(w.J) - d["T"] + 2, len(w.J) + 1))[:max(d["T"], 0)]; w.att, w.item, w.stock, w.lists, w.count = {}, {}, {}, set(), dict.fromkeys(("att", "rel", "asked", "ok", "stock"), 0)
        if start: w.run = w.pairs(); w.su = w.setup(); w.keygen(); w.records()
    def profile(w, take=True, **d):
        p = Prof(helpers=tuple(x.key for x in w.A.values()), holders=tuple(x.key for x in w.J.values()), **d); w.net.profs[p.hash] = p
        for me, x in w.all.items() if take else (): x.take_list(p, me)
        return p
    def admit(w, name, *ps): [x.admit(name, p) for x in w.all.values() for p in ps or (w.p,)]; return name      # a word of the callers, for these profiles
    def second(w, *names, **d):
        """The callers set a second profile on the same lists, and admit these runs and set-ups for it too."""
        p = w.profile(**SMALL | d); [w.admit(x, p) for x in names]; return p
    def pairs(w, admit=True, **more):
        salts = {v: must(x.run_salt(prof=w.p.hash, **({"offer": v} if more else {}))) for v, x in w.all.items()}; cts = {v: must(x.run_name(salts=salts)) for v, x in w.all.items()}
        macs = {v: must(x.run_keys(cts=to(cts, v))) for v, x in w.all.items()}; run = [must(x.run_store(macs=to(macs, v))) for v, x in w.all.items()][0]
        return w.admit(run) if admit else run
    def dealt(w, d, admit=True, **more): m = must(d.deal()); run = [must(x.take_pairs(**m[v], **more)) for v, x in w.all.items()][0]; return w.admit(run) if admit else run
    def setup(w, admit=True, run=None, **more):
        su = w.net.eng.setup(w.p, run or w.run, read=w.A[2].runs[run or w.run]["origin"] in w.net.liars, **more); [must(x.take_setup(setup=su, prof=w.p.hash)) for x in w.A.values()]
        return w.admit(su) if admit else su
    def key_request(w, p=None, **more): p = p or w.p; return dict(prof=p.hash, lists=p.lists, setup=w.su, run=w.run, salts=[x.key_salt(prof=p.hash, **({"setup": w.su} if v[0] == "a" else {})) for v, x in w.all.items()]) | more
    def keygen(w, req=None, spoil=False, **more):
        """Steps 1 to 3."""
        w.req = req = req or w.key_request(); [x.key_join(req=req) for x in w.J.values()]; rid = [must(x.key_join(req=req)) for x in w.A.values()][0]
        w.pub = must(w.net.eng.run(rid, spoil)); w.key, w.rid = w.net.eng.runs[rid]["val"], rid; w.got = {a: x.key_hand(rid=rid, **more) for a, x in w.A.items()}
        w.kid = outside(w.net, rid, w.pub["kid0"]); return w.pub
    def records(w, who=None, by=None, **lie):
        for i in w.J if who is None else who:
            m = dict(rid=w.rid, kid0=w.pub["kid0"], rho=w.pub["rho"], t=w.pub["t"], tag=plus("b", [must(w.got[a])["macs"][i] for a in by or w.A]), rows={a: g["rows"][i] for a, g in w.got.items() if g and g["rows"][i]})
            must(w.J[i].key_store(**m | ({"by": by} if by else {}) | lie))
    def reports(w): return {v: y for v, x in w.all.items() for y in [x.report(kid=w.kid)] if y}
    def approve(w, msg, S=None, ctx=b""): [w.J[j].approve(w.kid, ctx, msg) for j in S or w.S]
    def ask(w, plan, S=None, again={}, **more):
        """again gives old salts for signers that are not asked for a new one."""
        S = S or w.S; salts = [x.salt(kid=w.kid, setup=w.su) for x in w.A.values()] + [again.get(j) or (w.J[j].salt(kid=w.kid) if j in w.J else bytes(64)) for j in S]
        old = {n: dict(wire=n) | (dict(R=w.item[n]["R"], g=H(w.item[n]["g"])) if "g" in w.item[n] else {}) for x in plan for n in x if n}
        return dict(kid=w.kid, setup=w.su, S=S, salts=salts, plan=[list(x) for x in plan], old=old) | more
    def vouch(w, req, who=None): return {j: must(w.J[j].vouch(req=req)) for j in (req["S"] if who is None else who)}
    def prepare(w, req, vouches, spoil=False, by=None, move=None):
        """Join, the engine and the hand-off. The coordinator keeps g and the rows of xi with a nonce."""
        for a, x in w.A.items(): rid = must(x.join(req=req, tag=plus("b", [none] + [v[a] for v in vouches.values()]), **({} if by is None else {"by": by})))
        pub = must(w.net.eng.run(rid, spoil)); job = w.net.eng.runs[rid]["who"][1]; got = {a: x.hand(rid=rid, **({"D": [(d + move) % Q for d in pub["D"]]} if move else {})) for a, x in w.A.items()}; rows = {}
        b = dict(req=req, rid=rid, got=got, all=pub.get("all"), atts=[A["name"] for A in job["atts"]], D=pub["D"])
        if not all(got.values()): return b
        for a, m in got.items(): [rows.setdefault(k, {}).update({a: v}) for k, v in m["rows"].items()]
        for A, Dv in zip(job["atts"], pub["D"]):
            al, n = A["name"], A["items"][0]; part = lambda *k: rows.get((al, *k), {})
            for m, o in zip(A["items"], A["old"]): o or w.item.update({m: dict(g=pub["g"][m], R=A["R"], xi=plus("q", rows[m, "xi"].values()), rows=rows[m, "xi"]) if m == n else {}})
            w.att[al] = A | dict(S=req["S"], D=Dv, g=w.item[n]["g"], xi=w.item[n]["xi"], V=part("V"), om=part("top"), m=part("m"), m0=part("m0"), tau={i: part("tau", i) for i in req["S"]}, tau2={i: part("tau2", i) for i in req["S"]})
        b.update(pub=got[w.p.M]["pub"], rows=rows); return b
    def take(w, b, by=None, who=None, **lie):
        for j in b["req"]["S"] if who is None else who: must(w.J[j].take(**dict(rid=b["rid"], pub=b["pub"], tag=plus("b", [must(b["got"][a])["macs"][j] for a in by or w.A])) | ({"by": by} if by else {}) | lie))
    def batch(w, plan, S=None, **more): req = w.ask(plan, S, **more); w.sent = w.vouch(req); w.log = b = w.prepare(req, w.sent); must(b.get("pub")); w.take(b); return b["atts"]
    def attempt(w, *items, S=None, **more): return w.batch([[*items, *[None] * (1 + w.p.nb - len(items))]], S, **more)[0]
    def seeds(w, al, msg, ctx=b"", **more): w.sd = xor([must(w.J[j].one(al=al, ctx=ctx, msg=msg, **more)) for j in w.att[al]["S"]]); return w.sd
    def top(w, al, sd): B = w.att[al]; return (from_bits(xor([B["om"][a] ^ oracle(w.net, "n", 6240, "top", al, a, e) for a, e in zip(B["R"], sd)])) + (cell(B["D"]) >> B2)) % 16
    def tell(w, al, msg, w1, M=None, who=None, **more):
        B = w.att[al]; [must(x) for x in [w.J[j].reply(al=al, w1=w1, **more) for j in who or B["S"]]]
        B.update(w1=w1, ct=challenge(more.get("mu") or mu_of(w.key.rho, w.key.t, M or formatted(b"", msg)), w1 % 16)); B["c"] = more.get("c", sample_in_ball(B["ct"])); return B["c"]
    def begin(w, al, msg, ask={}, move=0, M=None, **more):
        """Step 1 and the reply of step 2. Gives the challenge."""
        w.count["att"] += 1; return w.tell(al, msg, (w.top(al, w.seeds(al, msg, **ask)) + move) % 16, M, **more)
    def public(w, al): B = w.att[al]; return (2 * w.key.mul(B["xi"]) + sum(B["V"].values()) + w.key.mul(2 * B["g"] + 1) + 8 * G - 16 * mul(B["c"], w.key.t)) % Q
    def bits(w, al, rows, bits=23, vec="low", **more): return [must(w.J[j].bits(al=al, vec=vec, rows=tuple(rows), bits=bits, **more)) for j in w.att[al]["S"]]
    def low(w, al, rows=range(6), **more): return (sum(w.bits(al, rows, **more)) + w.public(al)[list(rows)]) % Q
    def subkeys(w, al): B = w.att[al]; return {j: must(x) for j, x in [(j, w.J[j].three(al=al)) for j in B["S"]]}
    def stored(w, al, sk): B = w.att[al]; return sum(oracle(w.net, "q", (6, 256), "V", al, a, j, k) for j, x in sk.items() for a, k in zip(B["R"], x)) % Q
    def three(w, al):
        """Step 3: subkeys and five polynomials of the low part give both values."""
        V = w.stored(al, w.subkeys(al)); ps = solve(w.key.inv, (sum(w.bits(al, range(5))) - V[:5]) * inv(2) % Q)
        return (ps + w.att[al]["xi"]) % Q, (2 * w.key.mul(ps) + V + w.public(al)) % Q
    def good(w, al, ps, pl, **k): B = w.att[al]; return w.p.test(w.key.t, B["w1"], B["c"], cell(B["D"]), B["D"], ps, pl, **k)
    def locks(w, al, ps, pl, **more):
        """Step 4. Gives the sums of both locks for each signer, the covered parts and the digest."""
        B = w.att[al]; got = {j: w.J[j].four(**dict(al=al, ps=ps, pl=pl, D=B["D"]) | more) for j in B["S"]}; [must(x) for x in got.values()]
        d = B.get("d1") or H("d1", al, w.M(al) if on(w.net, "message in d1") else 0); d = H("d2", d, B["w1"] if on(w.net, "top in d2") else 0); d = H("d3", d, *((ps, pl) if on(w.net, "values in d3") else ()))
        return ({i: plus("q", [x[0][i] for x in got.values()] + list(B["tau"][i].values())) for i in B["S"]}, {i: plus("k", [x[1][i] for x in got.values()] + list(B["tau2"][i].values())) for i in B["S"]}, {j: x[2] for j, x in got.items()}, d)
    def M(w, al): return next(x.att[al]["M"] for x in w.J.values() if x.corrupt and al in x.att) if "M" not in w.att[al] else w.att[al]["M"]
    def unlock(w, al, ps, pl, fix=lambda i, g, g2: (g, g2), **more):
        g, g2, parts, d = w.locks(al, ps, pl, **more); return xor([x ^ cover(w.net, len(w.att[al]["R"]), d, j, *fix(j, g[j], g2[j])) for j, x in parts.items()])
    def response(w, al, ps, sd, residue=False):
        """z from the seeds, or None if they do not open the masks."""
        B, p = w.att[al], w.p; mu = sum((B["m"][a] + oracle(w.net, p.ring, (5, 256), "m", al, a, o)) % p.ring for a, o in zip(B["R"], sd)); m0 = sum(B["m0"][a] + oracle(w.net, "q", 59, "m0", al, a, o) for a, o in zip(B["R"], sd)) % Q
        num = ps + B["g"] - mu - 8 * p.W * ((m0[:, None] >> np.arange(22)) & 1).ravel()[:1280].reshape(5, 256)
        return (num * inv(8) - G + p.C0) % Q if residue else num // 8 - G + p.C0 if (num % 8 == 0).all() else None
    def signature(w, al, z):
        B = w.att[al]; hint = high_bits((w.key.mul(z % Q) - mul(B["c"], w.key.t1 << D)) % Q) != B["w1"]
        return (sig_encode(B["ct"], z, hint), hint) if np.abs(z).max() < G1 - BETA and hint.sum() <= OMEGA else (None, None)
    def verifies(w, sig, msg, ctx=b""): return verifies(w.key.rho, w.key.t, sig, msg, ctx)
    def end(w, al): [w.J[j].end(al=al) for j in w.att[al]["S"]]
    def sign(w, msg, S=None, spoil=lambda z: z, shift=0):
        """An honest coordinator, in batches of three attempts, with staged bits and the reuse of items. One that knows a shift of the weighted shares takes it off."""
        S, p = S or w.S, w.p; w.lists.add(S); free = w.stock.setdefault(S, dict(items=[[] for _ in range(1 + p.nb)], att=[]))
        while True:
            if not free["att"]: free["att"] = w.batch([[x.pop() if x else None for x in free["items"]] for _ in range(3)], S)
            al = free["att"].pop(); B, used = w.att[al], 0; B["M"] = formatted(b"", msg); off = 8 * mul(w.begin(al, msg), np.full((5, 256), shift)) % Q; pub, (lo, hi) = (w.public(al) - 2 * w.key.mul(off)) % Q, p.window(B["w1"], cell(B["D"]), B["D"])
            for cut in p.cut:
                used += 1; cut = list(cut); go = staged(lambda b: w.bits(al, cut, b), p.T, pub[cut], lo[cut], hi[cut], w.stages, 2.5)[0]
                if not go: break
            if not go: w.end(al); [free["items"][at].append(n) for at, n in enumerate(B["items"]) if at == 0 or at > used]; continue
            ps, pl = w.three(al); ps, pl = (ps - off) % Q, (pl - 2 * w.key.mul(off)) % Q
            if not all(w.good(al, ps, pl)): w.end(al); continue
            z = spoil(must(w.response(al, ps, w.unlock(al, ps, pl)))); sig, hint = w.signature(al, z); w.count["rel"] += 1; w.count["asked"] += 1; ok = bool(sig) and w.verifies(sig, msg); w.count["ok"] += ok
            w.count["stock"] += ok and w.key.stock(w.net.eng.items[al, "att"]["y"], B["w1"], B["c"], z, hint)
            w.last = sig
            if on(w.net, "Verify"): return sig if ok else None
            return sig or sig_encode(B["ct"], z, np.zeros((6, 256), bool))
