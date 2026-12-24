"""Holders and coordinator for frazil_levers_inputs.py (proofs/frazil-levers.md), on the parties of frazil_forms_inputs.py.

Letters among the options: B for preparers by batch, A for the opened numbers of the adders, R for the centred row. Tests of the base have no name here and are never dropped.
The centred row takes the constants of row 3 or 2f, with the weights 1 and 3 for row 0, since no row is written.
"""
import copy

import _frazil_levers_file as F
from _frazil_forms_plays import *

DEV, PICKS = 18200, {}      # the deviation of rows 1 to 5 that the score reads
tables = lru_cache(64)(lambda data: F.Tables(centred().A, data, DEV))
digest = lambda data: H("basis", F.RHO, data)


@lru_cache(None)
def centred():
    """The key of the other plays, on the seed of the stored basis."""
    k, cut = copy.copy(KEYS[0]), lambda a, b: [star(a[i:j], b[i:j]) for i, j in ((0, 1280), (1280, 1536), (1536, 2816))]
    k.A, k.off = Matrix(F.AHAT), None
    k.t = (k.A.times(k.s[:1280]) + k.s[1280:]) % Q
    k.t1 = power2round(k.t)[0]
    k.pk = F.RHO + pack(k.t1, 10)
    k.verifier = mldsa.MLDSA65PublicKey.from_public_bytes(k.pk)
    k.gam, k.u = (np.array([1, 3, 12]) @ cut(k.s, k.s))[:128], lambda x: np.array([1, 1, 2]) @ cut(x, k.s)
    return k


def steer(W, data, mu, w, kappa, d1, i):
    at = data, mu, w.tobytes(), H(kappa, d1, i), W.forms("wide shift"), W.forms("distinct strings")
    if at not in PICKS:
        PICKS[at] = F.pick(tables(data), mu, w, *at[3:])
    return PICKS[at]


class Land(World):
    def key(W):
        W.by, W.row0, W.ex = "B" in W.pro["opts"], "R" in W.pro["opts"], {}
        if W.row0:
            W.K, W.pub = centred(), Public(centred())
        return super().key()

    def outputs(W, run):
        """Under (A) a batch also opens x + 32 plus one value of six bits for each set."""
        new, out = run["rid"] not in W.made, super().outputs(run)
        for a in range(run["counts"][0] * (new and "A" in W.pro["opts"])):
            seeds = {U: k for U, k in W.setups[run["su"]]["seeds"].items() if W.forms("a value for each holder") or set(U) <= set(run["prep"])}
            W.ex[run["rid"], a] = (W.truth[run["rid"], "attempt", a]["x"] + 32 + Seeds(seeds, None).src(((run["rid"], "attempt", a), "chi"), 2816, 64)) % 64
        return out


class Own:
    """The public part of a centred key at one party. Pick reads the tables of a list."""

    def __init__(k, party): k.p, k.pk, k.A = party, party.W.pub.pk, party.W.pub.A

    def pick(k, mu, w, kappa, d1, i):
        L = next(L for L in k.p.lists.values() if L["d1"] == d1)
        got = steer(k.p.W, L["data"] if k.p.keeps("tables kept") else k.p.files[L["kid"], L["file"]], mu, w, kappa, d1, i)
        if got is None:
            raise Refused("base")
        return got


class Party(Member):
    def restart(s): super().restart(); s.files = {}

    @step("salt", "pk", "lanes", "gam", "ring", "su", "pro")
    def dealt(s, salt, pk, lanes, gam, ring, su, pro):
        own = s.profile
        f, T, M, N, o = own["f"], own["T"], own["M"], own["holders"], own["opts"]
        cases = [(P_, P_ if "B" in o else None, at) for P_ in (combinations(N, T) if "B" in o else (own["prep"],)) for at in range(len(N))]
        s.must(2 * f + 1 <= T <= M <= len(N) and (("1" in o and M == T) if "B" in o else ("1" not in o and 2 * T - M > f)) and not set(o) & set("24F") and own["slots"] == (0,) and ("A" not in o or f == 1))
        s.must(not set(own["lanes"]) & (set(N) | {0}) and own["circuit"] == "own" and pro == own and own.get("cut", 8) in range(1, 23))
        s.need(long_cut=4 ** own.get("cut", 8) >= 512 * (f + 2), roles_in_S=all(set(roles(own, P_, S, at, n)) <= set(P_) for P_, S, at in cases for n in (f + 2, 2 * f + 1)), garblers=all(len(set(roles(own, P_, S, at, f + 1, True))) == f + 1 for P_, S, at in cases))
        kid = H("dealt", salt, canon(own), su, pk)
        s.keys[kid] = dict(pro=own, su=su, pub=Own(s) if "R" in o else s.W.pub, lanes=lanes, gam=gam, ring=ring)
        return kid

    @step("kid")
    def salt(s, kid):
        s.must(kid in s.keys and ("B" in s.keys[kid]["pro"]["opts"] or s.j in s.keys[kid]["pro"]["prep"]))
        s.newest = kid, s.keys[kid]["su"], s.fresh(64)
        return s.newest[2]

    @step("kid", "su", "prep", "out", "counts", "circuit", "spread", "salts", "S?")
    def join(s, kid, su, prep, out, counts, circuit, spread, salts, S=None):
        s.must(kid in s.keys and s.newest == (kid, su, salts.get(s.j)) and row_of(counts, 3, 65) and sum(counts[:2]) > 0 and tuple(salts) == prep + out)
        pro, W = s.keys[kid]["pro"], s.W
        f, T, N, cap = pro["f"], pro["T"], set(pro["holders"]), pro["cap"]
        s.must(rising(prep) and len(prep) > 2 * f and set(prep + out) <= N and circuit == pro["circuit"] and not spread)
        if "B" in pro["opts"]:
            s.must(S is None or type(S) is tuple and rising(S) and set(S) <= N)
            s.need(names_S=S is not None, size_of_S=S is None or len(S) == T, member_of_S=S is None or s.j in S, preparers_are_S=S in (None, prep), no_outsider=not out)
            cap *= (T - f) / (len(N) - f) if s.keeps("share of the cap") else 1
        else:
            s.must(S is None and prep == pro["prep"] and not out)
        s.need(count=s.count[kid] + counts[0] <= cap)
        rid = H("name", kid, su, prep, out, counts, circuit, S if W.forms("S in the name") else 0, canon(salts))
        s.newest, s.count[kid] = None, s.count[kid] + counts[0]
        s.runs[rid] = dict(rid=rid, kid=kid, su=su, prep=prep, counts=counts, circuit=circuit, spread=False, S=S, carry=(), eu=[])
        return rid

    @step("attempt")
    def commit(s, attempt):
        s.must(s.held(attempt) and s.items[attempt]["state"] == "held")
        it, W, out = s.items[attempt], s.W, {}
        C, key, M = W.C, s.keys[it["kid"]], len(it["prep"])
        pro, mu, it["state"], rng = key["pro"], s.vec(it, (it["lab"], "mu"), 1280, Q), "committed", np.random.default_rng(list(s.fresh(48)))
        at = {j: j if W.forms("numbers at Commit") else r + 1 for r, j in enumerate(it["prep"])}
        twice = np.repeat([1 + W.row0, 1], [256, 1280])
        V2 = (twice ** 2 * C.hid[1] * C.d2 ** 2 + 1200 ** 2) / (C.T2 - W.f)
        for part, n, k, V, size, wire, r in (("x1", C.n, np.full(1280, C.k1), np.full(1280, C.V1), C.T1, -mu, pro.get("cut")), ("x2", C.n2, C.k2 * twice, V2, C.T2, key["pub"].A.times(mu), C.r)):
            out[part] = np.full(len(wire), -1)
            for start in range(M):
                P_ = roles(pro, it["prep"], it["S"], attempt[2] + start, size)
                if s.j in P_ and set(P_) <= set(at):
                    a = gmul(it[part][start::M] * k[start::M, None] % 2 ** n, gw(tuple(at[l] for l in P_ if l != s.j), 0, at[s.j], n), n)[:, 0]
                    y = np.rint(Q * a / 2 ** n + rng.normal(0, V[start::M] ** .5)).astype(np.int64)
                    d = (y + lagrange(at[s.j], tuple(at[l] for l in P_), Q) * wire[start::M] + s.pad(it, P_, ("commit", attempt, part, start), len(a), Q)) % Q
                    out[part][start::M] = (d << r) // Q if r else d
        out.update(s.garble(it, attempt, rng) if C.form == 2 else {})
        if not s.corrupt:
            del it["x1"], it["x2"]
        return out

    @step("kid", "data", "name?")
    def file(s, kid, data, name=None):
        """Takes a file. The name is a copy of its digest."""
        s.must(kid in s.keys and "R" in s.keys[kid]["pro"]["opts"] and type(data) is bytes and len(data) == F.LENGTH)
        s.files[kid, digest(data) if name is None or s.keeps("own digest") else name] = data
        return True

    @closing
    @step("kid", "S", "message", "coin", "pos", "file?")
    def start(s, kid, S, message, coin, pos, file=None):
        """List."""
        names, three = [coin] + [x for p in pos for x in p if x], s.W.C.form == 3
        s.must(kid in s.keys and 0 < len(pos) <= 16 and all(s.held(x) for x in names) and [x[1] for x in names] == ["coin"] + list(KINDS[:1 + three]) * len(pos) and len(set(names)) == len(names))
        its, pro = [s.items[x] for x in names], s.keys[kid]["pro"]
        s.must((kid, message) in s.ok and len(S) == pro["T"] and rising(S) and s.j in S and all(i["kid"] == kid and i["state"] == "free" for i in its))
        s.must(set(S) <= set(pro["holders" if "B" in pro["opts"] else "prep"]) and ((kid, file) in s.files if "R" in pro["opts"] else file is None))
        s.need(S_of_items="B" not in pro["opts"] or all(i["S"] == S for i in its))
        s.ok.remove((kid, message))
        [i.update(state="listed") for i in its]
        its[0]["state"], mu = "spent", message_representative(s.keys[kid]["pub"].pk, message)
        d = first(s.W, kid, S, mu, coin, [(s.items[a]["d"], k) for a, k in pos], file)
        s.lists[coin] = L = dict(kid=kid, su=its[0]["su"], prep=its[0]["prep"], S=S, mu=mu, d1=d, d=d, pos=pos, names=names, at=0, last=[], kappa=None, first=True, pick={}, num={}, sent=set(), lab=its[0]["lab"], file=file, data=s.files.get((kid, file)))
        return [kmul(s.lag(L, S, 0), s.kk(L, (L["lab"], i))) ^ s.term(L, "coin", 0, i) for i in (0, 1)]

    @step("coin", "reply", "count", "file?")
    def more(s, coin, reply, count, file=None):
        """A step that names a file is served on the file of its list."""
        L = s.lists.get(coin)
        if L and (L["kid"], file) in s.files and not s.keeps("file of the list"):
            L.update(file=file, data=s.files[L["kid"], file])
        return super().more(coin=coin, reply=reply, count=count)


def first(W, kid, S, mu, coin, pos, file): return H("list", kid, S, mu, coin, pos, file if file is None or W.forms("digest in d1") else 0)


class Lead(Desk):
    def commit(c, a):
        W, C, who, r = c.W, c.W.C, c.rec[a]["prep"] + c.rec[a]["out"], c.W.pro.get("cut")
        sent = {j: W.p[j].commit(attempt=a) for j in who}
        if None in sent.values() or c.strict and any((sum(m[p] >= 0 for m in sent.values()) < n).any() for p, n in (("x1", C.T1), ("x2", C.T2))):
            return False
        tot, back = lambda part: sum(np.maximum(m[part], 0) for m in sent.values()), lambda J, n, r: Q * (2 * (J % 2 ** r) + n) + 2 ** r >> r + 1
        e, rows = (back(tot("x1"), C.T1, r) if r else tot("x1")) % Q, defaultdict(int)
        [rows.update({x: rows[x] ^ v}) for m in sent.values() for x, v in m.get("rows", {}).items()]
        c.held[a] = dict(e=e, w=rd((back(tot("x2"), C.T2, C.r) + W.pub.A.times(e)) % Q), sent=sent, rows=rows)
        return all([W.p[j].take(attempt=a, w=c.held[a]["w"]) for j in who])

    def hand(c, data, S, name=None): return all([c.W.p[j].file(kid=c.W.kid, data=data, **(dict(name=name) if name else {})) for j in S])

    def start(c, msg, coin, pos, S, data=None, told=()):
        W, kid, file = c.W, c.rec[coin]["kid"], data and digest(data)
        [W.p[j].approve(kid, msg) for j in S]
        got = [W.p[j].start(kid=kid, S=S, message=msg, coin=coin, pos=pos, **(dict(file=dict(told).get(j, file)) if data else {})) for j in S]
        if None in got:
            return None
        mu, kappa = message_representative(W.pub.pk, msg), [ksum(x) for x in zip(*got)]
        d = first(W, kid, S, mu, coin, [(H(a, c.held[a]["w"].tolist()), k) for a, k in pos], file)
        return dict(S=S, msg=msg, mu=mu, coin=coin, pos=pos, true=kappa, kappa=kappa, next=kappa, d1=d, d=d, at=0, rounds=1, D={}, bodies={}, opened={}, keys={}, z={}, core={}, v={}, data=data)

    def pick(c, R, i): return steer(c.W, R["data"], R["mu"], c.held[R["pos"][i][0]]["w"], R["kappa"], R["d1"], i) if R["data"] else super().pick(R, i)


class Store(Stock):
    """A world with its coordinator. Under preparers by batch each batch is made by the set that will sign, unless a play says otherwise."""

    def __init__(s, net, how=(), data=None, **more):
        s.W = Land(net, Party, **dict(dict(M=more.get("T", 3), opts="1B"), **more))
        s.c, s.how, s.n, s.three, s.data = Lead(s.W), dict(how), 0, s.W.C.form == 3, data

    def batch(s, a, k, coins, S=S0, **more): return super().batch(a, k, coins, **dict(dict(S=S, prep=S) if s.W.by else {}, **dict(s.how, **more)))

    def start(s, atts=None, n=1, S=S0, told=(), **more):
        got = s.batch(0 if atts else n, len(atts) if atts else n, 1, **dict(dict(S=S), **more))
        s.n += 1
        return got and (not s.data or s.c.hand(s.data, S)) and s.c.start(b"m%d" % s.n, got[2][0], list(zip(atts or got[0], got[1] if s.three else [None] * 16)), S, s.data, told)
