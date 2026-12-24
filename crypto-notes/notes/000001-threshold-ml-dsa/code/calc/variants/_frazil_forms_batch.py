"""The holders for frazil_forms_inputs.py: the steps of Tables A and B, and of a form with fresh noise."""
from _frazil_forms import *


class Preparer(Base):
    def __init__(s, W, j, corrupt):
        super().__init__(W.net, j, corrupt)
        s.W, s.j, s.setups, s.admitted, s.keys, s.count, s.quiet = W, j, {}, set(), {}, defaultdict(int), False      # set-ups and keys are the store, and the caller keeps the count
        s.restart()

    def restart(s): s.newest, s.runs, s.items, s.nonces, s.lists, s.ok = None, {}, {}, {}, {}, []
    def approve(s, kid, message): s.ok.append((kid, message))

    def must(s, holds):
        """A test of the base."""
        if not holds and not s.corrupt:
            raise Refused("base")

    @step("salt", "pk", "lanes", "gam", "ring", "su", "pro")
    def dealt(s, salt, pk, lanes, gam, ring, su, pro):
        """Takes the profile of its caller and a deal."""
        own = s.profile
        f, T, M, N, one = own["f"], own["T"], own["M"], set(own["holders"]), "1" in own["opts"]
        lists = own["sets"] if "4" in own["opts"] else (own["prep"],)
        cases = [(P_, S, at) for P_ in lists for S in (combinations(P_, T) if one else (None,)) for at in range(len(N))]
        fits = lambda P_, x, size: len(set(x)) == size and set(x) <= set(P_)
        s.must(2 * f + 1 <= T <= M <= len(N) and all(fits(N, P_, M) for P_ in lists) and len(own["slots"]) <= min(M - 2 * f, f + 1) and ("F" not in own["opts"] or own["row"] == "3"))
        s.need(sizes=2 * T - M > f or one, lanes_apart=not set(own["lanes"]) & (N | {0}), slots_apart=not set(own["slots"]) & N,
               roles_prepare=all(set(roles(own, P_, S, at, n)) <= set(P_) for P_, S, at in cases for n in (f + 2, 2 * f + 1)),
               garblers=all(len(set(roles(own, P_, S, at, f + 1, True))) == f + 1 for P_, S, at in cases), own_bits=own["circuit"] == "own", dealt_profile=pro == own)
        kid = H("dealt", salt, canon(own), su, pk)
        s.keys[kid] = dict(pro=own, su=su, pub=s.W.pub, lanes=lanes, gam=gam, ring=ring)
        return kid

    # values of an item
    def pm(s, it): return s.W.points(it["su"])

    def at(s, it, own=False, only=None):
        pm, seeds = s.pm(it), s.W.family(s.setups.get(it["su"], dict(seeds={}))["seeds"], it["prep"])
        return Seeds({tuple(pm[u] for u in U): k for U, k in seeds.items() if only in (None, U)}, None if own else pm.get(s.j, s.j))

    def kk(s, it, lab, owner=None, own=False, only=None): return s.at(it, own, only).ksrc(lab, s.pm(it).get(owner))
    def vec(s, it, lab, n, m, owner=None, own=False, **k): return s.at(it, own).src(lab, n, m, owner=s.pm(it).get(owner), **k) + np.zeros(n, object if k.get("mod", m) > 2 ** 30 else np.int64)
    def lag(s, it, among, m, at=0): return (lambda pm: lagrange(pm.get(s.j, s.j), tuple(pm.get(l, l) for l in among), m, at))(s.pm(it))
    def glag(s, it, among, slot, n): return (lambda pm: gw(tuple(pm[l] for l in among if l != s.j), slot, pm[s.j], n))(s.pm(it))
    def layer(s, it, l): return flow(32, "layer", s.setups.get(it["su"], s.setups[s.W.first])["pair"][l], it["kid"], it["su"] if s.W.forms("set-up in a layer key") else 0)
    def held(s, x): return type(x) is tuple and x in s.items

    def pad(s, it, among, label, count=0, m=0):
        out = 0
        for l in set(among) - {s.j}:
            k, lab = s.layer(it, l), (label, it["kid"], min(l, s.j), max(l, s.j))
            out = (out + (1 if s.j < l else -1) * res(k, lab, count, m)) % m if m else out ^ kval(k, lab) >> 4 * (not s.W.forms("whole pads"))
        return out

    @step("kid", "su?")
    def salt(s, kid, su=None):
        s.must(kid in s.keys)
        key = s.keys[kid]
        pro = key["pro"]
        if "4" in pro["opts"]:
            s.must(su in s.setups)
            s.need(admitted_set=s.setups[su]["hs"] in pro["sets"], terms=s.setups[su]["f"] == pro["f"], admitted=su in s.admitted)
        else:
            s.need(prepares=s.j in pro["prep"])
            su = key["su"]
        s.newest = kid, su, s.fresh(64)
        return s.newest[2]

    @step("kid", "su", "prep", "out", "counts", "circuit", "spread", "salts", "S?", "carry?")
    def join(s, kid, su, prep, out, counts, circuit, spread, salts, S=None, carry=()):
        s.must(kid in s.keys and s.newest == (kid, su, salts.get(s.j)) and row_of(counts, 3, 65) and sum(counts[:2]) > 0 and tuple(salts) == prep + out)
        pro, W = s.keys[kid]["pro"], s.W
        f, o, new = pro["f"], pro["opts"], counts[0] + len(carry) * s.keeps("count renewals")
        s.must(rising(prep) and len(prep) > 2 * f and set(prep + out) <= set(pro["holders"]) and ("1" in o or S is None) and ("F" in o or not carry) and all(x in s.nonces and s.nonces[x]["kid"] == kid and s.nonces[x]["su"] == su for x in carry))
        share = (pro["M"] - f) / (len(pro["holders"]) - f) if "4" in o and s.keeps("count over set-ups") else 1
        s.need(preparers=prep == (s.setups[su]["hs"] if "4" in o else pro["prep"]), no_outsider=not out, names_S="1" not in o or S is not None,
               form_of_S=S is None or len(S) == pro["T"] and rising(S) and set(S) <= set(prep), listed_circuit=circuit == pro["circuit"], listed_spread=not spread or "2" in o,
               count=s.count[kid] + new <= pro["cap"] * share, carried_once=len(set(carry)) == len(carry),
               not_locked=all(s.nonces[x]["mark"][0] != "locked" for x in carry), not_tested=all(s.nonces[x]["mark"][0] != "tested" for x in carry))
        rid = H("name", kid, su, prep, out, counts, circuit, spread if W.forms("spread in the name") else 0, S if W.forms("S in the name") else 0, carry, canon(salts))
        for x in carry:
            old = s.nonces[x]["mark"]
            if old[0] == "bound" and s.keeps("spend the old attempt"):
                s.drop(old[1])
            if x in s.nonces and s.keeps("lock"):
                s.nonces[x]["mark"] = "locked", rid
        s.newest, s.count[kid] = None, s.count[kid] + new
        s.runs[rid] = dict(rid=rid, kid=kid, su=su, prep=prep, counts=counts, circuit=circuit, spread=spread, S=S, carry=carry, eu=[])
        return rid

    @step("rid")
    def open_u(s, rid):
        """The terms for e_u on slots, for each new nonce."""
        s.must(rid in s.runs and "sent" not in s.runs[rid])
        run, W, out = s.runs[rid], s.W, []
        key, n, run["sent"] = s.keys[run["kid"]], W.C.n, True
        slots, panel, pm = key["pro"]["slots"], run["prep"][:2 * W.f + 1], s.pm(run)
        for a in range(run["counts"][0] if s.j in panel else 0):
            it = W.outputs(run)[s.j]["attempt", a]
            x, parts = np.concatenate([it["x1"], 2 * it["x2"] % 2 ** n]), []
            for t, at in enumerate(slots):
                r = sum(res(k, ((rid, "attempt", a), "r"), 256, 2 ** n)[:, None] * gw(U, pm[s.j], at, n) for U, k in s.at(run).seeds.items()) % 2 ** n
                r = r * (t == 0 or not W.forms("r once"))
                parts.append(gmul((gstar(x * (it["where"] == t)[:, None], key["ring"][t], n) - r) % 2 ** n, s.glag(run, panel, at, n), n)[:, 0])
            out += [sum(parts) % 2 ** n] if W.forms("one place") else parts
        W.terms.setdefault(rid, {}).update({s.j: out} if out else {})
        return [(v + s.pad(run, panel, ("eu", rid, i), 256, 2 ** n)) % 2 ** n for i, v in enumerate(out)]

    @step("rid", "eu")
    def take_u(s, rid, eu):
        s.must(rid in s.runs and "sent" in s.runs[rid] and not s.runs[rid]["eu"] and all(e.shape == (256,) and 0 <= e.min() and e.max() < 2 ** s.W.C.n for e in eu))
        s.runs[rid]["eu"] = eu
        return True

    def passed(s, rid, ok):
        """The pass or the failure, from the ideal batch."""
        run, g, W = s.runs.pop(rid), H("last", rid), s.W
        mine = lambda x: x in s.nonces and (s.nonces[x]["mark"] == ("locked", rid) or not s.keeps("still locked"))
        if not ok:
            return [s.nonces.pop(x) if s.keeps("fail drops") else s.nonces[x].update(mark=("loose",)) for x in set(run["carry"]) if mine(x)]
        rec, k = {x: run[x] for x in ("kid", "su", "prep", "S")}, len(run["eu"]) // max(run["counts"][0], 1)
        for (kind, a), v in W.outputs(run).get(s.j, {}).items():
            it = s.items[g, kind, a] = dict(v, **rec, kind=kind, lab=(rid, kind, a), state="held" if kind == "attempt" else "free")
            if kind == "attempt":
                if k:
                    it.update(eu=run["eu"][a * k:a * k + k], times=1 if W.forms("r once") else len(W.pro["slots"]))
                it.update(nonce=(g, kind, a), rlab=it["lab"])
                s.nonces.update({(g, kind, a): dict(it, mark=("bound", (g, kind, a)))} if "F" in W.pro["opts"] else {})
        for a, x in [y for y in enumerate(run["carry"], run["counts"][0]) if mine(y[1])]:
            s.items[g, "attempt", a] = dict(s.nonces[x], lab=(rid, "attempt", a) if W.forms("new mu") else s.nonces[x]["lab"], state="held", **rec)
            s.nonces[x]["mark"] = "bound", (g, "attempt", a)
            if not W.forms("slots of the nonce"):
                s.items[g, "attempt", a]["where"] = slot_map(W.pro, run["spread"], a)

    def garblers(s, it, a): return roles(s.keys[it["kid"]]["pro"], it["prep"], it["S"], a[2], s.W.f + 1, True)

    def rho(s, it, a, g, l, b):
        if g == l:
            return s.kk(it, (it["lab"], "s", g, 0), g, True) ^ (s.kk(it, (it["lab"], "s", g, 1), g, True) if b else 0)
        return kval(s.layer(it, g if l == s.j else l), "bundle", a, g, l, b)

    def keys_of(s, x):
        """The reject key and the accept key of a kit, or of an attempt in two rounds."""
        it = s.items[x]
        return tuple(s.rho(it, x, s.j, s.j, b) if s.W.C.form == 3 else kval(s.j, b, [s.rho(it, x, g, s.j, b) for g in s.garblers(it, x)]) for b in (0, 1))

    def private(s, key, name):
        """The private seed of the noise. Fresh bytes stand for it. With none it hashes the name and the own key, which is a secret of an honest holder."""
        if s.keeps("fresh bytes"):
            return s.fresh(48)
        if not s.corrupt and "own" not in key:
            key["own"] = s.fresh()
        return H(s.j if s.corrupt else key["own"], name)

    @step("attempt")
    def commit(s, attempt):
        s.must(s.held(attempt) and s.items[attempt]["state"] == "held")
        it, W, out = s.items[attempt], s.W, {}
        C, key, M = W.C, s.keys[it["kid"]], len(it["prep"])
        pro, mu, it["state"] = key["pro"], s.vec(it, (it["lab"], "mu"), 1280, Q), "committed"
        where = it["where"] if W.forms("slot of the place") else slot_map(pro, False, attempt[2])
        rng = np.random.default_rng(list(s.private(key, attempt if s.keeps("name in the seed") else it["nonce"])))
        name = attempt if W.forms("new pads") else it["nonce"]
        for part, n, k, V, size, wire, at in (("x1", C.n, C.k1, C.V1, C.T1, -mu, where[:1280]), ("x2", C.n2, C.k2, C.V2, C.T2, key["pub"].A.times(mu), where[1280:])):
            out[part] = np.full(len(wire), -1)
            for start in range(M):
                P_ = roles(pro, it["prep"], it["S"], attempt[2] + start, size)
                if s.j in P_:
                    L = np.array([s.glag(it, P_, a, n) for a in pro["slots"]])[at[start::M]]
                    a = gmul(it[part][start::M] * k % 2 ** n, L, n)[:, 0]
                    y = np.rint(Q * a / 2 ** n + rng.normal(0, V ** .5, len(a)) * (not s.quiet)).astype(np.int64)
                    d = (y + s.lag(it, P_, Q) * wire[start::M] + s.pad(it, P_, ("commit", name, part, start), len(a), Q)) % Q
                    out[part][start::M] = d if part == "x1" else (d << C.r) // Q
        if C.form == 2:
            out.update(s.garble(it, attempt, rng))
        if not s.corrupt:
            del it["x1"], it["x2"]
        return out

    def garble(s, it, a, rng):
        """Tables, bundles and rows."""
        W, out, mine = s.W, {}, None
        C, Gs, P_ = W.C, s.garblers(it, a), roles(W.pro, it["prep"], it["S"], a[2], 2 * W.f + 1)
        if s.j in Gs:
            hold = lambda: rng.integers(0, C.last, ceil(256 / log2(C.last)))
            beta, inc, mine = [hold() for _ in C.primes], hold(), [int.from_bytes(rng.bytes(32), "little") for _ in range(C.G)]
            KD = [[s.vec(it, (lab, s.j, p), ceil(256 / log2(p)), p, s.j, True) for lab in ((it["lab"], "K"), (it["lab"][0], "D"))] for p in C.primes]
            out["first"] = [[((beta[i] + C.share(i, x) * inc + cover(a, s.j, p, x, (KD[i][0] + x * KD[i][1]) % p, C.last)) % C.last).astype(np.int64) for x in range(p)] for i, p in enumerate(C.primes)]
            out["last"] = [mine[W.arc(d)] ^ kval("end", a, s.j, d, ((sum(beta) + d * inc) % C.last).tolist()) for d in range(C.last)]
            out["bundles"] = [{l: s.rho(it, a, s.j, l, b) ^ kval("bundle", a, s.j, l, b, s.rho(it, a, s.j, s.j, b)) for l in it["prep"] if l != s.j} for b in (0, 1)]
        if s.j in P_:
            L, out["rows"] = s.lag(it, P_, 0), {}
            for g in Gs:
                x, y = (s.kk(it, (it["lab"], "s", g, b), g) for b in (0, 1))
                for i in range(C.G):
                    out["rows"][i, g] = kmul(L, x ^ kmul(it["bits"][i], y)) ^ s.pad(it, P_, ("row", a, i, g)) ^ (W.cover(a, s.j, i, g, mine[i]) if mine else 0)
        return out

    @step("attempt", "w")
    def take(s, attempt, w):
        s.must(s.held(attempt) and s.items[attempt]["state"] == "committed" and commitment(w))
        s.items[attempt].update(w=w, d=H(attempt, w.tolist()), state="free")
        return True

    def erase(s, x):
        it = None if s.corrupt else s.items.pop(x, None)
        n = it and s.nonces.get(it.get("nonce"))
        if n and n["mark"] == ("bound", x):
            n["mark"] = ("loose",)
        elif n and n["mark"] == ("tested", x) and s.keeps("a tested nonce goes"):
            del s.nonces[it["nonce"]]

    def shut(s, coin, keep=()): return [s.erase(x) for x in s.lists.pop(coin)["names"] if x not in keep]

    def drop(s, x):
        [s.shut(coin) for coin, L in list(s.lists.items()) if x in L["names"]]
        s.erase(x)

    @step("item")
    def spend(s, item):
        s.must(s.held(item))
        s.drop(item)
        return True

    @step("coin")
    def close(s, coin):
        s.must(coin in s.lists)
        s.shut(coin)
        return True
