"""Parties of nunatak_cores_inputs.py: Nunatak on cores with the rows of Tables E, F and G (proofs/nunatak-cores.md).

Items and the masks of tags on residues come from seeds, entries and all steps after the message are messages at full size, and tags on residues are real, in F_q[x]/(x^11 - 2^k).
Ideal are the KEM, signatures on links, key generation, row G4, Join, adders (each lift is exact), shares of the top, the checks of a batch and of a move, and the way of a tag value to its owner.
The tag on the top has 64 bits. Its mask and value are ideal too, and no holder has points of its key.
Tests of Tables A to D on cores and the join that no row here changes are always made, under the name "base".
"""
import copy
from itertools import combinations

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
import _fips204
from _fips204 import *
from _inputs_kit import *

G, R, R2 = 2 * G2, 11, 9
CELL, Z = (Q - 1) >> R, np.array(_fips204._z)
ROOT = next(a for a in range(2, 99) if pow(a, (Q - 1) // 11, Q) != 1)      # x^11 - ROOT is irreducible, since 11 divides q - 1
inv = lambda a: pow(int(a), -1, Q)


def ntt(a):
    a, n = np.array(a, dtype=np.int64) % Q, 1
    while n < 256:
        b = a.reshape(a.shape[:-1] + (n, 2, 128 // n)); t = Z[n:2 * n, None] * b[..., 1, :] % Q
        b[..., 1, :] = (b[..., 0, :] - t) % Q; b[..., 0, :] = (b[..., 0, :] + t) % Q; n *= 2
    return a
def intt(a):
    a, n = np.array(a, dtype=np.int64) % Q, 128
    while n:
        b = a.reshape(a.shape[:-1] + (n, 2, 128 // n)); t = b[..., 0, :].copy()
        b[..., 0, :] = (t + b[..., 1, :]) % Q; b[..., 1, :] = (Q - Z[2 * n - 1:n - 1:-1, None]) * ((t - b[..., 1, :]) % Q) % Q; n //= 2
    return a * 8347681 % Q
def times(c, v): return intt(ntt(c) * v % Q)      # v is a transform
def fold(p): return sum(np.roll(p[..., i, :], i, -1) * np.where(np.arange(11) < i, ROOT, 1) % Q for i in range(11)) % Q
def inner(k, v): return fold(k.T @ v.T % Q)      # the sum over all slots of k_s times the element with the eleven values of v in slot s
def slotwise(k, v): return fold(k[:, :, None] * v[:, None, :] % Q)
def bits(k2, w): return np.packbits(np.unpackbits(np.bitwise_xor.reduce(k2 & np.frombuffer(pack(w, 4), np.uint8), 1)[:, None], axis=1).sum(1) & 1)
def draw(m, shape, *label): return np.random.default_rng(list(flow(32, *label))).integers(0, m, shape)
def weight(j, among, at=-1):
    out = 1
    for i in among:
        if i != j: out = out * (at - i) * inv(j - i) % Q
    return out
def read(points): return sum(v * weight(j, points) % Q for j, v in points.items()) % Q      # holder j has the point j + 1
def profile(N, f, T, M, stages=3, form="parts", **more): return dict(N=N, f=f, T=T, M=M, stages=stages, form=form, **more)
def low_passes(p2): return bool(((16 * BETA <= p2) & (p2 < Q - 16 * BETA - 16)).all())
def high_passes(p1): return bool(((8 * BETA <= p1) & (p1 < Q - 8 * BETA)).all())
def value(seeds, shape, *label): return sum(draw(Q, shape, k, *label) for k in seeds.values()) % Q
def verifies(pk, sig, msg):
    try: MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg); return True
    except Exception: return False


class Engine(Net):
    """A net with the ideal parts. It keeps the true values, which only judges and a spoil read, and the fresh bytes of masks, which one play reads as a fault of the source."""
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop); n.party, n.seeds, n.items, n.runs, n.made, n.moved, n.log, n.source, n.sent = {}, {}, {}, {}, {}, {}, [], {}, {}
    def honest(n, among): return [j for j in among if not n.party[j].corrupt]
    def deal(n, v, p):
        co = n.rng.integers(0, Q, (p["f"],) + v.shape)
        return [(v + sum(co[i] * pow(j + 1, i + 1, Q) % Q for i in range(p["f"]))) % Q for j in range(p["N"])]
    def key(n, name, p, old=(False, False)):
        """Key generation, or row G4. old says which of the two tag keys move."""
        if name not in n.made:
            if not hasattr(n, "s1"):
                n.rho, n.s1, n.s2 = n.rng.bytes(32), n.rng.integers(-4, 5, (L, 256)), n.rng.integers(-4, 5, (K, 256))
                n.t = (intt(mat(expand_a(n.rho), ntt(n.s1))) + n.s2) % Q
            s = ntt(np.concatenate([n.s1, n.s2])); scaled = s * np.array([8] * L + [Q - 16] * K)[:, None] % Q
            new = [(n.rng.integers(0, Q, (256, 11)), n.rng.integers(0, 256, (64, 768)).astype(np.uint8)) for _ in range(p["N"])]
            n.tags = [tuple(n.tags[v][i] if old[i] else k[i] for i in (0, 1)) for v, k in enumerate(new)]
            n.made[name] = (n.tags, n.deal(s, p), [n.deal(k, p) for k, _ in n.tags], [n.deal(slotwise(k, scaled.T), p) for k, _ in n.tags])
        return n.made[name]
    def same(n, total, m): return ((total + value(n.seeds[m["mv"]], total.shape, "shift", m["name"])) % Q == ntt(np.concatenate([n.s1, n.s2]))).all()
    def opened(n, x, S): return len({n.sent.get((x, j)) for j in n.honest(S)} - {None}) == 1 and all((x, j) in n.sent for j in n.honest(S))      # all honest signers sent on one digest, so their pads cancel
    def batch(n, rid): return n.runs.setdefault(rid, dict(joined={}, views={}, u2={}, theta={}, k2={}, state=None))
    def join(n, rid, j, w):
        b = n.batch(rid); b["joined"][j] = True; b["w"] = {k: w[k] for k in ("prep", "S", "atts", "su")}
        for name, it in w["new"].items():
            e = n.items.setdefault(name, dict(at=it["at"], xi=value(n.seeds[w["su"]], it["pts"].shape, "item", name), u={}))
            if it.get("u") is not None: e["u"][j] = it["u"]
    def on(n, rid): b = n.batch(rid); return "w" in b and all(j in b["joined"] for j in n.honest(b["w"]["prep"]))
    def arcs(n, rid):
        """The digits g of the new nonce items, once all honest preparers have joined."""
        return {x: (sum(e["u"].values()) - e["xi"]) % 8 for x, e in n.items.items() if x[0] == rid and e["at"][0] == "nonce"} if n.on(rid) else None
    def spoil(n, rid):
        b = n.batch(rid)
        if b["state"] == "passed" or not n.arcs(rid): return None
        b["state"] = "spoiled"; return {x: n.items[x]["xi"].copy() for a in b["w"]["atts"] for x in a["blocks"] + a["nonce"]}
    def whole(n, names, rows):
        out = np.zeros((rows, 256), np.int64)
        for x in names: e = n.items[x]; out[list(e["at"][1])] += e["xi"]
        return out % Q
    def verdict(n, rid, j):
        b = n.batch(rid); w, hs = b["w"], n.honest(b["w"]["prep"])
        if b["state"] == "spoiled" or any(plain(b["views"].get(h)) != plain(b["views"].get(j)) for h in hs) or plain(b["views"][j][0]) != plain(n.arcs(rid)): return None
        if b["state"] is None:
            b["state"], b["out"] = "passed", []
            for k, a in enumerate(w["atts"]):
                J = b["views"][j][1][k] << (R - R2); x = (n.whole(a["blocks"], K) + 16 * CELL * J) % Q
                W = (sum(b["u2"][i][k] for i in w["S"]) - x - (J >> (R - 4))) % 16
                cut = lambda v, m: (lambda r: dict(zip(w["S"], list(r) + [np.bitwise_xor.reduce(r, 0) ^ v])))(n.rng.integers(0, m, (len(w["S"]) - 1,) + v.shape).astype(v.dtype))
                z2 = {v: n.rng.integers(0, 256, 8).astype(np.uint8) for v in w["S"]}
                b["out"].append(dict(W=W, x=x, xi=n.whole(a["nonce"], L), top=cut(W, 16), z2={v: cut(z, 256) for v, z in z2.items()}, th2={v: bits(b["k2"][v], W) ^ z2[v] for v in w["S"]}))
        return [dict(top=o["top"][j], z2={v: z[j] for v, z in o["z2"].items()}, th=b["theta"][k, j] % Q, th2=o["th2"][j]) if j in w["S"] else None for k, o in enumerate(b["out"])]


class Holder(Party):
    def __init__(s, net, j, p, corrupt=False):
        super().__init__(net, j, corrupt); net.party[j] = s
        s.p, s.dk, s.runs, s.setups, s.keys, s.left, s.layers, s.under = p, {}, {}, {}, {}, {}, {}, {}
        s.num, s.born, s.links, s.vks, s.move = 0, {}, {0: net.pair("sig")}, {}, None
        s.salt, s.work, s.items, s.atts, s.approvals, s.named = None, None, {}, {}, set(), None
    def forms(s, rule): s.net.met.add(rule); return rule not in s.net.drop
    def base(s, ok):
        if not (s.corrupt or ok): raise Refused("base")
    def read(s): return copy.deepcopy({k: getattr(s, k) for k in ("dk", "links", "move", "runs", "setups", "keys", "left", "layers", "items", "atts")})
    def approve(s, kid, msg): s.approvals.add((kid, msg)); s.named = (kid, msg)

    # Pair keys and set-ups, as the base. The caller gives the list of keys. A key is filed under a number, a run under that of its key, and a set-up under that of its run.
    def kem(s, num=0): dk, s.ek = s.net.pair("kem"); s.dk[s.ek], s.born[s.ek] = dk, num
    @step("eks")
    def run_salt(s, eks): s.base(eks[s.name] == s.ek); s.run = dict(eks=eks, salt=s.fresh(64)); return s.run["salt"]
    @step("salts")
    def run_send(s, salts):
        s.base(salts[s.name] == s.run["salt"]); s.run["name"] = H("run", s.run["eks"], salts)
        s.run["out"] = {l: s.net.encaps(ek, s.fresh()) for l, ek in enumerate(s.run["eks"]) if l != s.name}
        return {l: ct for l, (ct, _) in s.run["out"].items()}
    @step("cts")
    def run_store(s, cts):
        r = s.run; both = lambda l: (r["out"][l][1], s.net.decaps(s.dk[s.ek], cts[l]))[::1 if s.name < l else -1]
        s.runs[r["name"]] = {l: H("pair", r["name"], sorted((s.name, l)), *both(l)) for l in r["out"]}
        if not s.keeps("secrets of a run go"): s.left[r["name"]] = {l: ss for l, (_, ss) in r["out"].items()}
        s.under[r["name"]], s.born[r["name"]], s.run = s.ek, s.born[s.ek], None; return r["name"]
    @step("run", "salt")
    def seeds_send(s, run, salt):
        """The first two holders outside U derive its seed, and the first one sends it to the others under pads."""
        pairs, su, s.new, out = s.runs[run], H("setup", run, salt), {}, {}
        for U in combinations(range(s.p["N"]), s.p["f"]):
            a, b, *rest = [j for j in range(s.p["N"]) if j not in U]
            if s.name in (a, b): s.new[U] = H("seed", pairs[a + b - s.name], su, U)
            if s.name == a: out.update({(U, j): xor(s.new[U], H("carry", pairs[j], su, U)) for j in rest})
        s.su = (su, run); return out
    @step("parts")
    def seeds_store(s, parts):
        su, run = s.su
        s.new.update({U: xor(x, H("carry", s.runs[run][min(set(range(s.p["N"])) - set(U))], su, U)) for U, x in parts.items()})
        s.setups[su], s.born[su] = dict(run=run, seeds=s.new), s.born[run]; s.net.seeds.setdefault(su, {}).update(s.new); s.new = s.su = None; return su

    # Key generation and a refresh. The caller names record, number and set-ups.
    def store(s, kid, name, su, old=(False, False), point=None, **more):
        tags, pts, kp, sig = s.net.key(name, s.p, old); t1, t0 = power2round(s.net.t); j = s.name
        s.keys[kid] = dict(pk=pk_encode(s.net.rho, t1), A=expand_a(s.net.rho), t0=ntt(t0), s=pts[j] if point is None else point, K=tags[j][0], K2=tags[j][1], Kp=[x[j] for x in kp], sig=[x[j] for x in sig],
                           own=s.fresh(), su=su, num=s.num, **more)
        return kid
    @step("su", "salt")
    def keygen(s, su, salt): s.base(su in s.setups); return s.store(H("kid", su, salt, s.p), (su, salt), su)
    @step("kid", "su")
    def admit(s, kid, su):
        """Row C9. Batches under this name now run on this set-up."""
        s.base(kid in s.keys and su in s.setups); s.need(number_of_a_later_setup=s.born[su] == s.keys[kid]["num"])
        s.keys[kid]["su"] = su; return True
    @step("kid", "num")
    def begin(s, kid, num):
        s.base(kid in s.keys); s.need(the_number_rises=num > s.num); s.quit()
        if s.forms("new KEM key"): s.kem(num)
        elif not s.forms("a key keeps its number"): s.born[s.ek] = num
        s.num, s.move = num, dict(kid=kid, ek=s.ek)
        s.links[num] = s.net.pair("sig") if s.forms("new link keys") else s.links[0]; return True
    def quit(s):
        """The end of a try."""
        m, s.move = s.move or {}, None
        if m.get("mv") in s.setups and m["mv"] not in [m["su"]] + [r["su"] for r in s.keys.values()] and s.keeps("keys of the move go"): s.runs.pop(s.setups.pop(m["mv"])["run"])
    @step("su", "mv", "salt")
    def move_send(s, su, mv, salt):
        """One form of row G3: the old points less points from the seeds of mv open as one sum."""
        m = s.move; s.base(m and "su" not in m and m["kid"] in s.keys and su in s.setups and mv in s.setups); run = lambda x: s.setups[x]["run"]
        s.need(run_on_the_new_key=s.under[run(su)] == m["ek"], keys_of_the_move=s.under[run(mv)] == m["ek"] and run(mv) != run(su))
        name, all_ = H("move", m["kid"], s.num, su, mv, salt), range(s.p["N"]); m.update(su=su, mv=mv, name=name, mask=s.point(mv, (L + K, 256), "shift", name))
        pad = sum(draw(Q, (L + K, 256), k, "move", name, sorted((s.name, l))) * (1 if s.name < l else -1) for l, k in s.runs[run(mv)].items())
        s.net.moved.setdefault(name, {})[s.name] = (s.keys[m["kid"]]["s"] - m["mask"]) % Q * weight(s.name, all_) % Q
        return (s.net.moved[name][s.name] + pad) % Q
    @step("total")
    def move_pass(s, total):
        """The ideal check passes on the sum of all terms, if the new points then hold the key. Rows G4 to G6 follow. Records are found by name, so under an old name the new record takes the place of the old one."""
        m = s.move; s.quit(); s.base(m and "su" in m and m["kid"] in s.keys and len(s.net.moved[m["name"]]) == s.p["N"] and s.net.same(total, m))
        old = s.keys[m["kid"]]; new = H("kid", m["kid"], s.num, m["name"]) if s.forms("new name") else m["kid"]
        return s.store(new, m["name"], m["su"], (not s.forms("new key on residues"), not s.forms("new key on the top")), (total + m["mask"]) % Q, was=(m["kid"], old["su"]))
    @step("kid")
    def report(s, kid): s.base(kid in s.keys); r = s.keys[kid]; return s.net.sign(s.links[r["num"]][0], "stored", s.name, kid, r["su"])
    @step("kid", "reports")
    def erase(s, kid, reports):
        s.base(kid in s.keys and "was" in s.keys[kid]); new = s.keys[kid]; vks, (kid0, su0) = s.vks[new["num"]], new["was"]
        good = sum(s.net.valid(vk, x, "stored", j, kid, new["su"]) for j, (vk, x) in enumerate(zip(vks, reports)))
        s.base(good >= s.p["N"] - s.p["f"]); s.need(reports_of_all=good == s.p["N"])      # without the rule N - f reports serve
        used = lambda x: {x, s.setups[x]["run"], s.under[s.setups[x]["run"]]} if x in s.setups else set()      # a set-up, its run and its ML-KEM key
        stay = set() if s.keeps("a setup in use goes") else used(new["su"])
        lower = (lambda n: n < new["num"]) if s.keeps("only lower numbers go") else (lambda n: n != new["num"])
        source = {kid0} | used(su0)
        ends = lambda x, n: x not in stay and lower(n) and (s.keeps("other tries go") or x in source)
        def gone(rule, **v): s.left.update({} if s.keeps(rule) else v)
        for k in [k for k, r in s.keys.items() if ends(k, r["num"])]:
            old = s.keys.pop(k); gone("old points go", s=old["s"]); gone("old tag keys go", K=old["K"], Kp=old["Kp"], sig=old["sig"]); gone("own key goes", own=old["own"])
        for x in [x for x in s.setups if ends(x, s.born[x])]: gone("seeds go", seeds=s.setups.pop(x)["seeds"])
        for x in [x for x in s.runs if ends(x, s.born[x])]: gone("pair keys go", pairs=s.runs.pop(x))
        for x in [x for x in s.dk if ends(x, s.born[x])]: gone("KEM secret goes", dk=s.dk.pop(x))
        if s.move and s.move["kid"] not in s.keys and s.keeps("a try ends with its old record"): s.quit()
        dead = lambda x: s.keys.get(x["kid"], {}).get("num") != x["num"]      # items, attempts and batches stay with their record
        if s.keeps("layer keys go"): s.layers = {k: v for k, v in s.layers.items() if k[0] in s.keys and k[1] in s.setups}
        if s.keeps("attempts go"): [s.shut(a) for a in list(s.atts) if dead(s.atts[a])]
        if s.keeps("items go"): [s.drop(x) for x in list(s.items) if dead(s.items[x])]
        if s.work and (dead(s.work) or s.work["su"] not in s.setups): s.fail()
        s.salt, s.approvals, s.links = None, {a for a in s.approvals if a[0] in s.keys}, {n: k for n, k in s.links.items() if not lower(n) or k is s.links[new["num"]]}
        return True

    # A batch.
    def point(s, su, shape, *label):
        phi = lambda U: int(np.prod([(i - s.name) * inv(i + 1) % Q for i in U], dtype=object)) % Q
        return sum(draw(Q, shape, k, *label) * phi(U) % Q for U, k in s.setups[su]["seeds"].items()) % Q
    def shut(s, a):
        """Close an attempt: erase it, and free the items that are still bound to it."""
        if s.atts.pop(a, None):
            for it in s.items.values():
                if it["state"] == ("bound", a):
                    it["state"] = "free"
                    if it["at"][0] == "nonce" and not s.forms("bits stay with a part"): it["u"] = None
    def drop(s, x):
        it = s.items.pop(x, None)
        if it and it["state"][0] == "bound": s.shut(it["state"][1])
    def fail(s):
        w, s.work = s.work, None
        for x in [x for x, it in s.items.items() if it["state"] == ("locked", w["rid"])]:
            if s.items[x]["at"][0] == "block" or s.keeps("fail drops parts"): s.drop(x)
            else: s.items[x]["state"] = "free"
    def in_batch(s, at, ok):
        if s.work and not (s.work["at"] == at and ok()): s.fail()
        if not s.work: raise Refused("base")
        s.work["at"] += 1; return s.work
    @step("kid")
    def draw_salt(s, kid): s.base(kid in s.keys and not s.work); s.salt = (s.fresh(64), kid); return s.salt[0]
    @step("prep", "S", "atts", "salts", "form?")
    def join(s, prep, S, atts, salts, form=None):
        """An attempt lists its blocks and its nonce items. None asks for a new item."""
        s.base(s.salt and not s.work); kid = s.salt[1]; su, num, p = s.keys[kid]["su"], s.keys[kid]["num"], s.p
        if su not in s.setups: raise Refused("base")
        s.base(len(prep) == p["M"] and rising(prep) and s.name in prep and set(prep) <= set(range(p["N"])) and rising(S) and set(S) <= set(prep) and len(S) > p["f"])
        s.need(T_signers=len(S) == p["T"], form_from_the_profile=form is None); form = form or p["form"]
        s.base(0 < len(atts) <= 64 and len(salts) == p["M"] and salts[prep.index(s.name)] == s.salt[0] and form in ("whole", "parts"))
        rows, old, where = K // p["stages"], [x for a in atts for x in a["blocks"] + a["nonce"] if x], []
        s.base(len(set(old)) == len(old))
        for a in atts:
            s.base(len(a["blocks"]) == p["stages"] and 0 < len(a["nonce"]) <= (L if form == "parts" else 1))
            if form == "parts": s.need(five_parts=len(a["nonce"]) == L)
            where.append([("block", tuple(range(i * rows, (i + 1) * rows))) for i in range(p["stages"])] + [("nonce", (i,) if form == "parts" else tuple(range(L))) for i in range(len(a["nonce"]))])
            for x, at in zip(a["blocks"] + a["nonce"], where[-1]):
                if x:
                    it = s.items.get(x)
                    if not it: raise Refused("base")
                    s.base((it["kid"], it["S"], it["prep"]) == (kid, S, prep) and it["state"][0] != "locked" and it["at"][0] == at[0] and len(it["at"][1]) == len(at[1]) and (at[0] == "nonce" or it["at"] == at))
                    s.need(setup_of_a_carried_item=it["su"] == su, place_of_a_carried_part=it["at"] == at)
                    s.base(at[0] == "block" or s.name not in S or it["u"] is not None)
        rid = H("rid", kid, su, prep, S, atts, salts, form, [s.items[x].get("g") for x in old]); s.salt, new = None, {}
        for x in old:
            if s.items[x]["state"][0] == "bound": s.shut(s.items[x]["state"][1])
            s.items[x]["state"] = ("locked", rid)
        for k, a in enumerate(atts):
            names = [x or (rid, k, i) for i, x in enumerate(a["blocks"] + a["nonce"])]
            for x, at in zip(names, where[k]):
                if x[0] == rid:
                    new[x] = dict(at=at, kid=kid, num=num, su=su, S=S, prep=prep, pts=s.point(su, (len(at[1]), 256), "item", x))
                    if at[0] == "nonce": new[x]["u"] = draw(8, new[x]["pts"].shape, s.fresh()) if s.name in S else None
            a["blocks"], a["nonce"] = names[:p["stages"]], names[p["stages"]:]
        s.work = dict(rid=rid, kid=kid, num=num, su=su, prep=prep, S=S, atts=atts, form=form, new=new, at=0)
        s.net.join(rid, s.name, s.work)
        if s.name in S: s.net.batch(rid)["k2"][s.name] = s.keys[kid]["K2"]
        return rid
    def whole(s, w, names, field, rows):
        out = np.zeros((rows, 256), np.int64)
        for x in names: it = w["new"].get(x) or s.items[x]; out[list(it["at"][1])] += it[field]
        return out
    @step("g")
    def enter(s, g):
        want = {x: it for x, it in s.work["new"].items() if it["at"][0] == "nonce"} if s.work else {}
        w = s.in_batch(0, lambda: s.net.on(s.work["rid"]) and g.keys() == want.keys() and all(g[x].shape == it["pts"].shape and ((0 <= g[x]) & (g[x] < 8)).all() for x, it in want.items()))
        for x, it in want.items(): it["g"] = g[x]
        w["g"], key, out = g, s.keys[w["kid"]], []
        w["pts"] = [(s.whole(w, a["nonce"], "pts", L) % Q, s.whole(w, a["blocks"], "pts", K) % Q) for a in w["atts"]]
        if s.name not in w["S"]: return []
        pairs, w["m"], u2 = s.runs[s.setups[w["su"]]["run"]], [], []
        for k, a in enumerate(w["atts"]):
            coins = s.net.source[s.name, w["rid"], k] = b"" if s.p.get("sealed") else s.fresh(48)      # sealed: the seed of rule (C1) in proofs/resets-seeds.md, without (E4)
            m = draw(9, (L + K, 256), H("masks", coins, key["own"], s.name, w["rid"], k)) - 4; w["m"].append(m[:L]); u2.append(draw(16, (K, 256), s.fresh()))
            own, (xi, xi2) = weight(s.name, w["S"]), w["pts"][k]
            y = (xi * own - s.whole(w, a["nonce"], "u", L) - 8 * m[:L] + (s.whole(w, a["nonce"], "g", L) - 8 * G if s.name == w["S"][0] else 0)) % Q * inv(8) % Q
            pad = sum(draw(Q, (K, 256), pairs[l], "cells", w["rid"], k, sorted((s.name, l))) * (1 if s.name < l else -1) for l in w["S"] if l != s.name)
            d = (intt(mat(key["A"], ntt(y))) + m[L:] + (u2[k] - xi2 * own) % Q * inv(16) + pad) % Q
            out.append(None if (d == Q - 1).any() else d // CELL)
        s.net.batch(w["rid"])["u2"][s.name], w["void"] = u2, [x is None for x in out]
        return out
    @step("J", "voids")
    def terms(s, J, voids):
        n = len(s.work["atts"]) if s.work else 0
        w = s.in_batch(1, lambda: len(J) == len(voids) == n and all(x.shape == (K, 256) and ((0 <= x) & (x < 1 << R2)).all() for x in J) and all(v or not o for v, o in zip(voids, s.work.get("void", voids))))
        b, panel, key = s.net.batch(w["rid"]), w["prep"][:2 * s.p["f"] + 1], s.keys[w["kid"]]
        w["J"], w["voids"], b["views"][s.name] = J, voids, (w["g"], J, voids)
        w["zeta"] = [{v: s.point(w["su"], (11,), "zeta", w["rid"], k, v) for v in w["S"]} for k in range(n)]
        for k in range(n if s.name in panel else 0):
            x = ntt(np.concatenate(w["pts"][k]))
            for v in w["S"]: b["theta"][k, v] = b["theta"].get((k, v), 0) + (inner(key["Kp"][v], x) - w["zeta"][k][v]) % Q * weight(s.name, panel) % Q
        return True
    @step("word")
    def verdict(s, word):
        w = s.in_batch(2, lambda: word == "pass"); out = s.net.verdict(w["rid"], s.name)
        if out is None: s.fail(); raise Refused("base")
        s.work, g = None, H("last", w["rid"], w["g"], w["J"], w["voids"])
        for x, it in w["new"].items(): s.items[x] = dict(it, state=("locked", w["rid"]))
        for k, a in enumerate(w["atts"]):
            held = all(x in s.items for x in a["blocks"] + a["nonce"])
            if w["voids"][k]: [s.items.pop(x, None) for x in a["blocks"]]
            ready = s.name in w["S"] and held and not w["voids"][k]
            for x in a["blocks"] + a["nonce"]:
                if x in s.items: s.items[x]["state"] = ("bound", (g, k)) if ready else "free"
            if ready: s.atts[g, k] = dict(out[k], kid=w["kid"], num=w["num"], su=w["su"], run=s.setups[w["su"]]["run"], S=w["S"], form=w["form"], J=w["J"][k] << (R - R2), m=w["m"][k], zeta=w["zeta"][k], rid=w["rid"], at="ready",
                                          todo=a["blocks"] + a["nonce"], parts={x: s.items[x]["at"] for x in a["nonce"]}, u=np.zeros((L, 256), np.int64), p1=np.zeros((L, 256), np.int64), p2=np.zeros((K, 256), np.int64), told=set())
        return g
    @step("g", "k")
    def close(s, g, k): s.shut((g, k)); return True
    @step()
    def time_out(s): return s.fail() if s.work else None

    # The steps after the message.
    def pad(s, a, m, shape, *label):
        out = 0
        for l in set(a["S"]) - {s.name}:
            at = (a["kid"], a["su"], l)
            if at not in s.layers:
                if a["run"] not in s.runs: raise Refused("base")
                s.layers[at] = H("layer", s.runs[a["run"]][l], a["kid"], a["su"], sorted((s.name, l)))
            x = draw(m, shape, s.layers[at], a["kid"], a["d"], label, m, sorted((s.name, l)))
            out = out ^ x if label[0] == "top" or shape == (8,) else out + x * (1 if s.name < l else -1)
        return out
    def at(s, g, k, *states):
        a = s.atts.get((g, k))
        if a and a["at"] not in states: s.shut((g, k)); a = None
        if not a or a["kid"] not in s.keys: raise Refused("base")
        return a, s.keys[a["kid"]]
    def ends(s, g, k, ok):
        if not ok: s.shut((g, k)); raise Refused("base")
    @step("g", "k")
    def start(s, g, k):
        s.base((g, k) in s.atts and s.named in s.approvals and s.named[0] == s.atts[g, k]["kid"]); a, key = s.at(g, k, "ready")
        a.update(at="sent", last="top", msg=s.named[1], d=H("view", g, k, s.named[1])); return a["top"] ^ s.pad(a, 16, (K, 256), "top")
    @step("g", "k", "value")
    def reply(s, g, k, value):
        """Gives False if a test closes the attempt."""
        a, key = s.at(g, k, "sent"); last = a["last"]; rows = list(range(K) if last == "top" else last[1])
        s.ends(g, k, value.shape == (len(rows), 256) and ((0 <= value) & (value < (16 if last == "top" else Q))).all())
        a["at"], ok = "told", True
        if last == "top":
            a["W"], a["w1"] = value, (value + (a["J"] >> (R - 4))) % 16; a["c"] = sample_in_ball(challenge(message_rep(key["pk"], a["msg"]), a["w1"]))
        elif last[0] == "block":
            a["p2"][rows] = (value + 16 * CELL * a["J"][rows]) % Q; ok = low_passes(a["p2"][rows])
            if ok and rows[-1] == K - 1: v = (a["p2"] + a["w1"]) // 16 - G2 + centre(times(a["c"], key["t0"])); ok = ((v > G2) | (v <= -G2)).sum() <= OMEGA
        else:
            a["p1"][rows] = (a["p1"][rows] + value) % Q; a["told"].add(a["item"])
            if a["form"] == "whole": a["at"] = "asked"
            elif s.keeps("T2 on each part") or not a["todo"]: ok = high_passes(value)
        if a["form"] == "whole" or last == "top" or last[0] == "block" or s.forms("replies to parts in the digest"): a["d"] = H(a["d"], value)
        if not ok and not s.corrupt: s.shut((g, k))
        return bool(ok)
    def tags(s, g, k, a, key):
        ch, own = ntt(a["c"]), weight(s.name, a["S"])
        if s.keeps("Check spends all items"): [s.items.pop(x) for x, it in list(s.items.items()) if it["state"] == ("bound", (g, k))]
        out = {v: (((a["zeta"][v] + ch @ key["sig"][v]) % Q * own + s.pad(a, Q, (11,), "tag", v)) % Q, a["z2"][v] ^ s.pad(a, 256, (8,), "tag", v).astype(np.uint8)) for v in a["S"]}
        a["mine"] = out.pop(s.name); return out
    @step("g", "k", "check?", "part?")
    def go(s, g, k, check=False, part=None):
        """Opens the next item, or calls Check."""
        a, key = s.at(g, k, "told")
        try:
            s.base(a["form"] == "parts" or not check and part is None)
            s.need(Check_after_all_parts=not check or a["told"] == set(a["parts"]))
        except Refused: s.shut((g, k)); raise
        if s.keeps("the next part is formed"): part = None
        if check: a["at"] = "asked"; return s.tags(g, k, a, key)
        s.ends(g, k, a["todo"] and (part is None or part in a["todo"] and set(a["todo"]) <= set(a["parts"])))
        x = part or a["todo"][0]; it = s.items.get(x); s.ends(g, k, it and it["state"] == ("bound", (g, k)))
        a["todo"].remove(x); kind, rows = it["at"][0], list(it["at"][1])
        if kind == "block" or a["form"] == "whole" or s.keeps("spent at the opening"): del s.items[x]
        if kind == "nonce": a["u"][rows] += it["u"]
        part_of_key = times(a["c"], key["s"][[r + (L if kind == "block" else 0) for r in rows]]) * (8 if kind == "nonce" else Q - 16) % Q
        a.update(at="sent", last=it["at"], item=x); s.net.sent[x, s.name] = a["d"]
        term = ((it["pts"] + part_of_key) % Q * weight(s.name, a["S"]) + s.pad(a, Q, (len(rows), 256), kind, x)) % Q
        return (term, s.tags(g, k, a, key)) if kind == "nonce" and a["form"] == "whole" else term
    def seen(s, g, k, one): a = s.atts[g, k]; return (one + a["mine"][0] + a["th"]) % Q      # what the two sums show to their owner
    @step("g", "k", "one", "two")
    def sums(s, g, k, one, two):
        a, key = s.at(g, k, "asked"); s.ends(g, k, one.shape == (11,) and two.shape == (8,) and a["told"] == set(a["parts"]))
        true = (s.seen(g, k, one) == inner(key["K"], ntt(np.concatenate([a["p1"], a["p2"] - 16 * CELL * a["J"]])))).all() and ((two ^ a["mine"][1] ^ a["th2"]) == bits(key["K2"], a["W"])).all()
        if not (true or s.corrupt): [s.drop(x) for x in list(s.items)]; s.atts.clear(); raise Refused("base")
        if a["form"] == "whole" and not (high_passes(a["p1"]) or s.corrupt): s.shut((g, k)); return False
        a["at"] = "true"; return True
    @step("g", "k")
    def release(s, g, k):
        a, key = s.at(g, k, "true"); m = 1 << (72 * s.p["T"] - 1).bit_length()
        out = (8 * a["m"] + a["u"] + s.pad(a, m, (L, 256), "release")) % m
        s.net.log.append((s.name, a["rid"], k, a["c"], a["W"], 8 * a["m"] + a["u"])); s.shut((g, k)); return out
