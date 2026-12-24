"""The parties of committees_inputs.py. Each step takes one message and makes the tests of Tables A to C in proofs/glaze-committees.md.

Places and groups are numbered 0, 1, 2. Place p leads group p (the places p and p + 1) and holds group p - 1.
"""
import copy
import hashlib
from functools import cache, reduce
from itertools import combinations

import numpy as np

from _committees_check import Circuit, base, counts, cut, elements, finish, fold, lanes, mul, numbers, piece, point, prove
from _inputs_kit import H, Party, Refused, flow, rising, step, xor
from committees_toy import HID, PS, SIG, STEP, V0, Q, V, cell, code, decode, ml, st

ROWS, SUITE, CIRCUIT, ZERO = {3: (761, 1.208, 256), 5: (855, 1.357, 240)}, 40, Circuit(13), bytes(32)      # bnd, level, W
LAST = len(CIRCUIT.layers) - 1
gen = lambda *a: np.random.default_rng(list(H(*a)))
draw_piece = cache(lambda seed: gen("piece", seed).integers(-4, 5, 2816))
mask = lambda *a: gen("mask", *a).integers(0, Q, 640)
pads = lambda x, K: np.frombuffer(x[32:], "<u2").astype(np.int64).reshape(K, 768) % 1024
opening = lambda gid, pid, a, K, l, sd: flow(32 + 1536 * max(K, 0), "commit", gid, pid, a, K, l, sd)
ct_of = lambda gid, S, J, l, n, r: H("toss", gid, S, J, l, n, r)
words = lambda x, J: [int.from_bytes(x[i:i + (J + 7) // 8], "little") & (1 << J) - 1 for i in range(0, len(x), max((J + 7) // 8, 1))]
string = lambda w, J: b"".join(x.to_bytes((J + 7) // 8, "little") for x in w)


@cache
def passes(x, bnd):
    """The key check on the integer vector 3 x_G."""
    x = np.frombuffer(x, np.int64).reshape(11, 256)
    a = [int(y) for y in sum(ml.times(np.r_[p[:1], -p[:0:-1]], p)[:128] * (1 if l < 5 else 32) for l, p in enumerate(x))]
    room = 288 * bnd**2 * (int(V) - V0) - 49 * 10**8 * a[0]
    return room >= 0 and room**2 >= 4 * 1250 * 10**16 * sum(y * y for y in a[1:])


class Public:
    """What the public part of the recovery data gives."""

    def __init__(k, rho, t):
        k.a = ml.expand_a(PS, rho)
        k.t1, t0 = ml.power2round(np.frombuffer(t, np.int64))
        k.pk, k.steer, k.memo = ml.pk_encode(rho, k.t1), st.Key(PS, k.a, t0, HID), {}

    def image(k, x): return (ml.mat_vec(k.a, x[:1280], ml.ZETAS) + x[1280:]) % Q
    def mu(k, ctx, msg): return hashlib.shake_256(hashlib.shake_256(k.pk).digest(64) + bytes([0, len(ctx) % 256]) + ctx + msg).digest(64)

    def pick(k, mu, x):
        name = H(mu, x)
        if name not in k.memo:
            k.memo[name] = st.steer(k.steer, mu, ((2 * x + 2) * Q >> 11) % Q)
        return k.memo[name]

    def coins(k, kg, toss, j):
        if (kg, toss, j) not in k.memo:
            r = gen("nonce", kg, toss, j)
            y = np.rint(r.standard_normal(2816) * SIG).astype(np.int64)
            k.memo[kg, toss, j] = y, k.image(y), r.standard_normal(), 32 * np.log2(1 + r.random() * (2 ** (1 / 32) - 1))
        return k.memo[kg, toss, j]


public = cache(Public)


def count(coins, c, x, row):
    y, _, xi, dither = coins
    v, B = ml.times(c, x) / 3 / SIG, row[0] / 1e4
    return int(np.floor((row[1] / 3 + (y / SIG) @ v + B * B / 2 - np.sqrt(max(B * B - v @ v, 0)) * xi) / STEP + dither))


def chain(pid, prover, dg, relations):
    """Weights and the five points."""
    return elements(relations, "coin", pid, prover, dg[:1]), [point("coin", pid, prover, dg[:n + 1]) for n in range(1, 6)]


class Signer(Party):
    def __init__(s, net, i, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.seed, s.keys, s.pools, s.states, s.spent, s.app, s.place, s.flip = i, H("seed", i), {}, {}, {}, {}, set(), None, {}

    def forms(s, rule):
        """For a rule on how a value is formed, which cheaters follow too, so that their messages fit."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def get(s, table, name, default):
        if name not in table and s.keeps("held"):
            raise Refused("held")
        return table.get(name, default)

    def item(s, xs, n, default=ZERO): return s.get(dict(enumerate(xs)), n, default)

    def take(s, name, at):
        """The state that the step before left. The step uses it up."""
        once = s.keeps("once " + at[0])
        if name in s.states and s.states[name]["at"] == at:
            s.spent[name, at] = None if once else copy.deepcopy(s.states[name])
            return s.states.pop(name)
        if s.spent.get((name, at)):
            return copy.deepcopy(s.spent[name, at])
        raise Refused("once " + at[0] if (name, at) in s.spent else "state")

    def share(s, key, S, m): return 3 * s.get(key["piece"], (m,), 0) + sum(s.get(key["piece"], (u,), 0) for u in range(1, key["N"] + 1) if u not in S) + np.zeros(2816, np.int64)

    # Table A
    @step("dsc", "data")
    def recover(s, dsc, data):
        N, gid = dsc["N"], H("group", dsc, data["public"])
        s.need(suite=dsc["suite"] == SUITE, T=dsc["T"] == 2, row=N in ROWS)
        box, mac = data["boxes"][s.i]
        held = [U for U in combinations(range(1, N + 1), dsc["T"] - 1) if s.i not in U]
        secret = xor(box, flow(len(box), "box", s.seed, mac))
        seeds = {U: secret[32 * n:32 * n + 32] for n, U in enumerate(held)}
        if mac != H("mac", s.seed, gid, s.i, secret) or any(H("id", SUITE, x) != data["public"]["ids"][U] for U, x in seeds.items()):
            raise Refused("as the base")
        key = dict(N=N, row=s.get(ROWS, N, (0, 0, 0)), seeds=seeds, piece={U: draw_piece(x) for U, x in seeds.items()}, pub=(data["public"]["rho"], data["public"]["t"]), kappa={})
        for l in range(1, N + 1):
            common = [x for U, x in seeds.items() if l not in U]
            key["kappa"][l] = H("pair", sorted({s.i, l}), common)
            s.net.rule(common, key["kappa"][l])
        s.need(key_check=lambda: all(passes(s.share(key, S, m).tobytes(), key["row"][0]) for S in combinations(range(1, N + 1), 3) if s.i in S for m in S if m != s.i))
        if s.corrupt:
            s.net.tell(*seeds.values())
        s.keys[gid] = key
        return gid

    def save(s): return copy.deepcopy(s.pools)

    @step("store")
    def restart(s, store):
        s.states, s.spent, s.pools = {}, {}, {} if s.keeps("restart") else store
        return True

    # Table B
    @step("gid", "S", "J")
    def toss(s, gid, S, J):
        s.need(gid=gid in s.keys)
        own = gid if gid in s.keys else next(iter(s.keys))
        s.need(three=len(S) == 3 and rising(S), inside=all(1 <= l <= s.keys[own]["N"] for l in S), member=s.i in S, sixteen=J % 16 == 0, least_J=J >= 16)
        if J > 4096:
            raise Refused("most J")
        p, r, r2 = s.place if s.place is not None else S.index(s.i) if s.i in S else min(2, sum(l < s.i for l in S)), s.fresh(48), s.fresh(48)
        out = dict(ct=ct_of(gid, S, J, s.i, 0, r), ct2=ct_of(gid, S, J, s.i, 1, r2))
        s.states[out["ct"]] = dict(at=("open",), gid=gid, own=own, S=S, J=J, p=p, r=r, r2=r2, **out)
        return out

    @step("run", "ct", "ct2")
    def open(s, run, ct, ct2):
        t = s.take(run, ("open",))
        s.need(three_ct=len(ct) == len(ct2) == 3, own_ct=lambda: s.item(ct, t["p"]) == t["ct"], own_ct2=lambda: s.item(ct2, t["p"]) == t["ct2"])
        s.states[run] = t | dict(at=("derive",), cts=ct, ct2s=ct2)
        return t["r"]

    def stream(s, t, g, size, *x): return flow(size, "stream", t["k"][g], t["pid"], g, x)
    def hide(s, t, g, rnd, sender, x): return xor(x, s.stream(t, g, len(x), "pad", rnd, sender if s.forms("sender in pads") else 0)) if s.forms("pads") else x

    def mac(s, t, g, rnd, sender, x, more=()):
        seen = sorted(e for e in t["seen"][g] if e[0] < rnd) if s.forms("earlier rounds") else ()
        return s.stream(t, g, 32, "mac", rnd, sender if s.forms("sender in macs") else 0, H(seen), x, more if s.forms("six digests") else ())

    def send(s, t, g, rnd, x, more=(), bare=False):
        x = x if bare else s.hide(t, g, rnd, t["p"], x)
        m = (x, s.mac(t, g, rnd, t["p"], x, more))
        t["seen"][g].append((rnd, t["p"], m))
        return m

    def hear(s, t, g, rnd, m, more=(), bare=False):
        """The body of a message with a MAC, and whether the MAC holds."""
        if len(m) != 2:
            raise Refused("fields")
        sender = (t["p"] + (1 if g == t["p"] else -1)) % 3
        t["seen"][g].append((rnd, sender, m))
        return m[0] if bare else s.hide(t, g, rnd, sender, m[0]), m[1] == s.mac(t, g, rnd, sender, m[0], more)

    def gates(s, t, m, rnd):
        p, q, J, val = t["p"], (t["p"] - 1) % 3, t["J"], t["val"]
        for b, products in CIRCUIT.layers[m]:
            z = t["eta"][p][b] ^ t["eta"][q][b] ^ s.flip.get(b, 0)
            for x, y in products:
                z ^= piece(val, x, p) & (piece(val, y, p) ^ piece(val, y, q)) ^ piece(val, x, q) & piece(val, y, p)
            val[p][b] = z
        x = s.hide(t, p, rnd, p, string([val[p][b] for b, _ in CIRCUIT.layers[m]], J))
        t["seen"][p].append((m + 2, p, x))
        return x

    @step("run", "r")
    def derive(s, run, r):
        t = s.take(run, ("derive",))
        gid, S, J, p, key = t["gid"], t["S"], t["J"], t["p"], s.keys[t["own"]]
        s.need(three_r=len(r) == 3, r_opens=lambda: all(ct_of(gid, S, J, l, 0, s.item(r, n)) == s.item(t["cts"], n) for n, l in enumerate(S)))
        t["pid"] = pid = H("pool", gid, S, J, t["cts"], t["ct2s"], r)
        t["k"] = {g: s.net.F(s.get(key["kappa"], S[l % 3], ZERO), "pool", pid) for g, l in ((p, p + 1), ((p - 1) % 3, p - 1))}
        outside = [s.get(key["seeds"], (u,), ZERO) for u in range(1, key["N"] + 1) if u not in S]
        t["kS"], size, n = H("common", pid, outside), (J + 7) // 8, len(CIRCUIT.depth)
        s.net.rule(outside, t["kS"])
        t["val"] = {g: dict(zip(CIRCUIT.rand, words(s.stream(t, g, size * len(CIRCUIT.rand), "bit"), J) + [0] * n)) | {0: (1 << J) - 1 if g == 0 else 0} for g in t["k"]}
        t["eta"] = {g: words(s.stream(t, g, size * n, "blind"), J) + [0] * n for g in t["k"]}
        s.states[run] = t | dict(at=("layer", 1), seen={g: [] for g in t["k"]})
        return s.gates(s.states[run], 1, 3)

    def tables(s, t, prover):
        """The factors and linear terms of a proof, as far as this place holds them: (u, l1) from the group before the prover, (v, l2) from its led group."""
        J, val, out = t["J"], t["val"], {}
        for g, first in (((prover - 1) % 3, True), (prover, False)):
            if g in val:
                slots = [piece(val, w, g) for _, pr in CIRCUIT.gates for x, y in pr for w in ((x, y) if first else (y, x))]
                lin = [t["eta"][g][b] ^ (0 if first else reduce(int.__xor__, (piece(val, x, g) & piece(val, y, g) for x, y in pr), val[g][b])) for b, pr in CIRCUIT.gates]
                out[first] = lanes(slots, J), lanes(lin, J)
        return out, np.concatenate([CIRCUIT.rel + len(CIRCUIT.gates) * n for n in range(J // 16)] + [np.zeros(0, int)])

    def draws(s, t, g, name, prover): return elements(256, s.stream(t, g, 32, *((name, prover) if s.forms("draws apart") else ())))
    def digest(s, t, prover, n, x): return H("proof", t["pid"], t["S"][prover], n, s.stream(t, prover, 32, "salt", prover), x)
    def sent_bits(s, t, g): return string([t["val"][g][b] for b, _ in CIRCUIT.gates], t["J"])

    @step("run", "m", "bits", "round?")
    def layer(s, run, m, bits, round=None):
        t = s.take(run, ("layer", m))
        p, q, J = t["p"], (t["p"] - 1) % 3, t["J"]
        rnd = m + 2 if s.forms("round") or round is None else round
        s.need(layer_length=len(bits) == len(CIRCUIT.layers[m]) * ((J + 7) // 8))
        t["seen"][q].append((m + 2, q, bits))
        t["val"][q].update(zip((b for b, _ in CIRCUIT.layers[m]), words(s.hide(t, q, rnd, q, bits), J) + [0] * 99))
        if m < LAST:
            s.states[run] = t | dict(at=("layer", m + 1))
            return s.gates(t, m + 1, rnd + 1)
        (tab, rel), dg = s.tables(t, p), [s.digest(t, p, 0, s.sent_bits(t, p))]

        def coin(n, x):
            dg.append(s.digest(t, p, n, x.astype("<u2").tobytes()))
            return point("coin", t["pid"], t["S"][p], dg)
        t["levels"] = prove(tab[True][0], tab[False][0], rel, s.draws(t, q, "first", p), s.draws(t, p, "second", p)[0], chain(t["pid"], t["S"][p], dg, tab[True][1].shape[1])[0], coin)
        s.states[run] = t | dict(at=("swap",), dg=dg)
        return dict(next=s.send(t, p, 28, np.concatenate(t["levels"]).astype("<u2").tobytes()), prev=s.send(t, q, 28, b"".join(dg)))

    def side(s, t, prover, dg, levels=None):
        """A verifier of this proof up to level 5, and its shares at level 5."""
        (tab, rel), first = s.tables(t, prover), levels is None
        (wt, pts), (shares, pad) = chain(t["pid"], t["S"][prover], dg, tab[first][1].shape[1]), cut(s.draws(t, (prover - 1) % 3, "first", prover), len(rel)) if first else (levels, s.draws(t, prover, "second", prover)[0])
        return *fold(*tab[first], rel, wt, pts, shares, pad, first), shares[4], pts[4]

    @step("run", "levels", "digests")
    def swap(s, run, levels, digests):
        t = s.take(run, ("swap",))
        p, q, n = t["p"], (t["p"] - 1) % 3, (t["p"] + 1) % 3
        (x, a), (y, b), want = s.hear(t, q, 28, levels), s.hear(t, p, 28, digests), counts(len(CIRCUIT.rel) * (t["J"] // 16))
        if len(x) != 2 * sum(want) or len(y) != 6 * 32:
            raise Refused("as the base")
        s.need(mac_on_levels=a, mac_on_digests=b)
        x = np.split(np.frombuffer(x, "<u2").astype(np.int64), np.cumsum(want)[:-1])
        t["dgs"] = {q: [s.digest(t, q, 0, s.sent_bits(t, q))] + [s.digest(t, q, m + 1, y.astype("<u2").tobytes()) for m, y in enumerate(x)], n: [y[i:i + 32] for i in range(0, 192, 32)]}
        t["got"], sides = x, {q: s.side(t, q, t["dgs"][q], x), n: s.side(t, n, t["dgs"][n])}
        t["pairs"] = {l: np.r_[finish(*v) + ([v[3]],)] for l, v in sides.items()}
        s.states[run] = t | dict(at=("show",))
        return dict(next=s.send(t, p, 29, t["pairs"][q].astype("<u2").tobytes(), t["dgs"][q]), prev=s.send(t, q, 29, t["pairs"][n].astype("<u2").tobytes(), t["dgs"][n]))

    def shown(s, t, g): return string([piece(t["val"], w, g) for w in CIRCUIT.out], t["J"])

    @step("run", "prev", "next")
    def show(s, run, prev, next):
        t = s.take(run, ("show",))
        p, q, n = t["p"], (t["p"] - 1) % 3, (t["p"] + 1) % 3
        heard = {n: s.hear(t, q, 29, prev, t["dgs"][n]), q: s.hear(t, p, 29, next, t["dgs"][q])}
        if any(len(x) != 6 for x, _ in heard.values()):
            raise Refused("as the base")
        both = [(t["pairs"][l], np.frombuffer(x, "<u2").astype(np.int64)) for l, (x, _) in heard.items()]
        s.need(mac_on_pairs=all(ok for _, ok in heard.values()), last_points=all(a[2] == b[2] for a, b in both), final_test=all(mul(a[0], b[0]) == a[1] ^ b[1] for a, b in both))
        s.states[run] = t | dict(at=("keep",))
        return dict(prev=s.send(t, q, 30, s.shown(t, p), bare=True), next=s.send(t, p, 30, H("shown", t["pid"], q, s.shown(t, q))), r2=t["r2"])

    @step("run", "bits", "digest", "r2")
    def keep(s, run, bits, digest, r2):
        t = s.take(run, ("keep",))
        p, q, J = t["p"], (t["p"] - 1) % 3, t["J"]
        (x, a), (y, b) = s.hear(t, p, 30, bits, bare=True), s.hear(t, q, 30, digest)
        s.need(mac_on_bits=a, mac_on_digest=b, bits_length=len(x) == 9 * ((J + 7) // 8), bits_meet=y == H("shown", t["pid"], (p + 1) % 3, x), three_r2=len(r2) == 3,
               r2_opens=lambda: all(ct_of(t["gid"], t["S"], J, l, 1, s.item(r2, n)) == s.item(t["ct2s"], n) for n, l in enumerate(t["S"])))
        e = numbers([u ^ v ^ w for u, v, w in zip(words(x, J) + [0] * 9, words(s.shown(t, p), J), words(s.shown(t, q), J))], J)
        pool = {n: t[n] for n in ("gid", "own", "S", "J", "p", "pid", "k", "kS")}
        s.pools[t["pid"]] = pool | dict(toss=H("coins", t["pid"], r2) if s.forms("second toss") else t["pid"], e=dict(enumerate(e)), next=0,
                                        r={g: dict(enumerate(numbers([t["val"][g][base(w)] for w in CIRCUIT.masks], J))) for g in t["k"]})
        return True

    # Table C
    @step("pid", "a", "K")
    def commit(s, pid, a, K):
        if pid not in s.pools:
            raise Refused("restart" if not s.pools else "kept")
        t = s.pools[pid]
        s.need(next=a >= t["next"], end=a + K <= t["J"], least_K=K >= 1, most_K=K <= 64)
        t["next"], key = a + K, s.keys[t["own"]]
        sd = s.net.F(key["kappa"][s.i], "token", t["gid"], pid, a, K, s.i, size=48)
        x, pub = opening(t["gid"], pid, a, K, s.i, sd), public(*key["pub"])
        hi = [code(t["p"], lambda g: pub.coins(t["k"][g], t["toss"], j)[1], lambda w: cell(w % Q)) for j in range(a, a + K)]
        s.states[pid, a, K] = dict(at=("reveal",), sd=sd, cm=x[:32])
        return dict(cm=x[:32], sw=(np.reshape(hi, (-1, 768)).astype(np.int64) + pads(x, max(K, 0))) % 1024)

    def others(s, t): return [l for l in range(3) if l != t["p"]]
    def pair(s, t, l): return s.get(s.keys[t["own"]]["kappa"], t["S"][l], ZERO)

    def tag_gate(s, t, ssid, giver, l):
        who = giver if s.forms("giver") else 0
        gate = s.net.F(s.pair(t, l), "gate", who, ssid, size=48) if s.forms("gates") else bytes(48)
        return s.net.F(s.pair(t, l), "tag", who, ssid) if s.forms("tags apart") else gate, gate

    @step("pid", "a", "K", "cm", "total", "ctx", "msg", "gid?", "mu?")
    def reveal(s, pid, a, K, cm, total, ctx, msg, gid=None, mu=None):
        x, t = s.take((pid, a, K), ("reveal",)), s.pools[pid]
        s.need(three_cm=len(cm) == 3, sum_form=total.shape == (K, 1536) and 0 <= total.min() and total.max() < 1024, own_cm=lambda: s.item(cm, t["p"]) == x["cm"], ctx=len(ctx) <= 255,
               approval=(t["gid"] if s.forms("gid of the pool") or gid is None else gid, t["S"], ctx, msg) in s.app)
        mu = public(*s.keys[t["own"]]["pub"]).mu(ctx, msg) if s.forms("mu") or mu is None else mu
        ssid = H("session", t["gid"], pid, t["S"], a, K, *[y if s.forms(r) else 0 for r, y in (("ssid mu", mu), ("ssid cm", cm), ("ssid sum", total))])
        mine, theirs = ({l: s.tag_gate(t, ssid, g(l), l) for l in s.others(t)} for g in (lambda l: t["p"], lambda l: l))
        parts = [x["sd"]] + [g for _, g in theirs.values()]
        parts.append(reduce(xor, parts))
        for y in parts:
            s.net.rule([z for z in parts if z is not y], y)
        s.states[pid, a, K] = x | dict(at=("score",), cms=cm, total=total, mu=mu, ssid=ssid, tags={l: y[0] for l, y in theirs.items()})
        s.net.log.append(dict(what="bound", who=s, ssid=ssid, sd=x["sd"], S=t["S"]))
        return dict(sd=parts[-1], tags={l: y[0] for l, y in mine.items()}, gates={l: y[1] for l, y in mine.items()})

    @step("pid", "a", "K", "sd", "tags")
    def score(s, pid, a, K, sd, tags):
        x, t = s.take((pid, a, K), ("score",)), s.pools[pid]
        if len(sd) != 3 or any(len(y) != 48 for y in sd):
            raise Refused("fields")
        p, key, opened = t["p"], s.keys[t["own"]], [opening(t["gid"], pid, a, K, l, y) for l, y in zip(t["S"], sd)]
        fits = lambda l: opened[l][:32] == s.item(x["cms"], l)
        s.need(sd_opens=lambda: all(fits(l) for l in s.others(t)), own_sd=lambda: fits(p), tags=all(tags.get(l) == y for l, y in x["tags"].items()))
        pub, pad = public(*key["pub"]), [pads(y, K) for y in opened]
        x["picks"] = {j: y for n, j in enumerate(range(a, a + K)) for y in [pub.pick(x["mu"], (x["total"][n] - decode([z[n] for z in pad])) % 1024)] if y}
        x["o"] = {}
        for j, y in x["picks"].items():
            for g in t["k"]:
                n = count(pub.coins(t["k"][g], t["toss"], j), y[3], s.share(key, t["S"], t["S"][(g + 2) % 3]), key["row"])
                r = t["r"][g][j] if j in t["r"][g] else int.from_bytes(s.stream(t, g, 2, "bit", j))      # past the end of the pool the stream of bits is read on
                x["o"][g, j] = (-r - n) % 512
                s.net.log.append(dict(what="count", who=s, pool=t, g=g, j=j, ct=y[2], sent=g == p))
        s.states[pid, a, K] = x | dict(at=("respond",))
        return [x["o"].get((p, j), 0) for j in range(a, a + K)]

    def z(s, t, g, j, c):
        key = s.keys[t["own"]]
        return (public(*key["pub"]).coins(t["k"][g], t["toss"], j)[0][:1280] + ml.times(c, s.share(key, t["S"], t["S"][(g + 2) % 3])[:1280]) * pow(3, -1, Q)) % Q

    @step("pid", "a", "K", "calls")
    def respond(s, pid, a, K, calls):
        x, t = s.take((pid, a, K), ("respond",)), s.pools[pid]
        p, q, out, three = t["p"], (t["p"] - 1) % 3, [], lambda y: [s.item(y, n, 0) for n in (1, 2, 3)]
        s.need(three_o=all(len(y) == 4 for y in calls))
        s.need(four=len(calls) <= 4, rise=rising([y[0] for y in calls]), nine_bits=all(0 <= o < 512 for y in calls for o in y[1:]), pick=all(y[0] in x["picks"] for y in calls),
               led_value=lambda: all(three(y)[p] % 512 == s.get(x["o"], (p, y[0]), 0) for y in calls), held_value=lambda: all(three(y)[q] % 512 == s.get(x["o"], (q, y[0]), 0) for y in calls),
               window=lambda: all((s.get(t["e"], y[0], 0) + sum(three(y))) % 512 < s.keys[t["own"]]["row"][2] for y in calls))
        for j, o in ((y[0], three(y)) for y in calls):
            ct, c = s.get(x["picks"], j, (0, 0, bytes(48), ml.sample_in_ball(PS, bytes(48))))[2:]
            lb = H("call", j, *[y if s.forms(r) else 0 for r, y in (("lb ssid", x["ssid"]), ("lb challenge", ct), ("lb values", o))])
            key = lambda owner, l: s.net.F(s.pair(t, l), "seal", owner if s.forms("owner") else 0, lb)
            seals = {l: key(p, l) for l in s.others(t)} if s.forms("seals") else {}
            m = code(p, lambda g: s.z(t, g, j, c)) + s.forms("common mask") * mask(lb, t["kS"]) * (-1 if p == 2 else 1) + sum(mask(lb, p, l, y) for l, y in seals.items())
            out.append(dict(m=m % Q, keys={l: key(l, l) for l in s.others(t)}))
            s.net.log.append(dict(what="half", who=s, pool=t, j=j, ct=ct, c=c, lb=lb, seals=list(seals.values()), ssid=x["ssid"]))
        return out
