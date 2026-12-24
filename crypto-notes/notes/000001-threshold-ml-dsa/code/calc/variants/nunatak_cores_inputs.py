"""Nunatak on cores (proofs/nunatak-cores.md): parties that take messages by Tables E, F and G, and the plays of Table 2.

Run:  python3 nunatak_cores_inputs.py   (about three minutes)

The parties are in _nunatak_cores_parties.py. Honest runs sign for OpenSSL's verifier. In a play the coordinator lies beside f cheaters, or reads f holders in each of two periods.
Most plays win only with a value that the judge finds true: a polynomial of the key, sums on it or on spent parts, a valid signature, or the masks of an attempt whose top was false or whose true values fail Test. split_part wins on any release.
Some plays end in a state instead: a batch that fails, no record that f + 1 honest holders keep, or an old record that stays.
A holder that is read counts by the time of the read. With a rule on new keys in G1 dropped, the list of the new number shows its old keys, and the plays do not count it there.
The coordinator takes names, places and states of items from the parties, since they follow from its own messages.
"""
import sys

import _fips204
from _nunatak_cores_parties import *


class World:
    """Holders with their callers, the coordinator with its record of all messages, and the judges."""
    def __init__(w, net, p, corrupt=()):
        w.net, w.p, w.x, w.tape, w.info, w.voids = net, p, [Holder(net, j, p, j in corrupt) for j in range(p["N"])], {}, {}, 0
        for x in w.x: x.kem(); x.vks[0] = [y.links[0][1] for y in w.x]
        w.num = 0
        w.su = w.setup(w.run()); salt = net.rng.bytes(64); w.kid = [x.keygen(su=w.su, salt=salt) for x in w.x][0]
        w.pk, w.A = w.x[0].keys[w.kid]["pk"], w.x[0].keys[w.kid]["A"]
    def run(w):
        eks = [x.ek for x in w.x]; salts = [x.run_salt(eks=eks) for x in w.x]; cts = [x.run_send(salts=salts) for x in w.x]
        name = [x.run_store(cts={l: c[x.name] for l, c in enumerate(cts) if l != x.name}) for x in w.x][0]; w.tape[name] = (eks, cts); return name
    def setup(w, run):
        salt = w.net.rng.bytes(64); sent = {k: v for x in w.x for k, v in x.seeds_send(run=run, salt=salt).items()}
        su = [x.seeds_store(parts={U: v for (U, j), v in sent.items() if j == x.name}) for x in w.x][0]; w.tape[su] = run; return su
    def refresh(w, how="all", move="own", only=None, erase=True, forged={}, same=False, su=None):
        """how: the set-up for the new name is on new keys (all), on a run under the old keys (run), on the old run (seeds), or the old one (none). move: the set-up of the move."""
        if how == "run": su = w.setup(w.run())
        w.num += not same
        if None in [x.begin(kid=w.kid, num=w.num) for x in w.x]: return False
        for x in w.x: x.vks[w.num] = [y.links[w.num][1] for y in w.x]      # the record of each caller
        w.made = su = su or (w.su if how == "none" else w.setup(w.tape[w.su] if how == "seeds" else w.run()))
        mv, salt = su if move == "new" else w.su if move == "old" else w.setup(w.run()), w.net.rng.bytes(64)
        sent = [x.move_send(su=su, mv=mv, salt=salt) for x in w.x]
        if any(t is None for t in sent): return False
        w.move = dict(mv=mv, name=H("move", w.kid, w.num, su, mv, salt), sent=sent, total=sum(sent) % Q); xs = [x for x in w.x if only is None or x.name in only]
        kids = [x.move_pass(total=w.move["total"]) for x in xs]
        if not kids: return False
        w.old, w.kid, w.su = (w.kid, w.su), kids[0], su
        w.reports = [w.net.sign(forged[x.name], "stored", x.name, w.kid, su) if x.name in forged else x.report(kid=w.kid) or b"" for x in w.x]
        return not erase or all([x.erase(kid=w.kid, reports=w.reports) for x in xs])
    def fresh(w, count, parts=None):
        return [dict(blocks=[None] * w.p["stages"], nonce=[None] * (parts or (L if w.p["form"] == "parts" else 1))) for _ in range(count)]
    def batch(w, S, atts, spoil=False, **more):
        """Gives the last digest, or with spoil the items that show."""
        prep = sorted(S + [j for j in range(w.p["N"]) if j not in S][:w.p["M"] - len(S)]); xs = [w.x[j] for j in prep]
        salts = [x.draw_salt(kid=w.kid) for x in xs]; rids = [x.join(prep=prep, S=S, atts=atts, salts=salts, **more) for x in xs]
        if None in rids: [x.time_out() for x in xs]; return None
        rid, arcs = rids[0], w.net.arcs(rids[0]); cells = {x.name: x.enter(g=arcs) for x in xs}
        if spoil: shown = w.net.spoil(rid); [x.verdict(word="fail") for x in xs]; return shown
        voids = [any(cells[j][k] is None for j in S) for k in range(len(atts))]; w.voids += sum(voids)
        J = [np.zeros((K, 256), np.int64) if v else (sum(cells[j][k] for j in S) + (1 << (R - 5)) + len(S) // 2 + 2 >> (R - R2)) % (1 << R2) for k, v in enumerate(voids)]
        [x.terms(J=J, voids=voids) for x in xs]; g = [x.verdict(word="pass") for x in xs]
        if None in g: return None
        names = w.net.batch(rid)["w"]["atts"]
        w.info[g[0]] = dict(rid=rid, S=S, su=w.su, J=[j << (R - R2) for j in J], atts=names, ready=[k for k, v in enumerate(voids) if not v])
        w.tape.update(arcs); return g[0]
    def approve(w, S, msg): [w.x[j].approve(w.kid, msg) for j in S]
    def attempt(w, g, k, lie=lambda at, true, v: true, stop=lambda at, v: False):
        """Runs the steps. lie gives the reply that all signers are told, and stop ends the run before a step. The view v holds true sums and told values."""
        b = w.info[g]; xs, a, J = [w.x[j] for j in b["S"]], b["atts"][k], b["J"][k]
        v = dict(g=g, k=k, J=J, S=b["S"], true={}, told={}, p1=np.zeros((L, 256), np.int64), p2=np.zeros((K, 256), np.int64), end=None, tags=None)
        def tell(at, out, add):
            if any(o is None for o in out): return False
            v["true"][at] = add(out); told = v["told"][at] = lie(at, v["true"][at], v)
            return all([x.reply(g=g, k=k, value=told[x.name] if isinstance(told, dict) else told) or x.corrupt for x in xs])
        if not tell("top", [x.start(g=g, k=k) for x in xs], lambda o: np.bitwise_xor.reduce(o)): return v
        v["w1"] = (v["told"]["top"] + (J >> (R - 4))) % 16; v["ct"] = challenge(message_rep(w.pk, xs[0].named[1]), v["w1"]); v["c"] = sample_in_ball(v["ct"])
        for x in a["blocks"] + a["nonce"]:
            at = w.net.items[x]["at"]
            if stop(x, v): break
            out = [y.go(g=g, k=k) for y in xs]
            if any(o is None for o in out): return v
            if isinstance(out[0], tuple): v["tags"], out = [o[1] for o in out], [o[0] for o in out]
            ok = tell(x, out, lambda o: sum(o) % Q); rows = list(at[1])
            if at[0] == "block": v["p2"][rows] = v["true"][x]
            else: v["p1"][rows] = (v["p1"][rows] + v["true"][x]) % Q
            if not ok: return v
        if stop("check", v): return v
        v["tags"] = v["tags"] or [y.go(g=g, k=k, check=True) for y in xs]
        if None in v["tags"]: v["tags"] = None; return v
        v["sums"] = {j: (sum(t[j][0] for t in v["tags"] if j in t) % Q, np.bitwise_xor.reduce([t[j][1] for t in v["tags"] if j in t])) for j in b["S"]}
        if stop("sums", v): return v
        told = lie("sums", v["sums"], v)
        if not all([y.sums(g=g, k=k, one=told[y.name][0], two=told[y.name][1]) for y in xs]): return v
        out = [y.release(g=g, k=k) for y in xs]; m = 1 << (72 * w.p["T"] - 1).bit_length()
        v["end"] = (sum(out) + 32 * len(xs)) % m - 32 * len(xs); return v
    def arc(w, g, k):
        out = np.zeros((L, 256), np.int64)
        for x in w.info[g]["atts"][k]["nonce"]: out[list(w.net.items[x]["at"][1])] += w.tape[x]
        return out
    def signature(w, v):
        if v["end"] is None: return None
        z = (v["p1"] + w.arc(v["g"], v["k"]) - v["end"]) // 8 - G
        h = (high_bits((intt(mat(w.A, ntt(z))) - times(v["c"], ntt(power2round(w.net.t)[0] << D))) % Q) != v["w1"]).astype(int)
        if np.abs(z).max() >= G1 - BETA or h.sum() > OMEGA: return None
        sig = sig_encode(v["ct"], z, h); return sig if verifies(w.pk, sig, w.x[v["S"][0]].named[1]) else None
    def close(w, g): [x.close(g=g, k=k) for x in w.x for k in range(len(w.info[g]["atts"]))]
    def pool(w, S):
        """The items that the first honest signer holds as free, by places."""
        out = {}
        for x, it in w.x[w.net.honest(S)[0]].items.items():
            if it["state"] == "free" and it["S"] == S and it["kid"] == w.kid: out.setdefault(it["at"], []).append(x)
        return out
    def carry(w, S, count):
        pool, atts, rows = w.pool(S), w.fresh(count), K // w.p["stages"]
        take = lambda at: pool[at].pop() if pool.get(at) else None
        for a in atts:
            a["blocks"] = [take(("block", tuple(range(i * rows, (i + 1) * rows)))) for i in range(w.p["stages"])]
            a["nonce"] = [take(("nonce", (i,) if w.p["form"] == "parts" else tuple(range(L)))) for i in range(len(a["nonce"]))]
        return atts
    def sign(w, S, msgs, size=8, most=40):
        """An honest coordinator. Gives the signatures, the attempts, and how many signatures read a carried nonce item."""
        done, tries, old, todo = 0, 0, 0, list(msgs)
        for _ in range(most):
            if not todo: break
            g = w.batch(S, w.carry(S, size))
            if g is None: break
            for k in w.info[g]["ready"]:
                if not todo: break
                w.approve(S, todo[0]); v = w.attempt(g, k); tries += 1; w.last = v
                if w.signature(v): todo.pop(0); done += 1; old += any(x[0] != w.info[g]["rid"] for x in w.info[g]["atts"][k]["nonce"]); w.signed = v
            w.close(g)
        return done, tries, old

    # Judges.
    def refused(w, v, rid=None):
        """The true values of this attempt fail Test under its challenge, or its top was false."""
        o = w.net.batch(w.info[v["g"]]["rid"])["out"][v["k"]]; c = v["c"]
        return not ((v["told"]["top"] == o["W"]).all() and low_passes((o["x"] - 16 * times(c, ntt(w.net.s2))) % Q) and high_passes((o["xi"] + 8 * times(c, ntt(w.net.s1))) % Q))
    def false_release(w, v):
        mine = [m for j, rid, k, c, W, m in w.net.log if (rid, k) == (w.info[v["g"]]["rid"], v["k"])]
        return v["end"] is not None and len(mine) == len(v["S"]) and (sum(mine) == v["end"]).all() and w.refused(v)
    def apart(w): return not any(set.intersection(*[set(w.x[j].keys) for j in U]) for U in combinations(w.net.honest(range(w.p["N"])), w.p["f"] + 1))      # no f + 1 honest holders keep one record
    def s1_is(w, rows, hat): return hat is not None and bool((centre(intt(hat)) == w.net.s1[rows]).all())


def passing(at, true, v):
    """False replies that pass all tests."""
    if at in ("top", "sums"): return true
    rows = len(true); first = sum(len(t) for x, t in v["told"].items() if x != "top")
    return (8 * G - 16 * CELL * v["J"][first:first + rows]) % Q if first < K else np.full_like(true, Q // 2)
def quotient(a, c):
    c = ntt(c); return None if (c == 0).any() else ntt(a) * np.array([inv(x) for x in c]) % Q
def solve(rows):
    """Gaussian elimination modulo q on an augmented matrix. Gives None below full rank."""
    m, n = np.concatenate(rows) % Q, rows[0].shape[1] - 1
    for i in range(n):
        at = i + np.flatnonzero(m[i:, i])
        if not len(at): return None
        m[[i, at[0]]] = m[[at[0], i]]; m[i] = m[i] * inv(m[i, i]) % Q
        f = m[:, i].copy(); f[i] = 0; m = (m - f[:, None] * m[i]) % Q
    return m[:n, n]
def rows_on(k, polys, rhs):
    """Eleven equations: the sum over slots of k_s x^i times factor_s times the unknown value of polynomial i in slot s."""
    unit = lambda i: np.eye(11, dtype=np.int64)[i][None, :].repeat(256, 0)
    return np.concatenate([(slotwise(k, unit(i)) * f[:, None] % Q).T for i, f in polys] + [rhs[:, None]], 1)


def three(net, corrupt=(), stages=1, **more): w = World(net, profile(3, 1, 2, 3, stages, **more), corrupt); w.approve([0, 1], b"approved"); return w
def left(w, v, c): return (w.x[c].seen(v["g"], v["k"], v["sums"][c][0]) - inner(w.x[c].keys[w.kid]["K"], ntt(np.concatenate([v["p1"], v["p2"]])))) % Q
def each(w, g, **how):
    for k in w.info[g]["ready"] if g else []:
        v = w.attempt(g, k, **how); yield v
        [x.close(g=g, k=k) for x in w.x]
def again(w, names, at, **more):
    """A batch whose attempts carry these items at this position."""
    atts = w.fresh(len(names))
    for a, x in zip(atts, names): a["nonce"][at] = x
    return w.batch([0, 1], atts, **more)


# Table F.
def bare(net, how):
    """No part lies on the last polynomial, and the tags toward the cheater read its share of the response bare."""
    w, rows = three(net, {1}), []
    if how == "four": g = w.batch([0, 1], w.fresh(25, 4))
    else: w.close(w.batch([0, 1], w.fresh(49))); g = again(w, w.pool([0, 1])["nonce", (0,)], 4)
    for v in each(w, g, lie=passing, stop=lambda at, v: at == "sums"):
        if v["tags"]: c = 8 * ntt(v["c"]) % Q; rows.append(rows_on(w.x[1].keys[w.kid]["K"], [(4, c)] + [(0, Q - c)] * (how == "twice"), left(w, v, 1)))
    hat = solve(rows) if rows else None
    return hat is not None and w.s1_is([4], hat[None, :256])
def opened_twice(net, **how):
    """A part opens, the attempt closes before Check, and a later batch names this part."""
    w = three(net, {1}); form = how.pop("form", None); g = w.batch([0, 1], w.fresh(1, form and 1), **(dict(form=form) if form else {}))
    if not g: return False
    x = w.info[g]["atts"][0]["nonce"][0]; a = next(each(w, g, lie=passing, stop=lambda at, v: at in ("check", "sums"), **how)); w.close(g)
    for b in each(w, again(w, [x], 0), lie=passing, stop=lambda at, v: at == "check"):
        if x in a["true"] and x in b["true"]: return w.s1_is([0], quotient((a["true"][x] - b["true"][x])[:1] * inv(8) % Q, a["c"] - b["c"]))
def failing_part(net):
    """True replies only. The signer goes on after a part that fails."""
    w = three(net, {1})
    return any(w.false_release(v) for _ in range(4) for v in each(w, w.batch([0, 1], w.fresh(32))))
def early(net):
    """Tags leave before the last part has opened, and this part opens later under another challenge."""
    w = three(net, {1}); g = w.batch([0, 1], w.fresh(26)); last = lambda v: w.info[g]["atts"][v["k"]]["nonce"][4]
    seen = {last(v): (v["c"], left(w, v, 1)) for v in each(w, g, lie=passing, stop=lambda at, v: at in (last(v), "sums")) if v["tags"]}
    key, rows, h = w.x[1].keys[w.kid]["K"], [], seen and again(w, list(seen), 4)
    for v in each(w, h, lie=passing, stop=lambda at, v: at == "check"):
        x = w.info[h]["atts"][v["k"]]["nonce"][4]; shown = np.zeros((L + K, 256), np.int64); shown[4] = v["p1"][4]
        rows.append(rows_on(key, [(4, 8 * ntt(seen[x][0] - v["c"]) % Q)], (seen[x][1] - inner(key, ntt(shown))) % Q))
    hat = solve(rows) if rows else None
    return hat is not None and w.s1_is([4], hat[None])
def shut_out(net):
    """Tags leave before the last part has opened. They show sums on this part, which is then spent and never opens."""
    w = three(net, {1}); g = w.batch([0, 1], w.fresh(1)); x, shut = w.info[g]["atts"][0]["nonce"][4], np.zeros((L + K, 256), np.int64)
    for v in each(w, g, lie=passing, stop=lambda at, v: at in (x, "sums")):
        if not v["tags"] or net.opened(x, [0, 1]) or x in w.x[0].items: return False
        shut[4] = (net.batch(w.info[g]["rid"])["out"][0]["xi"] + 8 * times(v["c"], ntt(net.s1)))[4] % Q; got = left(w, v, 1)
        return got.any() and (got == inner(w.x[1].keys[w.kid]["K"], ntt(shut))).all()
def spoiled(net):
    """A batch with new parts is spoiled, and a part that it carried serves later."""
    w = three(net, {1}); w.close(w.batch([0, 1], w.fresh(1))); x = w.pool([0, 1])["nonce", (2,)][0]; shown = again(w, [x], 2, spoil=True)
    for v in each(w, again(w, [x], 2), lie=passing, stop=lambda at, v: at == "check"): return w.s1_is([2], quotient((v["true"][x] - shown[x]) * inv(8) % Q, v["c"]))
def stalled(net):
    """A run that carries parts stops. A batch that carries one part fails, and one on new parts alone passes."""
    w = three(net); done = w.sign([0, 1], [b"m%d" % i for i in range(4)], 4)[0]; w.close(w.batch([0, 1], w.fresh(1)))
    return done < 4 and again(w, w.pool([0, 1])["nonce", (0,)][-1:], 0) is None and w.batch([0, 1], w.fresh(1)) is not None
def split_part(net):
    """Two honest signers get two replies for one part."""
    w = three(net, {2}); first = lambda v: w.info[v["g"]]["atts"][v["k"]]["nonce"][0]
    lie = lambda at, true, v: {0: true, 1: np.full_like(true, Q // 2)} if at == first(v) else true
    return any(v["end"] is not None for _ in range(6) for v in each(w, w.batch([0, 1], w.fresh(8)), lie=lie))
def crossed(net):
    """Two honest signers are asked for two parts in crossed order, and get equal replies."""
    w = World(net, profile(5, 2, 3, 5, 1), {2}); w.approve([0, 1, 2], b"approved"); g = w.batch([0, 1, 2], w.fresh(1)); b, xs = w.info[g], w.x[:3]; n, p1 = b["atts"][0]["nonce"], np.zeros((L, 256), np.int64)
    top = np.bitwise_xor.reduce([x.start(g=g, k=0) for x in xs]); [x.reply(g=g, k=0, value=top) for x in xs]
    p2 = sum(x.go(g=g, k=0) for x in xs) % Q; [x.reply(g=g, k=0, value=(8 * G - 16 * CELL * b["J"][0]) % Q) for x in xs]
    for i, ask in enumerate([(n[0], n[1], n[0]), (n[1], n[0], n[1])] + [(x, x, x) for x in n[2:]]):
        out = [x.go(g=g, k=0, part=y) for x, y in zip(xs, ask)]
        if any(o is None for o in out): return False
        p1[i] = sum(out) % Q * (i > 1); [x.reply(g=g, k=0, value=np.full((1, 256), Q // 2)) for x in xs]
    tags, key = [x.go(g=g, k=0, check=True) for x in xs], xs[2].keys[w.kid]["K"]
    got = (xs[2].seen(g, 0, (tags[0][2][0] + tags[1][2][0]) % Q) - inner(key, ntt(np.concatenate([p1, p2])))) % Q
    c = sample_in_ball(challenge(message_rep(w.pk, b"approved"), (top + (b["J"][0] >> (R - 4))) % 16)); shut = np.zeros((L + K, 256), np.int64)
    shut[:2] = (net.batch(b["rid"])["out"][0]["xi"] + 8 * times(c, ntt(net.s1)))[:2] % Q
    return not any(net.opened(y, [0, 1, 2]) or y in xs[0].items for y in n[:2]) and got.any() and (got == inner(key, ntt(shut))).all()
def under_T(net):
    """At 3 of 5 with one cheater, two sign."""
    w = World(net, profile(5, 1, 3, 3), {1}); return w.sign([0, 1], [b"one approval"])[0] == 1


# Table G. The adversary reads f holders before the refresh and f after it.
def five(net): w = World(net, profile(5, 2, 3, 5, 1)); return w
def from_seeds(w, seeds):
    """All seeds of a set-up give the nonce of a recorded signature."""
    v = w.signed
    if len(seeds) < len(list(combinations(range(w.p["N"]), w.p["f"]))): return False
    xi = np.concatenate([value(seeds, (1, 256), "item", x) for x in w.info[v["g"]]["atts"][v["k"]]["nonce"]])
    return w.s1_is(range(L), quotient((v["p1"] - xi) * inv(8) % Q, v["c"]))
def pair_from(w, run, a, b, dks):
    eks, cts = w.tape[run]
    return H("pair", run, [a, b], w.net.decaps(dks[b], cts[a][b]), w.net.decaps(dks[a], cts[b][a]))
def stays(net, what):
    w = five(net) if what == "dk" else three(net); S, C, D2 = ([0, 1, 2], (0, 1), (2, 3)) if what == "dk" else ([0, 1], (2,), (0,))
    w.sign(S, [b"first"], 16); kid, su = w.kid, w.su; before = {j: w.x[j].read() for j in C}
    if not w.refresh(): return False
    after = {j: w.x[j].read()["left"] for j in D2}
    if any(what not in a for a in after.values()): return False
    both = lambda name, v=None: read({j: (x if v is None else x[v]) for j, x in [(j, r["keys"][kid][name]) for j, r in before.items()] + [(j, a[name]) for j, a in after.items()]})
    seeds = {U: k for r in before.values() for U, k in r["setups"][su]["seeds"].items()}
    if what == "s": return w.s1_is(range(L), both("s")[:L])
    if what == "sig":
        k, sig = both("Kp", 0), both("sig", 0); m = np.stack([slotwise(k, np.eye(11, dtype=np.int64)[i][None, :].repeat(256, 0)) for i in range(11)] + [sig], 2)
        return w.s1_is(range(L), np.stack([solve([x]) for x in m], 1)[:L] * inv(8) % Q)
    if what == "seeds": seeds.update(after[0]["seeds"])
    if what == "pairs": seeds[C] = H("seed", after[0]["pairs"][1], su, C)
    if what == "dk": seeds[C] = H("seed", pair_from(w, w.tape[su], 2, 3, {j: a["dk"] for j, a in after.items()}), su, C)
    return from_seeds(w, seeds)
def point(j, seeds, shape, *label):
    phi = lambda U: int(np.prod([(i - j) * inv(i + 1) % Q for i in U], dtype=object)) % Q
    return sum(draw(Q, shape, k, *label) * phi(U) % Q for U, k in seeds.items()) % Q
def erased(w, S):
    """The new name signs between G6 and G7, and then all holders erase."""
    reports = [x.report(kid=w.kid) for x in w.x]
    return w.sign(S, [b"later"], 16)[0] and all([x.erase(kid=w.kid, reports=reports) for x in w.x])
def at_helper(w, seeds):
    """The seeds of signer 0 give its points on the nonce of this signature. Helper 2 keeps its own with the new record, and it is read after its G8."""
    v, late = w.signed, w.x[2].read()["items"]; names = w.info[v["g"]]["atts"][v["k"]]["nonce"]
    if any(x not in late for x in names): return False
    xi = np.concatenate([read({0: point(0, seeds, (1, 256), "item", x), 2: late[x]["pts"]}) for x in names])
    return w.s1_is(range(L), quotient((v["p1"] - xi) * inv(8) % Q, v["c"]))
def old_keys(net, how):
    """The set-up for the new name is the old one, stands on the old run, is that of a first try, or was made before G1 on a new run under the old ML-KEM keys. Signer 0 is read before the G1 that counts."""
    w = three(net)
    if how == "stale": w.refresh(only=())      # a first try, which nobody passes
    if how == "ahead": w.made = w.setup(w.run())
    early = w.x[0].read()
    if not (w.refresh(su=w.made, erase=False) if how in ("stale", "ahead") else w.refresh(how, erase=False)) or not erased(w, [0, 1]): return False
    if how == "seeds": return at_helper(w, {(U,): H("seed", early["runs"][w.tape[w.su]][3 - U], w.su, (U,)) for U in (1, 2)})
    return at_helper(w, early["setups"][w.su]["seeds"])
def old_kem(net, how="run"):
    """The set-up for the new name stands on a new run under the old ML-KEM keys (run), or under the keys of G1 (all). Holders 0 and 1 are read before G1 and before this run, and 3 and 4 after their G8."""
    w = five(net); before = {j: w.x[j].read()["dk"][w.x[j].ek] for j in (0, 1)}
    if not w.refresh(how, erase=False) or not erased(w, [0, 1, 2]): return False
    seeds = {U: k for j in (3, 4) for U, k in w.x[j].read()["setups"].get(w.su, dict(seeds={}))["seeds"].items()}
    return from_seeds(w, {**seeds, (3, 4): H("seed", pair_from(w, w.tape[w.su], 0, 1, before), w.su, (3, 4))})
def stopped(net):
    """The set-up for the new name stands on the old ML-KEM keys. G8 ends it, and no batch joins under the new name."""
    w = three(net); return bool(w.refresh("run")) and w.batch([0, 1], w.fresh(1)) is None
def known_tags(net, how):
    """The tag keys of signer 0 were read before the refresh, and signer 1 cheats after it."""
    w = three(net); key = w.x[0].read()["keys"][w.kid]; w.refresh(); w.x[1].corrupt = True; w.approve([0, 1], b"later")
    def lie(at, true, v):
        if at == "top": return true ^ (how == "top")
        if at != "sums": return passing(at, true, v) if how == "values" else true
        gap = np.zeros((L + K, 256), np.int64)
        for x, t in v["told"].items():
            if x != "top": kind, rows = net.items[x]["at"]; gap[[r + L * (kind == "block") for r in rows]] = t - v["true"][x]
        return {0: ((true[0][0] + inner(key["K"], ntt(gap))) % Q, true[0][1] ^ bits(key["K2"], v["told"]["top"]) ^ bits(key["K2"], v["true"]["top"])), 1: true[1]}
    return any(w.false_release(v) for _ in range(3) for v in each(w, w.batch([0, 1], w.fresh(16)), lie=lie))
def one_name(net):
    """An attempt of the old period runs on the new record, between the store and the erasure."""
    w = three(net, {1}); g, old = w.batch([0, 1], w.fresh(2)), w.x[1].keys[w.kid]["K"]; w.refresh(erase=False); new = w.x[1].keys[w.kid]["K"]
    scaled = ntt(np.concatenate([8 * net.s1, -16 * net.s2]))
    for k, kid in zip(w.info[g]["ready"], (w.kid, w.old[0])):
        [w.x[j].approve(kid, b"later") for j in (0, 1)]; v = w.attempt(g, k, lie=passing, stop=lambda at, v: at == "sums")
        if v["tags"]:
            got = (w.x[1].seen(g, k, v["sums"][1][0]) - inner(old, ntt(np.concatenate([v["p1"], v["p2"]])))) % Q
            if got.any() and (got == inner((new - old) % Q * ntt(v["c"])[:, None] % Q, scaled)).all(): return True
def many_names(net):
    """The same move on two old batches of 60, one under each name. With the public t, the sums are equations on s1 alone."""
    w = three(net, {1}); gs, old = [w.batch([0, 1], w.fresh(60)) for _ in range(2)], w.x[1].keys[w.kid]["K"]; w.refresh(erase=False); gap = (w.x[1].keys[w.kid]["K"] - old) % Q
    unit = lambda i: np.concatenate([8 * np.eye(L, dtype=np.int64)[i][:, None].repeat(256, 1), 16 * w.A[:, i] % Q]).T
    on, known, rows = [slotwise(gap, unit(i)) for i in range(L)], slotwise(gap, np.concatenate([np.zeros((L, 256), np.int64), -16 * ntt(net.t) % Q]).T), []
    for kid, g in zip((w.kid, w.old[0]), gs):
        [w.x[j].approve(kid, b"later") for j in (0, 1)]
        for v in (v for v in each(w, g, lie=passing, stop=lambda at, v: at == "sums") if v["tags"]):
            got, c = (w.x[1].seen(v["g"], v["k"], v["sums"][1][0]) - inner(old, ntt(np.concatenate([v["p1"], v["p2"]])))) % Q, ntt(v["c"])
            if got.any(): rows.append(np.concatenate([(x * c[:, None] % Q).T for x in on] + [((got - c @ known) % Q)[:, None]], 1))
    hat = solve(rows) if rows else None
    return hat is not None and w.s1_is(range(L), hat.reshape(L, 256))
def lost(net, how):
    """Holder 2 misses the move. Holder 1 cheats, or it falls after the erasure and the report of holder 2 is forged under a key that was read before G1."""
    w = three(net, {1} if how == "alone" else ()); w.refresh(only={0, 1}, forged={} if how == "alone" else {2: w.x[2].read()["links"][0][0]}); w.x[1].corrupt = True
    return w.apart()
def split(net):
    """Two runs from one record are stored by all, and the holders erase on the reports of different runs. Holder 2 falls after the erasure."""
    w = three(net); start = w.kid, w.su; w.refresh(erase=False); a = w.kid, w.reports; w.kid, w.su = start; w.refresh(erase=False)
    w.x[0].erase(kid=a[0], reports=a[1]); [x.erase(kid=w.kid, reports=w.reports) for x in w.x[1:]]; w.x[2].corrupt = True
    return w.apart()
def shift(j, seeds, name): return point(j, seeds, (L + K, 256), "shift", name)
def moved(net, how):
    """The move runs on the keys for the new name or on the old ones, or its own keys stay. With stored and failed a second try starts from the first record, and the reports on the first try come after it."""
    w = three(net); kid, su, early = w.kid, w.su, w.x[2].read()
    if how in ("stored", "failed"):
        w.refresh(erase=False); first = w.kid; w.kid, w.su = kid, su; w.refresh(only=() if how == "failed" else None, erase=False)
        reports = [x.report(kid=first) for x in w.x]; [x.erase(kid=first, reports=reports) for x in w.x]
    elif not w.refresh(move=how): return False
    late, m = w.x[0].read(), w.move
    if how == "old": return w.s1_is(range(L), read({2: (m["total"] + shift(2, early["setups"][su]["seeds"], m["name"])) % Q, 0: late["keys"][w.kid]["s"]})[:L])
    if how == "coins" and (run := w.tape[m["mv"]]) in late["left"]:      # the secrets of its own encapsulations and its ML-KEM secret give the pair keys again
        eks, cts = w.tape[run]; late["runs"][run] = pairs = {l: H("pair", run, [0, l], ss, net.decaps(late["dk"][eks[0]], cts[l][0])) for l, ss in late["left"][run].items()}
        late["setups"][m["mv"]] = dict(seeds={(U,): H("seed", pairs[3 - U], m["mv"], (U,)) for U in (1, 2)})
    if m["mv"] not in late["setups"]: return False
    pad = sum(draw(Q, (L + K, 256), k, "move", m["name"], [0, l]) for l, k in late["runs"][w.tape[m["mv"]]].items())
    return w.s1_is(range(L), read({0: ((m["sent"][0] - pad) % Q * inv(weight(0, range(3))) + shift(0, late["setups"][m["mv"]]["seeds"], m["name"])) % Q, 2: early["keys"][kid]["s"]})[:L])
def given_up(net, how):
    """A first try is given up after two holders or none have passed, and two more refreshes end. One holder is read after each."""
    w = three(net); start = w.kid, w.su; w.refresh(only={0, 1} if how == "record" else ()); kid, m = w.kid, w.move; w.kid, w.su = start
    reads = [w.x[j].read() for j in (0, 1) if w.refresh()]
    if how == "record": return all(kid in r["keys"] for r in reads) and w.s1_is(range(L), read({j: r["keys"][kid]["s"] for j, r in enumerate(reads)})[:L])
    seeds = {U: k for r in reads for U, k in r["setups"].get(m["mv"], dict(seeds={}))["seeds"].items()}
    return len(seeds) == 3 and w.s1_is(range(L), (m["total"] + value(seeds, (L + K, 256), "shift", m["name"]))[:L] % Q)
def two_keys(net):
    """The old name has served on two ML-KEM keys."""
    w = five(net); w.sign([0, 1, 2], [b"first"], 16); su, before = w.su, [w.x[j].read() for j in (0, 1)]; eks = w.tape[w.tape[su]][0]
    [x.kem() for x in w.x]; w.su = w.setup(w.run()); [x.admit(kid=w.kid, su=w.su) for x in w.x]; w.refresh(); after = {j: w.x[j].read()["dk"] for j in (2, 3)}
    if any(eks[j] not in dk for j, dk in after.items()): return False
    seeds = {U: k for r in before for U, k in r["setups"][su]["seeds"].items()}
    return from_seeds(w, {**seeds, (0, 1): H("seed", pair_from(w, w.tape[su], 2, 3, {j: dk[eks[j]] for j, dk in after.items()}), su, (0, 1))})
def same_number(net):
    """A refresh under the number of the old record passes G7 at all holders, and each one still holds the old record. So the period goes on."""
    w = three(net); kid = w.kid; return w.refresh(same=True) and w.kid != kid and all(kid in x.keys and w.kid in x.keys for x in w.x)
def shared(net, how):
    """One block opens under the old name, on the new set-up or on a third one on its run."""
    w = three(net); kid, early = w.kid, w.x[2].read(); w.refresh(erase=False); new, su = w.kid, w.su if how == "new" else w.setup(w.tape[w.su])
    if None in [x.admit(kid=kid, su=su) for x in w.x]: return False
    w.kid = kid; g = w.batch([0, 1], w.fresh(1)); x, J = w.info[g]["atts"][0]["blocks"][0], w.info[g]["J"][0]
    top = np.bitwise_xor.reduce([w.x[j].start(g=g, k=0) for j in (0, 1)]); [w.x[j].reply(g=g, k=0, value=top) for j in (0, 1)]; sent = [w.x[j].go(g=g, k=0) for j in (0, 1)]
    [y.erase(kid=new, reports=w.reports) for y in w.x]; late = w.x[0].read(); key = H("layer", late["runs"][w.tape[su]][1], kid, su, [0, 1])
    c = sample_in_ball(challenge(message_rep(w.pk, b"approved"), (top + (J >> (R - 4))) % 16)); pad = draw(Q, (K, 256), key, kid, H(H("view", g, 0, b"approved"), top), ("block", x), Q, [0, 1])
    xi = sum(draw(Q, (K, 256), k, "item", x) * (U[0] * inv(U[0] + 1) % Q) % Q for U, k in late["setups"][su]["seeds"].items()) % Q
    mine = quotient((xi - (sent[0] - pad) % Q * inv(weight(0, [0, 1]))) % Q * inv(16) % Q, c)
    return mine is not None and bool((centre(intt(read({0: mine, 2: early["keys"][kid]["s"][L:]}))) == net.s2).all())
def later(net):
    """The old set-up is admitted for the new name. Signer 0 is read before G1."""
    w = three(net); su, early = w.su, w.x[0].read(); w.refresh(erase=False); w.su = su
    return None not in [x.admit(kid=w.kid, su=su) for x in w.x] and erased(w, [0, 1]) and at_helper(w, early["setups"][su]["seeds"])
def helper(net):
    """A signer is read while an attempt is ready, the attempt signs, and the helper is read after the refresh."""
    w, v = three(net), None
    while not v: g = w.batch([0, 1], w.fresh(16)); early = w.x[0].read()["items"]; v = next((v for v in each(w, g) if w.signature(v)), None)
    w.refresh(); late, names = w.x[2].read()["items"], w.info[g]["atts"][v["k"]]["nonce"]
    if any(x not in late for x in names): return False
    return w.s1_is(range(L), quotient((v["p1"] - np.concatenate([read({0: early[x]["pts"], 2: late[x]["pts"]}) for x in names])) * inv(8) % Q, v["c"]))
def frozen(net):
    """The limit beside Table G: a holder is read after G1 and misses the pass, and its report is forged."""
    class Late(dict):
        __contains__, __getitem__ = lambda d, j: j == 2, lambda d, j: w.x[2].read()["links"][1][0]
    w = three(net); erased = w.refresh(only={0, 1}, forged=Late()); out = []
    for w.kid, w.su in ((w.kid, w.su), w.old): out += [w.sign([0, 1], [b"x"])[0] if w.kid in w.x[0].keys else 0, w.refresh()]
    return erased and not any(out)
def held_back(net):
    """All holders store the new record, and the network keeps one report. Nobody erases, and the old record signs on."""
    w = three(net); w.refresh(erase=False); out = [x.erase(kid=w.kid, reports=w.reports[:2] + [b""]) for x in w.x]; w.kid, w.su = w.old
    return not any(out) and w.sign([0, 1], [b"x"])[0] == 1
def gone(net, how):
    """Holder 2 loses its record and refuses G1, or a point of it changes and the check of the move fails."""
    w = three(net); kid = w.kid
    if how == "lost": del w.x[2].keys[kid]
    else: w.x[2].keys[kid]["s"] = (w.x[2].keys[kid]["s"] + 1) % Q
    return not w.refresh() and not w.refresh() and all(set(x.keys) == {kid} for x in w.x[:2])
def layers(net):
    """Two honest signers got two tops. The helper is read before the refresh and one signer after it."""
    w = three(net); g = w.batch([0, 1], w.fresh(1)); kid, su, x, J = w.kid, w.su, w.info[g]["atts"][0]["blocks"][0], w.info[g]["J"][0]
    top = np.bitwise_xor.reduce([w.x[j].start(g=g, k=0) for j in (0, 1)]); told = {0: top, 1: top ^ 1}
    [w.x[j].reply(g=g, k=0, value=told[j]) for j in (0, 1)]; sent, helper = {j: w.x[j].go(g=g, k=0) for j in (0, 1)}, w.x[2].read()
    w.refresh(); key, got = w.x[0].read()["layers"].get((kid, su, 1)), {}
    if key is None: return False
    for j in (0, 1):
        c = sample_in_ball(challenge(message_rep(w.pk, b"approved"), (told[j] + (J >> (R - 4))) % 16))
        pad = draw(Q, (K, 256), key, kid, H(H("view", g, 0, b"approved"), told[j]), ("block", x), Q, [0, 1]) * (1 - 2 * j)
        got[j] = c, read({j: (sent[j] - pad) % Q * inv(weight(j, [0, 1])) % Q, 2: (helper["items"][x]["pts"] - 16 * times(c, helper["keys"][kid]["s"][L:])) % Q})
    hat = quotient((got[0][1] - got[1][1]) * inv(16) % Q, got[1][0] - got[0][0])
    return hat is not None and bool((centre(intt(hat)) == net.s2).all())
def waiting(net, how):
    """Attempts wait for a word after false replies. One signer is read before the refresh and the other after it.
    own: masks from an own key and a guess of the fresh bytes. seen: the same with the true bytes. sealed: the private seed reads no such bytes."""
    w = three(net, **(dict(sealed=True) if how == "sealed" else {})); g = w.batch([0, 1], w.fresh(6)); vs = [w.attempt(g, k, lie=passing, stop=lambda at, v: at == "check") for k in w.info[g]["ready"]]
    truth, early = ({k: a["m"] for (_, k), a in w.x[j].read()["atts"].items()} for j in (0, 1)); w.refresh(); late = w.x[0].read()
    own, rid = late["left"].get("own", late["keys"][w.kid]["own"]), w.info[g]["rid"]; coins = lambda k: dict(own=bytes(48), sealed=b"").get(how) if how != "seen" else net.source[0, rid, k]
    got = {k: a["m"] for (_, k), a in late["atts"].items()} if how == "atts" else {k: draw(9, (L + K, 256), H("masks", coins(k), own, 0, rid, k))[:L] - 4 for k in early}
    return any(v["k"] in got and v["k"] in early and (got[v["k"]] == truth[v["k"]]).all() and w.refused(v) for v in vs)
def carried(net):
    """A part from the old period opens in the new one."""
    w = three(net); w.close(w.batch([0, 1], w.fresh(1))); x = w.pool([0, 1])["nonce", (3,)][0]; helper = w.x[2].read()["items"][x]["pts"]
    w.refresh(); w.x[1].corrupt = True; w.approve([0, 1], b"later"); late = w.x[1].read()["items"]
    for v in each(w, x in late and again(w, [x], 3), lie=passing, stop=lambda at, v: at == "check"):
        return w.s1_is([3], quotient((v["true"][x] - read({2: helper, 1: late[x]["pts"]})) * inv(8) % Q, v["c"]))


def on(play, *a, n=2, **how): return [lambda net: play(net, *a, **dict(how))] * n
TABLE = (("T signers", "E1, a set has T signers: a signature on one honest approval where two are asked", on(under_T)),
         ("five parts", "F2, five parts: a polynomial of s1 from 25 attempts", on(bare, "four")),
         ("place of a carried part", "F3, a carried part at its own polynomial: the same from 49", on(bare, "twice")),
         ("fail drops parts", "F6, a failed batch drops carried parts: the same, from a spoil", on(spoiled)),
         ("bits stay with a part", "F8, a part keeps its bits: a batch that carries a freed part fails", on(stalled)),
         ("spent at the opening", "F7, a part is spent when it opens: a polynomial of s1 from two attempts", on(opened_twice)),
         ("the next part is formed", "F7, the order of parts: eleven sums on two spent parts that did not open", on(crossed)),
         ("T2 on each part", "F8, (T2) on each part: a false release", on(failing_part)),
         ("Check after all parts", "F9, Check after all parts: eleven sums on a spent part that did not open", on(shut_out)),
         ("Check after all parts, Check spends all items", "F9, the same with the marks of (I3): a polynomial of s1 from 52 attempts", on(early)),
         ("the number rises", "G1, a higher number: a refresh passes and ends no record", on(same_number)),
         ("new KEM key", "G1, a new ML-KEM key: s1, on the old set-up, which then passes G2", on(old_keys, "none")),
         ("new KEM key, a key keeps its number", "G1, the same from the old ML-KEM secrets, if the old key is filed under the new number", on(old_kem, "all")),
         ("run on the new key", "G2, a run on the new key: s1, on the old set-up, the old run or the set-up of an earlier try, from the points at a helper", sum((on(old_keys, x, n=1) for x in ("none", "seeds", "stale")), [])),
         ("run on the new key", "G2, the same on the old ML-KEM keys, if run and set-up stand before the read and G1", on(old_keys, "ahead")),
         ("run on the new key", "G2, the same on the old ML-KEM keys: batches stop at G8", on(stopped)),
         ("run on the new key, a setup in use goes", "G2, the same, if G8 spares the set-up of the new record: s1", on(old_kem)),
         ("number of a later setup", "G2, a later set-up under the number of its record: s2, with the new set-up or a third one on its run under the old name", on(shared, "new", n=1) + on(shared, "third", n=1)),
         ("number of a later setup", "G2, the same: s1, with the old set-up under the new name, from the points at a helper", on(later)),
         ("secrets of a run go", "G2, the secrets of its encapsulations go: s1", on(moved, "coins")),
         ("keys of the move", "G3, keys of its own: s1, on the keys for the new name", on(moved, "new")), ("keys of the move", "G3, the same on the old keys", on(moved, "old")),
         ("new key on residues", "G4, a new tag key on residues: a false release, on false values", on(known_tags, "values")),
         ("new key on the top", "G4, a new tag key on the top: a false release, on a false top", on(known_tags, "top")),
         ("new name", "G5, a new name: eleven sums on the key from one attempt", on(one_name)), ("new name", "G5, the same: s1 from 120 attempts", on(many_names, n=1)),
         ("reports of all", "G7, reports of all holders: no two honest holders keep one record", on(lost, "alone")), ("new link keys", "G1, new keys of links: the same", on(lost, "forged")),
         ("other tries go", "G8, all with a lower number goes: s1, from the record of a try that was given up", on(given_up, "record")),
         ("other tries go", "G8, the same from an earlier ML-KEM key", on(two_keys)), ("other tries go, keys of the move go", "G8, the same from its seeds, if the keys of a move stay too", on(given_up, "seeds")),
         ("only lower numbers go", "G8, nothing with a higher number goes: no two honest holders keep one record", on(split)),
         ("keys of the move go", "G3, the keys of the move go with the try: s1", on(moved, "own", n=1) + on(moved, "stored", n=1)), ("a try ends with its old record", "G8, a try ends with its old record: s1", on(moved, "failed")),
         ("old points go", "G8, old points go: s1", on(stays, "s")), ("old tag keys go", "G8, old tag keys go: s1", on(stays, "sig")),
         ("seeds go", "G8, seeds go: s1", on(stays, "seeds")), ("pair keys go", "G8, pair keys go: s1", on(stays, "pairs")),
         ("layer keys go", "G8, layer keys go: s2", on(layers)), ("KEM secret goes", "G8, the ML-KEM secret goes: s1", on(stays, "dk")),
         ("attempts go", "G8, attempts go: the masks of a refused attempt", on(waiting, "atts")),
         ("own key goes", "G8, the own key goes: the same, if the fresh bytes are seen", on(waiting, "seen")), ("own key goes", "G8, the same on the private seed of the sealed form with no late bytes", on(waiting, "sealed")),
         ("items go", "G8, items go: s1, from the points at a helper", on(helper)),
         ("items go, new name, setup of a carried item", "G8, items go, with G5 and the set-up in A9: a polynomial of s1, from a carried part", on(carried)))
IDLE = (("form from the profile", "F1, the form from the profile", on(opened_twice, form="whole")),
        ("replies to parts in the digest", "F8, replies in the digest", on(split_part)),
        ("Check spends all items", "F9, the marks of (I3), alone", on(early, n=1)),
        ("run on the new key", "G2, a run on the new key, alone, on the old ML-KEM keys, against s1, with reads before this run", on(old_kem, n=1)), ("a setup in use goes", "G8, the set-up of the new record goes if its number is lower, alone", on(old_kem, n=1)),
        ("own key goes", "G8, the own key goes, with fresh bytes that nobody sees", on(waiting, "own")))


def honest(p, S, count, moves=0):
    def run(net):
        w, out = World(net, p), []
        for e in range(moves + 1):
            if e and not w.refresh(): return False
            out.append(w.sign(S, [b"m%d.%d" % (e, i) for i in range(count)]))
        done, tries, old = np.sum(out, 0)
        print("%d of %d, f = %d, %d preparers, %d stages, %s, %d refreshes: %d of %d messages signed in %d attempts, %d on a carried nonce item; refusals: %s"
              % (p["T"], p["N"], p["f"], p["M"], p["stages"], p["form"], moves, done, count * (moves + 1), tries, old, sorted({r for _, _, r in net.refused})))
        return done == count * (moves + 1) and not net.refused
    return run
HONEST = (honest(profile(3, 1, 2, 3, 3), [0, 2], 12), honest(profile(5, 2, 3, 5, 6), [1, 2, 4], 12), honest(profile(5, 1, 3, 4, 1), [0, 3, 4], 8), honest(profile(5, 2, 4, 5, 3, "whole"), [0, 1, 2, 3], 8),
          honest(profile(7, 2, 5, 6, 3), [0, 1, 3, 5, 6], 6), honest(profile(3, 1, 2, 3, 3), [0, 1], 4, 2), honest(profile(5, 2, 3, 5, 3, "whole"), [2, 3, 4], 4, 1))

if __name__ == "__main__":
    a, bad = np.random.default_rng(0).integers(0, Q, (2, 256)), []
    assert (ntt(a) == _fips204.ntt(a)).all() and (intt(a) == _fips204.intt(a)).all()
    def check(text, ok): print("ok   " if ok else "FAIL ", text, flush=True); bad.extend([text] * (not ok))
    controls(check, TABLE, IDLE, HONEST, Engine)
    check("under all rules one read between G1 and G7 stops all signing and all refreshes: 2 of 2", all(frozen(Engine(i)) for i in range(2)))
    check("under all rules a report that is held back keeps the old record in use: 2 of 2", all(held_back(Engine(i)) for i in range(2)))
    check("under all rules a holder that has lost or spoiled its record stops all refreshes: 4 of 4", all(gone(Engine(i), how) for i in range(2) for how in ("lost", "spoiled")))
    print("%d plays in %d rows that work, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len(IDLE)))
    sys.exit(bool(bad))
