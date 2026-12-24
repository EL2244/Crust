"""The coordinator for sets_frazil_inputs.py. It holds what was sent, the profile and the public key. Plays change what it tells."""
from collections import Counter, defaultdict

from _sets_frazil_sign import *

TALLY = Counter()


def unser(data, shape, C):
    out, at = [], 0
    for n in shape:
        size = 8 * n or C.l // 8
        out.append(np.frombuffer(data[at:at + size], np.int64) if n else int.from_bytes(data[at:at + size], "little"))
        at += size
    return out


class Desk:
    def __init__(c, W): c.W, c.C, c.held, c.turn, c.eu, c.named, c.bound = W, W.p[W.all[-1]].C, {}, {}, None, set(), 0

    def batch(c, attempts, kits=None, coins=4, audit=()):
        """Salts, Join, e_u, the check and Commit. Gives the names of attempts, kits and coins, or None."""
        W, C = c.W, c.C
        counts, turn = [attempts, (2 * attempts if kits is None else kits) * (C.form == 3), coins], int(W.rng.integers(C.N)) * (C.form == 2)
        salts = {j: p.salt(kid=W.kid) for j, p in W.p.items()}
        rids = {p.join(counts=counts, turn=turn, salts=salts) for p in W.p.values()}
        if len(rids) > 1 or None in rids:
            return None
        rid = rids.pop()
        got = [x for x in (p.open_u(rid=rid) for p in W.p.values()) if x]
        c.eu = {x: (sum(m[x].astype(object) for m in got) % (2 ** C.n if x[0] == "u" else P)).astype(np.int64) for x in got[0]}
        c.eu = {x: getattr(c, "shift", lambda x, v: v)(x, v) for x, v in c.eu.items()}
        [p.take_u(rid=rid, reply=c.eu) for p in W.p.values()]
        g = W.verdict(rid)
        if g is None:
            return None
        names = [[(g, kind, a) for a in range(n)] for kind, n in zip(("attempt", "kit", "coin"), counts)]
        c.turn.update({x: (rid, turn) for x in sum(names, [])})
        if C.robust:
            names[0] = c.audit(g, names[0], [names[0][a] for a in audit])
            return names if names[0] is not None else None
        return names if all([c.add(a, {j: p.commit(attempt=a) for j, p in W.p.items()}) for a in names[0]]) else None

    def add(c, a, sent, bend=lambda w: w):
        W, C, rows = c.W, c.C, defaultdict(int)
        tot = lambda part: sum(np.maximum(m[part], 0) for m in sent.values() if m)
        e, J = tot("x1") % Q, tot("x2") % 2 ** C.r
        [rows.update({x: rows[x] ^ v}) for m in sent.values() if m for x, v in m.get("rows", {}).items()]
        c.held[a] = dict(e=e, w=getattr(c, "bend", bend)(C.rd((Q * (2 * J + C.T2) + 2 ** C.r >> C.r + 1) + W.pub.mul(e))), sent=sent, rows=rows)
        return all([p.take(attempt=a, w=c.held[a]["w"]) for p in W.p.values()])

    def audit(c, g, names, K):
        """An honest coordinator: roots, Commit, (A1), (A2), accounts and names. Gives the attempts that it may list, or None after a name."""
        W, C, any_ = c.W, c.C, c.W.p[c.W.all[-1]]
        roots, got = {j: p.root(g=g) for j, p in W.p.items()}, {j: p.reveal(g=g, audit=K) for j, p in W.p.items()}
        for x in K:
            v, slot, team = W.rng.bytes(32), C.slots[x[2] % len(C.slots)], any_.panels(x[2])[1][2]
            pts, (rows, group, om) = {j: p.sums(attempt=x, v=v) for j, p in W.p.items()}, sums(C, W.net, v, x)
            a, b = W.all[:2]
            fit = all((sum(gmul(pts[i][t], lag(i, (a, b), C.R, j), C.n) for i in (a, b)) % 2 ** C.n == pts[j][t]).all() for t in (0, 1) for j in W.all[2:])
            fit &= all((sum(pts[i][2] * lag(i, (a, b), Q, j) for i in (a, b)) % Q == pts[j][2]).all() for j in W.all[2:])
            if not fit:
                c.named |= {j for j in W.all if not W.account(x, v, j, pts[j])}
                return None
            for j in team:
                cl = got[j][x][1]
                good = all(array(y, (C.size[p],), 2 ** C.n) for (p, _), y in cl["centres"].items()) and array(cl["mu"], (C.size[0],), Q) and (on_mu(C, cl["mu"], group, om) == pts[j][2]).all()
                for p, _, P_ in any_.panels(x[2]):
                    if j in P_ and good:
                        own = gmul(pts[j][p] * C.k[p] % 2 ** C.n, lag(j, P_, C.R, slot), C.n)[:, 0]
                        y = cl["centres"][p, 0] << C.half * p
                        good = ((rows[p] @ (y & 511) + (rows[p] @ (y >> 9) % 2 ** C.n << 9)) % 2 ** C.n == own).all()
                val = Seeds(W.seeds, None, C)      # the sum on keys is ideal
                lab = (c.turn[x][0], "attempt", x[2])
                good = good and cl["eta"] == val.elt(lab, "eta", j, (j,)) and all(k == val.elt(lab, "term", 32 * min(l, j) + max(l, j), (l, j)) for l, k in cl["keys"].items())
                c.named |= set() if good else {j}
        for j in W.all:
            sent = lambda x: got[j][x][1] if x not in K or got[j][x][1] is None else replay(C, W.pub, any_.panels(x[2]), x, j, got[j][x][1])
            c.named |= set() if j in c.named or roots[j] == flow(C.D, "root", g, j, [flow(C.D, "leaf", x, j, got[j][x][0], sent(x)) for x in names]) else {j}
        TALLY["audits"] += len(K)
        rest = [x for x in names if x not in K]
        return None if c.named or not all([c.add(x, {j: got[j][x][1] for j in W.all}) for x in rest]) else rest

    def start(c, msg, coin, pos, S, ctx=b""):
        W, C = c.W, c.C
        got = None not in [W.p[j].approve(ctx=ctx, msg=msg) for j in S] and [W.p[j].start(S=S, coin=coin, pos=pos) for j in S]
        if not got or None in got:
            return None
        mu, kappa = W.pub.mu(ctx, msg), [ksum(x) for x in zip(*got)]
        d = flow(C.D, "list", W.kid, S, mu, coin, [(flow(C.D, "attempt", a, c.held[a]["w"]), k) for a, k in pos])
        return dict(S=S, msg=msg, ctx=ctx, mu=mu, coin=coin, pos=pos, kappa=kappa, next=kappa, d1=d, d=d, at=0, rounds=1, D={}, bodies={}, opened={}, keys={}, z={}, core={}, v={})

    def pick(c, R, i, kappa=None): return c.W.pub.pick(c.C, R["mu"], c.held[R["pos"][i][0]]["w"], kappa or R["kappa"], R["d1"], i)

    def step(c, R, count, reply=None):
        W, C, reply = c.W, c.C, R["next"] if reply is None else reply
        R["kappa"] = reply if R["rounds"] == 1 else R["kappa"]
        got = {j: W.p[j].more(coin=R["coin"], reply=reply, count=count) for j in R["S"]}
        if None in got.values():
            return False
        new, ms = list(range(R["at"], R["at"] + count)), list(got.values())
        R["d"], R["at"], R["rounds"] = flow(C.D, "step", R["d"], reply, count, [(c.pick(R, i)[2], c.pick(R, i)[5]) for i in new]), R["at"] + count, R["rounds"] + 1
        if "xi" in ms[0]:
            R["ch"] = {l: flow(C.D, "chain", R["d1"], l, ksum(m["xi"][l] for m in ms)) for l in R["S"]}
        keep, now = {g: [sum(x) % P for x in zip(*(m["xp"][g] for m in ms))] for g in ms[0].get("xp", ())}, list(ms[0].get("body", ()))
        R["bodies"].update({i: dict(d=R["d"], of={j: m["body"][i] for j, m in got.items()}, more=keep if i == now[0] else {}) for i in now})
        R["D"].update({i: sum(m["mask"][n] for m in ms) % P for n, i in enumerate(new) if C.form == 3})
        R["next"] = [R["D"][i] for i in new] if C.form == 3 else []
        return True

    def garblers(c, a): return c.C.arc_of(c.turn[a][1] + a[2] * (c.C.f + 1), c.C.f + 1)

    def response(c, R, i, keys):
        C, a = c.C, R["pos"][i][0]
        pts = {j: unpoints(xor(z, flow(len(z), "lock", R["bodies"][i]["d"], i, j, keys[j]))) for j, (_, z) in R["opened"][i].items()}
        if any((p >= Q).any() for p in pts.values()):
            return None
        out, n = np.zeros(len(next(iter(pts.values()))) * len(C.lanes), np.int64), len(C.lanes)
        for t, at in enumerate(C.lanes):
            out[t::n] = sum(lag(j, tuple(pts), Q, at) * p % Q for j, p in pts.items()) % Q
        R["core"][i] = out[:C.size[0]]
        z = centre(R["core"][i] + c.held[a]["e"] + c.pick(R, i)[0], Q)
        over = forms(c.W.net, "bound on a response") & (abs(z).max() >= (4 * C.S.G1 if forms(c.W.net, "size of the bound") else 2 ** 21))
        c.bound += bool(over)      # for the judge: how often the bound decides
        return None if over else z

    def open(c, R, i):
        """Opens position i: 1 with the response, 0 with the reject keys in the chains, or None."""
        C, a, b = c.C, R["pos"][i][0], R["bodies"][i]
        Gs = c.garblers(a)
        R["ch"].update({g: flow(C.D, "keeper", R["ch"][g], x) for g, x in b["more"].items()})
        shape = [0] * len(R["S"]) if C.form == 3 else [1] + [C.count(p) for _ in Gs for p in C.primes]
        end, data = sum(8 * n or C.l // 8 for n in shape), {j: xor(x, flow(len(x), "body", b["d"], i, R["ch"][j])) for j, x in b["of"].items()}
        R["opened"][i] = got = {j: (unser(x[:end], shape, C), x[end:]) for j, x in data.items()}
        if C.form == 3:
            both = [dict(zip(R["S"], (ksum(x) for x in zip(*(t for t, _ in got.values())))))] * 2
        elif any((x < 0).any() or (x >= C.m0).any() for t, _ in got.values() for x in t):
            return None
        else:
            tot, sent = [sum(x) for x in zip(*(t for t, _ in got.values()))], c.held[a]["sent"]
            v = R["v"][i] = int(tot[0][0]) % C.m0
            d, ks = C.walk(v), {}
            for u, g in enumerate(Gs):
                last = sum(sent[g]["first"][t][v % p] - cover(C, a, g, t, v % p, tot[1 + 5 * u + t] % p) for t, p in enumerate(C.primes)) % C.last
                ks[g] = xor(sent[g]["last"][d], flow(C.b, "end", a, g, d, ints(last)))
            seeds = {g: c.held[a]["rows"][C.arc(d), g] ^ ksum(row_cover(c.W.net, C, a, h, C.arc(d), g, k) for h, k in ks.items()) for g in Gs}
            rho = lambda g, l, b: seeds[g] if g == l else xor(sent[g]["bundles"][b][l], flow(C.b, "bundle", a, g, l, b, seeds[g]))
            both = [{l: flow(64, "key", a, l, b, [rho(g, l, b) for g in Gs]) for l in C.all} for b in (0, 1)]
        z = R["z"][i] = c.response(R, i, both[1])
        R["keys"][i], R["ch"] = both[z is not None], {j: flow(C.D, "reject", x, both[0][j]) for j, x in R["ch"].items()}
        return int(z is not None)

    def finish(c, R, i):
        """The signature if Verify of the set accepts."""
        S, z, (_, w1, ct, ch, _, _) = c.C.S, R["z"][i], c.pick(R, i)
        h = S.high_bits((c.W.pub.mul(z) - times_q(ch, c.W.pub.t1 << 13)) % Q) != w1
        if h.sum() > S.OMEGA or abs(z).max() >= S.G1 - S.BETA:
            return None
        sig = S.sig_encode(ct, z, h.reshape(-1, 256))
        return sig if c.W.pub.verify(R["ctx"], R["msg"], sig) else False

    def miss(c, R, i):
        """For the judge: the opened number less the log-ratio of this nonce, in nats on the circle."""
        W, C, (a, k) = c.W, c.C, R["pos"][i]
        lab = (c.turn[k or a][0], "kit", (k or a)[2])
        mask = int(Seeds(W.seeds, None, C).vec(lab, "mask", 1, C.m0)[0]) + (C.m0 * W.made[lab[0]][1]["kit", lab[2]]["eo"] + 2 ** (RING - 1) >> RING)
        D = R["D"][i] if C.form == 3 else R["v"][i]
        return (((D - mask) % C.m0 / C.m0 + C.theta(W.truth[c.turn[a][0], "attempt", a[2]], times(c.pick(R, i)[3], W.s)) / C.L + .5) % 1 - .5) * C.L

    def sign(c, msg, stock, S, ctx=b"", width=2, log=None, first=None):
        """Lists until a signature stands or the stock ends. stock holds attempts, kits and coins."""
        C = c.C
        while stock[0] and stock[2] and (C.form == 2 or stock[1]):
            n = min(len(stock[0]), 6, len(stock[1]) if C.form == 3 else 6)
            pos, coin = [(stock[0].pop(0), stock[1].pop(0) if C.form == 3 else None) for _ in range(n)], stock[2].pop(0)
            R, at = c.start(msg, coin, pos, S, ctx), 0
            if not R or not c.step(R, min(width, n), first and first(R)):
                return None
            while at < n:
                if at not in R["bodies"] and not c.step(R, min(width, n - R["at"])):
                    return None
                got = c.open(R, at)
                if got is None:
                    return None
                log is None or log.append((R, at, got, c.miss(R, at)))
                if got:
                    [c.W.p[j].show(coin=coin, at=at, key=R["keys"][at][j]) for j in S]
                    stock[0][:0] = [a for a, _ in pos[at + 1:]]
                    stock[1][:0] = [k for i, (_, k) in enumerate(pos) if k and i >= R["at"]]
                    sig = c.finish(R, at)
                    TALLY["refused"] += sig is False
                    if sig:
                        return sig
                    break
                at += 1
            else:
                [c.W.p[j].close(coin=coin) for j in S]
        return None
