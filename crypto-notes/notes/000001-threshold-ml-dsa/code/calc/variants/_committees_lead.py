"""The dealer, the coordinator and the judge of committees_inputs.py. A play changes messages by hooks, and the judge reads all secrets."""
from _committees_check import clear
from _committees_parties import *
from committees_toy import forges, matrix


@cache
def deal(name, N, T=2, suite=SUITE, good=True):
    """An ideal key generation: description, recovery data and all seeds."""
    dsc, sets = dict(suite=suite, T=T, N=N, name=name), list(combinations(range(1, N + 1), T - 1))
    for run in range(999):
        seeds = {U: H("dealt", name, run, U) for U in sets}
        x = lambda S, m: 3 * draw_piece(seeds[m,]) + sum(draw_piece(seeds[u,]) for u in range(1, N + 1) if u not in S)
        if T != 2 or N not in ROWS or all(passes(x(S, m).tobytes(), ROWS[N][0]) for S in combinations(range(1, N + 1), 3) for m in S) == good:
            break
    rho, key = H("rho", name), sum(draw_piece(y) for y in seeds.values())
    data = dict(public=dict(rho=rho, t=((ml.mat_vec(ml.expand_a(PS, rho), key[:1280], ml.ZETAS) + key[1280:]) % Q).tobytes(), ids={U: H("id", suite, y) for U, y in seeds.items()}), boxes={})
    for i in range(1, N + 1):
        secret = b"".join(y for U, y in seeds.items() if i not in U)
        mac = H("mac", H("seed", i), H("group", dsc, data["public"]), i, secret)
        data["boxes"][i] = (xor(secret, flow(len(secret), "box", H("seed", i), mac)), mac)
    return dsc, data, seeds


class World:
    def __init__(w, net, C=1, N=5, **kind):
        w.net, w.C, w.N, net.log = net, C, N, []
        net.tell(ZERO, bytes(48))
        w.p = {i: Signer(net, i, i == C) for i in range(1, N + 1)}
        dsc, data, w.seeds = deal("key", N, **kind)
        w.loaded = all([p.recover(dsc=dsc, data=data) for p in w.p.values()])
        w.gid, w.pub = H("group", dsc, data["public"]), public(data["public"]["rho"], data["public"]["t"])

    def allow(w, S, msg, ctx=b"", gid=None, who=None):
        for i in who or w.p:
            w.p[i].app.add((gid or w.gid, S, ctx, msg))

    def extra(w, i):
        """A second process of the cheater, at the last place and under the number i."""
        x = Signer(w.net, i, True)
        x.keys, x.place = copy.deepcopy(w.p[w.C].keys), 2
        if i > w.N:
            x.keys[w.gid]["kappa"] = {i: ZERO}
        return x

    def truth(w, t):
        """E, the masks, the streams and the value of each wire for a pool on the first key."""
        S, J = t["S"], t["J"]
        k = {g: w.net.F(H("pair", sorted((S[g], S[(g + 1) % 3])), [x for U, x in w.seeds.items() if S[g] not in U and S[(g + 1) % 3] not in U]), "pool", t["pid"]) for g in range(3)}
        val = [dict(zip(CIRCUIT.rand, words(flow((J + 7) // 8 * len(CIRCUIT.rand), "stream", k[g], t["pid"], g, ("bit",)), J))) | {0: (1 << J) - 1 if g == 0 else 0} for g in range(3)]
        r = np.sum([numbers([val[g][base(x)] for x in CIRCUIT.masks], J) for g in range(3)], 0)
        value = clear(CIRCUIT, val, J)
        return numbers([value(x) for x in CIRCUIT.number], J), r, k, value

    def honest(w, what): return [x for x in w.net.log if x["what"] == what and not x["who"].corrupt]
    def hidden(w, x): return x["pool"]["S"][(x["g"] + 2) % 3] == w.C or w.C not in x["pool"]["S"]

    def unsound(w, pid):
        """An honest signer keeps a number that is not E plus the masks."""
        kept = [p.pools.get(pid) for p in w.p.values() if not p.corrupt and pid in p.pools]
        return any(t["e"][j] != (E + r) % 512 for t in kept if t["J"] for j, (E, r) in enumerate(zip(*w.truth(t)[:2])))

    def passed(w, x):
        t, (E, _, k, _) = x["pool"], w.truth(x["pool"])
        share = lambda m: 3 * draw_piece(w.seeds[m,]) + sum(draw_piece(w.seeds[u,]) for u in range(1, w.N + 1) if u not in t["S"])
        n = sum(count(w.pub.coins(k[g], t["toss"], x["j"]), x["c"], share(t["S"][(g + 2) % 3]), ROWS[w.N]) for g in range(3))
        return 0 <= x["j"] < t["J"] and 0 <= E[x["j"]] - n < ROWS[w.N][2]

    def rejected(w):
        """An honest half opens on an attempt that did not pass."""
        known = w.net.close()
        return any(all(y in known for y in x["seals"]) and not w.passed(x) for x in w.honest("half"))

    def twice(w):
        """One hidden nonce meets two challenges."""
        seen = {}
        return any(seen.setdefault((x["pool"]["k"][x["g"]], x["pool"]["toss"], x["j"]), x["ct"]) != x["ct"] for x in w.honest("count") if w.hidden(x))

    def naked(w):
        """A count on the hidden piece goes out under streams that the cheater knows."""
        return any(x["sent"] and w.hidden(x) and x["pool"]["k"][x["g"]] in w.net.close() for x in w.honest("count"))

    def early(w):
        """An honest sd shows before all honest signers have bound its session."""
        bound = w.honest("bound")
        return any(x["sd"] in w.net.close() and sum(y["ssid"] == x["ssid"] for y in bound) < 3 - (w.C in x["S"]) for x in bound)

    def forged(w, sig, msg, ctx=b""):
        return bool(sig) and ml.stock_verify(PS, w.pub.pk, ctx, msg, sig) and not any(a[0] == w.gid and a[2:] == (ctx, msg) for p in w.p.values() if not p.corrupt for a in p.app)

    def solved(w, seen, S):
        """Two responses of the hidden group on one nonce give its share, and a forgery follows."""
        (c, z), (d, y) = seen
        x = np.rint(np.linalg.solve(matrix(c - d).astype(float), ml.centred(3 * (z - y)).reshape(5, 256).T.astype(float)).T.ravel()).astype(np.int64)
        have = w.p[w.C].keys[w.gid]["piece"]
        return forges(w.pub, (x - sum(have[u,][:1280] for u in range(1, w.N + 1) if u not in S)) // 3 + sum(y[:1280] for y in have.values()))


class Steps:
    """Requests go to the honest places first. hooks[step](place, message) may change a message, or give None to withhold it."""

    def ask(o, name, form, at=None):
        out = {}
        o.out[name if at is None else at] = out
        for p in sorted(range(3), key=lambda p: o.who[p].corrupt):
            msg = o.hooks.get(name, lambda p, m: m)(p, form(p))
            out[p] = None if msg is None else o.w.net.show(getattr(o.who[p], name)(**msg))
        return all(x is not None for x in out.values())


class Pool(Steps):
    def __init__(o, w, S=(1, 2, 3), J=16, hooks=None, who=None, gid=None):
        o.w, o.S, o.J, o.hooks, o.out, o.gid = w, S, J, hooks or {}, {}, gid or w.gid
        o.who = who or [w.p[i] for i in S]
        o.c = next((p for p in range(3) if o.who[p].corrupt), 0)
        o.a, o.b = (o.c + 1) % 3, (o.c + 2) % 3

    def run(o, p): return o.out["toss"][p]["ct"]
    def state(o, p): return o.who[p].states[o.run(p)]
    def toss(o): return o.ask("toss", lambda p: dict(gid=o.gid, S=o.S, J=o.J))
    def open(o): return o.ask("open", lambda p: dict(run=o.run(p), ct=[x["ct"] for _, x in sorted(o.out["toss"].items())], ct2=[x["ct2"] for _, x in sorted(o.out["toss"].items())]))
    def derive(o): return o.ask("derive", lambda p: dict(run=o.run(p), r=[o.out["open"][l] for l in range(3)]), 0)
    def layer(o, m): return o.ask("layer", lambda p: dict(run=o.run(p), m=m, bits=o.out[m - 1][(p - 1) % 3]), m)
    def swap(o): return o.ask("swap", lambda p: dict(run=o.run(p), levels=o.out[LAST][(p - 1) % 3]["next"], digests=o.out[LAST][(p + 1) % 3]["prev"]))
    def show(o): return o.ask("show", lambda p: dict(run=o.run(p), prev=o.out["swap"][(p - 1) % 3]["next"], next=o.out["swap"][(p + 1) % 3]["prev"]))
    def keep(o): return o.ask("keep", lambda p: dict(run=o.run(p), bits=o.out["show"][(p + 1) % 3]["prev"], digest=o.out["show"][(p - 1) % 3]["next"], r2=[o.out["show"][l]["r2"] for l in range(3)]))

    def start(o):
        ok = o.toss() and o.open() and o.derive()
        o.pid = ok and o.state(o.a)["pid"]
        return ok

    def proofs(o): return o.start() and all(o.layer(m) for m in range(1, LAST + 1))
    def make(o): return o.proofs() and o.swap() and o.show() and o.keep()
    def e(o): return numbers([x ^ y ^ z for x, y, z in zip(*[words(o.out["show"][p]["prev"][0], o.J) for p in range(3)])], o.J)

    def resend(o, g, rnd, x, more=(), bare=False):
        """The cheater puts another message in the place of its own."""
        t = o.state(o.c)
        t["seen"][g] = [y for y in t["seen"][g] if y[:2] != (rnd, o.c)]
        return o.who[o.c].send(t, g, rnd, x, more, bare)


class Session(Steps):
    def __init__(o, pool, a, K, msg=b"m", ctx=b"", hooks=None):
        o.w, o.pool, o.who, o.name, o.msg, o.ctx, o.hooks, o.out = pool.w, pool, pool.who, dict(pid=pool.pid, a=a, K=K), msg, ctx, hooks or {}, {}
        o.at = range(a, a + K)

    def commit(o):
        ok = o.ask("commit", lambda p: o.name)
        o.total = ok and np.array([decode([o.out["commit"][p]["sw"][n] for p in range(3)]) % 1024 for n in range(len(o.at))]).reshape(-1, 1536)
        return ok

    def reveal(o): return o.ask("reveal", lambda p: o.name | dict(cm=[o.out["commit"][l]["cm"] for l in range(3)], total=o.total, ctx=o.ctx, msg=o.msg))
    def sd(o, p): return reduce(xor, [o.out["reveal"][p]["sd"]] + [o.out["reveal"][l]["gates"][p] for l in range(3) if l != p])
    def score(o): return o.ask("score", lambda p: o.name | dict(sd=[o.sd(l) for l in range(3)], tags={l: o.out["reveal"][l]["tags"][p] for l in range(3) if l != p}))
    def picks(o): return o.who[o.pool.a].states[tuple(o.name.values())]["picks"]      # public values, which a coordinator computes alike
    def listed(o, j): return [o.out["score"][g][j - o.at[0]] for g in range(3)]
    def good(o, e=None): return [j for j in o.picks() if ((o.pool.e() if e is None else e)[j] + sum(o.listed(j))) % 512 < ROWS[o.w.N][2]]
    def scored(o): return o.commit() and o.reveal() and o.score()

    def respond(o, calls):
        o.calls, o.kept, start = calls, dict(o.picks()), len(o.w.net.log)
        ok = o.ask("respond", lambda p: o.name | dict(calls=calls))
        o.lb = {(x["pool"]["p"], x["j"]): (x["lb"], x["c"]) for x in o.w.net.log[start:]}
        return ok

    def halves(o, n):
        j, sealed = o.calls[n][0], "seals" not in o.w.net.drop
        return [(o.out["respond"][p][n]["m"] - sealed * sum(mask(o.lb[p, j][0], p, l, o.out["respond"][l][n]["keys"][p]) for l in range(3) if l != p)) % Q for p in range(3)]

    def rest(o, n):
        """The challenge, and the response of the hidden group: the sum less what the cheater computes."""
        j, x, P = o.calls[n][0], o.who[o.pool.c], o.pool
        c = o.lb[P.c, j][1]
        return c, (decode(o.halves(n)) - sum(x.z(x.pools[P.pid], g, j, c) for g in (P.c, P.b))) % Q

    def sign(o):
        """An honest coordinator calls the first attempt that passes."""
        good = o.good() if o.scored() else []
        if good and o.respond([(good[0], *o.listed(good[0]))]):
            u, w1, ct, c = o.kept[good[0]]
            return st.combine(PS, o.w.pub.a, o.w.pub.t1, w1, ct, c, (decode(o.halves(0)) + u) % Q)
