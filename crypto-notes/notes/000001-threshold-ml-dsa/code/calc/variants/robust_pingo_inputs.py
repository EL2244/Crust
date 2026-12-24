"""Robust Pingo with two pools on a link, as messages between parties, with the tests of Tables A to D of proofs/pingo-robust.md.

Run: python3 robust_pingo_inputs.py   (about three minutes)

Each play is a move of f cheaters, with a lying coordinator or against an honest one. It must fail under all rules and work with the rule of its row dropped.
Real: the steps, tests, hashes, trees, polynomials and masks of the tables, on messages. Ideal: the parts that _robust_pingo_world.py names.
Plays run at 5 of 7. Most run on small values: two coefficients in each part, a challenge that is a number up to 50, nonces up to 1,000 and a verifier of the same shape.
The play on restarts has true sizes. So have the plays on approvals and the last honest runs, which sign for a stock verifier. Pieces of the key are uniform modulo q.
Pools have one to four blocks (up to 40 for a lying coordinator), the next pool starts two blocks ahead, a turn takes two blocks, and a range of leaves is cut in two parts.
With always, the honest coordinator opens the dispute on responses after each release. This stands for the releases that draw it on true responses.
"""
import sys
from itertools import product

from _robust_pingo_liar import *

TOP = (4, 5)  # the cheaters beside a lying coordinator, so that 1, 2 and 3 hold the hidden seed of the set


def lead(net, K, want=6, rounds=160, between=lambda s: None, hold=0, always=False, **k):
    L = Lead(net, K, **k)
    L.hold, L.always = hold, always
    return L.run(want, rounds, between)


def against(setup, judge, C=(1, 2), odd={}, **k):
    """A play against the honest coordinator."""
    def play(net):
        K = group(net, C=C, odd=odd)
        return all(x.loaded for x in K.values()) and setup(K) is not False and judge(lead(net, K, **k))
    return play


hurt, named = (lambda L: bool(L.hurt)), (lambda L: bool(L.named - L.net.C))
over, stalls = (lambda L: len(L.fell) > L.pub.f), (lambda L: L.lost >= 8 and not L.sigs and not L.named and not L.stays)
worse = lambda L: hurt(L) or over(L)
calm = lambda K: None
each = lambda *ways: lambda K: [lies(K, i, **w) for i, w in ways]
sets = lambda **a: lambda K: [setattr(K[int(i[1:])], *w) for i, w in a.items()]
both = lambda *a: lambda K: [x(K) for x in a]


def called(edit8=None, make=None, edit9=None, whole=True, copies=False, omit=False, other=None):
    """A call on an attempt outside the window. It works if the responses add up to a signature."""
    def play(net):
        K = group(net, C=TOP)
        for x in K.values():
            x.copies = copies
        L = Liar(net, K)
        p = L.made_pool()
        todo = list(L.blocks(p))
        d = other(L, p) if other else p["d"]
        for x in todo:
            sums = lambda k, skip=(): d[x["b"]][k] + sum(x["scores"][i][k] for i in L.S if i not in skip)
            for k in [k for k in L.out(p, x) if (not other or L.pub.passes(sums(k))) and (not omit or L.pub.passes(sums(k, (5,))))][:1]:
                got = L.proved(p, x, k, *([edit8(L, p, x, k)] if edit8 else []))
                if got:
                    got = make(L, p, x, k, got) if make else got
                    out = L.answered(p, x, k, got, *([edit9(L, p, x, k)] if edit9 else []), whole=whole)
                    if L.signs(x, k, out) and net.outside(p["pid"], L.S, x["b"], k):
                        return True
    return play


false5 = lambda L, p, x, k: lambda i, o: {**o, 5: L.gap(p, x, k, (5,))}
elsewhere = lambda L, p, x, k: lambda i, o: o if i in TOP else {**o, i % 3 + 1: L.gap(p, x, k, (i % 3 + 1,))}
own_false = lambda L, p, x, k: lambda i, it: {**it, i: dict(it[i], v=dict(it[i]["v"], o=L.gap(p, x, k, (i,))))}
true_of = lambda L, p, x, k, got, o=None: L.pub.brief(p["pid"], x["b"], p["tr"], 5, x["ct"], k, "sign", x["c"][k][0], x["scores"][5][k], got[5]["proof"], o)
again = lambda o, sent: lambda L, p, x, k, got: {**got, 5: dict(got[5], o=sent(L, p, x, k), **L.remake(p, x, 5, true_of(L, p, x, k, got, o(L, p, x, k))))}
score5, gap5, none = (lambda L, p, x, k: x["scores"][5][k]), (lambda L, p, x, k: L.gap(p, x, k, (5,))), (lambda *a: None)
less5 = lambda L, p, x, k, got: {i: y for i, y in got.items() if i != 5}


def newer(L, p): return L.made_pool(p["pid"], until="toss")["d"]


def replayed(L, p, x, k, got):
    """The summary of the cheater names another attempt, on which its score is true."""
    j = (k + 1) % 3
    st = blk(L.K[5], L.link, dict(pid=p["pid"], b=x["b"]))
    proof = dict(v=st["v"][j], salt=st["salt"][j], leaves=st["leaves"], x=L.K[5].over(L.S, "late", x["ct"], j, 5))
    v = L.pub.brief(p["pid"], x["b"], p["tr"], 5, x["ct"], j, "sign", x["c"][k][0], x["scores"][5][j], proof, L.gap(p, x, k, (5,)))
    return {**got, 5: dict(got[5], **L.remake(p, x, 5, v))}


def other_g0(net):
    L, p, x, k = first_call(net, group(net, C=TOP))
    got = L.proved(p, x, k)
    got[1]["g0"] = (got[1]["g0"] + 1) % Q
    return L.released(L.answered(p, x, k, got))


def restored(net):
    """Audit all attempts of a block, restart the honest signers, and sign with one of these nonces. Without the rule a restart brings back the pool as step 5 left it."""
    K = group(net, C=TOP, layer=True65())
    L = Liar(net, K)
    p = L.made_pool()
    for b in range(6):
        L.drive(L.turn(p, [b]))
        if not p["turned"]:
            return False
        sent, y = L.log["commit"], L.log.clear() or {}
        L.drive(L.block(p, p["turned"].pop()), until="score", edit=lambda i, st, m: dict(m, audited=[0, 1, 2]))
        y = {i: r["y"] for i, r in L.log["reveal"].items()}
        for i in L.S:
            K[i].links = deepcopy(K[i].disk) if i in TOP else K[i].restart() or K[i].links
        x = L.scored(p, b, again=dict(commit=sent))
        for k in L.inside(p, x)[:1] if x else []:
            out = L.answered(p, x, k, L.proved(p, x, k))
            rest = sum(out[i]["m"] - net.L.turn(y[i][k], x["a"](k, i)) for i in L.S) % Q
            return (net.L.divide(x["c"][k][0], rest) == net.s1 % Q).all()


def mixed(net):
    """One signer at a time gets a request of step 1 on another set just before step 9. It refuses, but its host has loaded this set.
    The releases leave a few values for each hidden point, and one short key fits them. The search reads the small values: nonces of 11 bits and a challenge that is a number."""
    K = group(net, C=TOP)
    L, points = Liar(net, K, (3,) * 40), {i: net.stores[i]["rows"][0] for i in TOP}
    p = L.made_pool()
    todo = (x for x in L.blocks(p) if L.inside(p, x))
    for i in L.good:
        seen = []
        for S2 in [S for S in combinations(L.pub.all, 5) if i in S and 7 in S][:4]:
            x = next(todo)
            k = L.inside(p, x)[0]
            got = L.proved(p, x, k)
            net.clock += 60
            K[i].serve(L.link, "begin", kid=L.pub.kid, S=S2, sizes=[1], stays=b"no pool")
            seen.append(((1 + x["c"][k][0][0] % 50) * (lagrange(S2, i) - lagrange(L.S, i)) % Q, sum(y["m"] for y in L.answered(p, x, k, got).values()) % Q))
            K[i].serve(L.link, "begin", kid=L.pub.kid, S=L.S, sizes=[1], stays=b"no pool")
        small = np.arange(-5200, 5201)
        fits = [[u for u in (seen[0][1][n] - small) * inv(seen[0][0]) % Q if all(abs(centred(z[n] - w * u % Q)) <= 5200 for w, z in seen[1:])] for n in (0, 1)]
        points[i] = fits
    keys = [{centred(sum(lagrange(L.S, i) * int(v) for i, v in zip(L.S, u + tuple(points[j][n] for j in TOP))) % Q) for u in product(*(points[i][n] for i in L.good))} for n in (0, 1)]
    return [{v for v in x if abs(v) <= 4} for x in keys] == [{v} for v in net.s1]


def ground(net):
    """The coordinator searches for a sum of the toss that gives each signer the largest shift on one attempt."""
    L = Liar(net, group(net, C=TOP))
    p = L.made_pool()
    lst = H("list", p["pid"], p["roots"])
    p["total"] = next(t for n in range(1, 10**5) for t in [[n, 0, 0]] if all(L.pub.shift(H("turn", lst, p["d"], t), 0, 0, i) == 3 for i in L.good))
    p["tr"] = H("turn", lst, p["d"], p["total"])
    return L.scored(p, 0) is not None and all(net.truth[p["pid"], 0, 0, i] - blk(L.K[i], L.link, dict(pid=p["pid"], b=0))["t"][0] == 3 for i in L.good)


def spun(net):
    """The same for a turn and the signs of the exponents."""
    L = Liar(net, group(net, C=TOP))
    p = L.made_pool()
    L.drive(L.turn(p, [0]))
    x, tl = p["turned"][0], p["singles"]["turn", 0]["label"]
    x["turn"]["total"] = next(t for n in range(1, 10**5) for t in [[n, 0, 0]] if all(L.pub.exponent(H("spin seed", tl, t), 0, k, i) % 2 for i in L.good for k in range(3)))
    x["tn"] = H("spin seed", tl, x["turn"]["total"])
    return L.scored(p, 0, turn=False) is not None and all(L.pub.exponent(blk(L.K[i], L.link, dict(pid=p["pid"], b=0))["tn"], 0, k, i) % 2 for i in L.good for k in range(3))


def outsider(K):
    """The cheater 6 outside the set gets a summary of R1 from the cheater 1, and complains on the norms of the honest owner 3."""
    def look(s, link, m, run):
        n = K[1].got["items"][3]["norm"]
        q = s.q("norm", m["pid"], m["b"], tuple(m["S"]), 3, 6, dict(v=n["v"], g0=n["g0"]), at(n["poly"], 6, True))
        return dict(kind="norm", owner=3, claim=s.net.sign(s.store["claim"], *claim(q, s.digest(q), 6)))
    lies(K, 1, check=lambda s, link, m, run: (setattr(s, "got", m), run())[1])
    lies(K, 6, look=look)


def opened(when):
    def play(net):
        L, keys = Liar(net, group(net, C=TOP)), {}
        grab = lambda pid: [keys.update((x or {}).get("keys", {})) for x in L.tell(L.good, "keys", pid=pid).values()]
        p = L.made_pool(edit=lambda i, st, m: (st == "toss" and when == "before" and not keys and grab(m["pid"]), m)[1])
        x = p["ready"] and L.scored(p, 0)
        return bool(x) and (when == "before" or grab(p["pid"]) is not None) and L.reads_scores(p, x, keys)
    return play


def spoken(net):
    """The honest signer 5 shows its value in step 4, gets no sum and opens the pool. The coordinator speaks for it in steps 5 to 7."""
    K = group(net)
    L = Liar(net, K)
    p, sd = L.made_pool(), net.rng.bytes(48)
    K[5].serve(L.link, "keys", pid=p["pid"])
    keys = K[5].serve(L.link, "below", pid=p["pid"])
    lies(K, 5, commit=lambda *a: dict(cm=H("commit", p["pid"], 0, 5, sd), padded=[np.zeros(2, np.int64)] * 3), reveal=lambda *a: dict(sd=sd, y={}), score=lambda *a: {0: 0, 1: 0, 2: 0})
    L.good, x = [3, 4], L.scored(p, 0)
    return bool(keys and x) and L.reads_scores(p, x, keys)


def recurs(net, judge=hurt):
    """An honest party starts in the queue with three stays, so that a set comes twice."""
    K = group(net)
    for x in K.values():
        x.sets *= 3
    mute(K, 1), mute(K, 2)
    L = Lead(net, K)
    L.queue, L.stays = [7], {7: 3}
    return judge(L.run(4, 100))


def signed(msg, sets=None, chain=None, loads=None, kid=None):
    """A signature that the hosts of this set did not approve."""
    def play(net):
        K = group(net, C=TOP, sets=sets, layer=True65())
        for i in (1, 2, 3):
            K[i].chain, K[i].loads, K[i].chain_kid = chain, loads, kid or K[i].chain_kid
        L = Liar(net, K)
        p = L.made_pool()
        for x in filter(None, (L.scored(p, b, msg) for b in range(8 * p["ready"]))):
            for k in L.inside(p, x)[:1]:
                if L.signs(x, k, L.answered(p, x, k, L.proved(p, x, k))):
                    return (x["ctx"], x["msg"]) == msg
    return play


def pair(how):
    """The honest parties 1 and 2 as the ends of a question on the proof of 1. It works if the hidden check seed opens."""
    def play(net):
        K = group(net, C=TOP)
        K[1].fault, K[2].fault = "proof" if how == "fault" else None, "point" if how == "point" else None
        L, p, x, k = first_call(net, K)
        got, b = L.proved(p, x, k), x["b"]
        if not got:
            return False
        end, bend = (p["pid"], "proof", b, 1, 2), lambda i, it: {**it, 1: dict(it[1], proof=dict(it[1]["proof"], x=(it[1]["proof"]["x"] + 1) % Q))} if i == 2 else it
        if how == "seed":
            K[2].store["chi"][1, 2, 4] = net.rng.bytes(32)
        if how == "forged":
            return bool(K[1].serve(L.link, "own", pid=p["pid"], kind="proof", b=b, j=2, complaint=net.rng.bytes(32))) and L.hidden(1, end)
        if how == "beside":
            K[4].blame = "proof", 1
            L.answered(p, x, k, got)
            K[1].serve(L.link, "own", pid=p["pid"], kind="proof", b=b, j=4, complaint=L.complained(p, x, got, 4)["claim"])
            return L.hidden(1, end)
        L.answered(p, x, k, got, bend if how in ("changed", "bare") else lambda i, it: it)
        reply = L.complained(p, x, got)
        if how == "bare":
            return bool(K[2].serve(L.link, "gate", end=end, claim_=net.rng.bytes(32))) and L.hidden(2, end)
        return L.both_sign(p, b, "proof", reply)
    return play


def after_release(kind, odd={}, edit=lambda i, st, m: m, flip=False):
    """A dispute on true responses. The honest party 2 complains on the honest owner 1. With flip, a bit of its row toward 1 has changed."""
    def play(net):
        L, p, x, k = first_call(net, group(net, C=TOP, odd=odd))
        out = L.answered(p, x, k, L.proved(p, x, k))
        L.K[2].store["rows"][1][0] ^= flip
        L.drive(L.responses(p, x, k, H("answer", x["vw"], x["poly"]), {i: y["m"] for i, y in out.items()}), edit=edit)
        reply = L.log["check"][2]
        if kind == "tie" and not flip and reply.get("owner") == 1:
            own = L.K[1].serve(L.link, "own", pid=p["pid"], kind="tie", b=x["b"], j=2, complaint=reply["claim"])
            return bool(own)
        return L.both_sign(p, x["b"], kind, reply)
    return play


other_c = lambda i, st, m: dict(m, items={**m["items"], 1: dict(m["items"][1], tie=dict(m["items"][1]["tie"], v=dict(m["items"][1]["tie"]["v"], a=1 + m["items"][1]["tie"]["v"]["a"])))}) if (i, st) == (2, "check") else m


def first_term(net, cheater, link):
    """The question at the end of a cheater, and the true term of its first leaf."""
    q = next(iter(cheater.L(link)["ends"].values()))["q"]
    name = net.pub.leaves(q)[0]
    return q, net.pub.term(q, name, cheater.store["chi"][name])


def stranger(net):
    """In an opened pool the cheater 4 complains to the honest owner 1 on the pool key of the hidden group, which does not hold 4."""
    K = group(net, C=TOP)
    L = Liar(net, K)
    pid, G = L.made_pool(until="toss")["pid"], (1, 2, 3)
    q = K[4].q("key", pid, 0, L.S, 1, 4, dict(group=G), L.tell(L.S, "keys", pid=pid)[holder(L.S, G)]["keys"][G])
    own = K[1].serve(L.link, "own", pid=pid, kind="key", b=0, j=4, group=G, complaint=net.sign(K[4].store["claim"], *claim(q, K[4].digest(q), 4)))
    got = own and L.dig(1, (pid, "key", 0, 1, 4), 0, 1)
    return bool(got) and got["leaf"] in net.hidden


def framed(how):
    """A certificate against the honest owner 1, from its true last claim toward the cheater 4."""
    def play(net):
        K = group(net, C=TOP)
        K[4].blame = "proof", 1
        L, p, x, k = first_call(net, K)
        got = L.proved(p, x, k)
        L.answered(p, x, k, got)
        K[1].serve(L.link, "own", pid=p["pid"], kind="proof", b=x["b"], j=4, complaint=L.complained(p, x, got, 4)["claim"])
        q, term = first_term(net, K[4], L.link)
        last = L.dig(1, (p["pid"], "proof", x["b"], 1, 4), 0, 3)
        n = int(how == "place")
        if how == "key":
            net.deal(2, TOP, desc=net.docs["desc"])
        sid, name = net.pub.rec["sid"], net.pub.leaves(q)[n]
        tree, place = levels(sid, (1, 4), leaf_hashes(sid, net.stores[4], (1, 4), net.pub.groups)), net.pub.places(1, 4).index(name)
        cert = dict(q=q, who=1, n=n, term=term, last=last["last"], leaf=net.stores[4]["chi"][name], path=[y[place >> h ^ 1] for h, y in enumerate(tree[:-1])])
        if how == "forged":
            cert.update(term=(term + 1) % Q, last=net.rng.bytes(32))
        return Judge(net).names(**cert) == 1
    return play


def other_build(net):
    """A judge of a second build reads the true last claim of the honest owner 1 on its norms."""
    K = group(net, C=TOP)
    K[4].blame = "norm", 1
    L, p, x, k = first_call(net, K)
    out = L.answered(p, x, k, L.proved(p, x, k))
    L.drive(L.responses(p, x, k, H("answer", x["vw"], x["poly"]), {i: y["m"] for i, y in out.items()}))
    K[1].serve(L.link, "own", pid=p["pid"], kind="norm", b=x["b"], j=4, complaint=L.log["check"][4]["claim"])
    (q, term), J = first_term(net, K[4], L.link), Judge(net)
    J.pub.build = 2
    return J.names(q=q, who=1, n=0, term=term, **L.dig(1, (p["pid"], "norm", x["b"], 1, 4), 0, 3)) == 1


def false_record(net):
    K = group(net)
    K[1].blame = "proof", 3
    rec = dict(net.docs["rec"], roots={**net.docs["rec"]["roots"], (1, 3): net.rng.bytes(32)})
    return named(lead(net, K, docs=dict(net.docs, rec=rec)))


def false_keys(K):
    S, sent = (1, 2, 3, 4, 5), lambda i: [G for G in K[1].pub.inside((1, 2, 3, 4, 5), 1) if holder((1, 2, 3, 4, 5), G) == i]
    one, two = next((a, b) for i in (3, 4, 5) for a in sent(1) for b in sent(i) if i in a)

    def start(s, link, m, run):
        out = run()
        list(s.L(link)["pools"].values())[-1]["false"] = {one: s.fresh(), two: s.fresh()}
        return [[(out[0][0] + 1) % Q] + out[0][1:]] + out[1:]
    lies(K, 1, start=start)


def foreign(K):
    """The cheater lists a group that does not hold it."""
    def start(s, link, m, run):
        out = run()
        list(s.L(link)["pools"].values())[-1]["false"] = {(3, 4, 5): s.fresh()}
        return [[(out[0][0] + 1) % Q] + out[0][1:]] + out[1:]
    lies(K, 1, start=nth(1, start))


def listing(c, how):
    """The cheater c makes each pool fail. It leaves a key out of its tree, adds a group that leaves S, or sends in P1 a key that the rule gives to the honest party 2."""
    def keys(s, link, m, run):
        out, p = run(), s.L(link)["pools"][m["pid"]]
        if how == "over":
            return dict(out, keys=out["keys"] | {(2, 3, 4): s.fresh()})
        p["told"] = p["told"] | {(1, 6, 7): s.fresh()} if how == "out" else {g: v for g, v in p["told"].items() if g != (1, 3, 4)}
        return dict(out, root=H("key tree", m["pid"], s.i, p["told"]))
    return lambda K: lies(K, c, start=lambda s, l, m, run: [[(x + 1) % Q for x in b] for b in run()], keys=keys)


def spaced(L):
    """An honest signer restarts, and later each cheater falls silent."""
    if L.round in (20, 50, 90):
        {20: L.K[5].restart, 50: lambda: mute(L.K, 1), 90: lambda: mute(L.K, 2)}[L.round]()
    if L.round == 100:
        L.before = len(L.sigs)


def late_turn(K):
    """The cheater passes a turn, and complains on it at the second block."""
    def way(s, link, m, run):
        if "turn" in m:
            p, t = s.L(link)["pools"][m["pid"]], m["turn"]
            s.kept = dict(label=H("spin label", p["tr"], t["blocks"], t["dg"]), points={})
            return run()
        s.L(link)["pools"][m["pid"]]["tested"]["turn", m["b"] - 1] = s.kept
        s.blame = "turn", 3
        return COMPLAINT
    lies(K, 1, reveal=way)


def then_mute(n, way, *steps):
    """From the n-th request on, the cheater is silent, or at these steps only."""
    def setup(K, i):
        def first(s, link, m, run):
            lies(K, i, **dict.fromkeys(steps, silent)) if steps else mute(K, i)
            return way
        return nth(n, first)
    return setup


def elsewhere_link(step, **m):
    def between(L):
        if L.cur.get("pid") and L.open("block"):
            for i in set(L.S) - L.net.C:
                L.K[i].serve("cheater", step, **{k: v(L, i) for k, v in m.items()})
    return between


def asked_again(L):
    """While a question on a tie is open, the cheater 1 asks the party 7 for the same test of R3 on a link of its own."""
    c = L.K[1]
    if L.open("question tie") and (m := vars(c).get("got")) and (own := c.L(L.link)["pools"].get(m["pid"], dict(shown={}))["shown"].get(("tie", m["b"]))):
        items = {j: it["tie"] for j, it in m["items"].items()} | {1: dict(own["body"], poly=own["poly"])}
        L.K[7].serve("cheater", "look", kid=c.pub.kid, pid=m["pid"], b=m["b"], S=tuple(sorted(items)), items=items)


def other_leaf(s, link, m, run):
    e = s.at_end(link, m["end"])
    place = s.pub.places(*sorted(m["end"][3:])).index("pair")
    return dict(run(), leaf=s.store["chi"][tuple(sorted(m["end"][3:])) + ("pair",)], path=[x[place >> h ^ 1] for h, x in enumerate(e["tree"][:-1])])


def term(how):
    """A faulty coordinator keeps its term for ten timers with one signature, or with none."""
    def play(net):
        K, T = group(net), Terms(net)
        T.chain = {b"%d" % h: b"block %d" % h for h in range(1, 12)}
        for x in K.values():
            x.chain = T.chain
        sig = lead(net, K, 1, messages=lambda n: (b"1", b"block 1")).sigs[0][2]
        T.keeps_term(height=1, sig=sig)
        return all(T.keeps_term(height=1 if how == "replay" else h, sig=sig) for h in range(2, 12))
    return play


down, blame = each((1, dict(score=moved(-40)))), lambda kind, o, **a: lambda K: [setattr(K[1], "blame", (kind, o)), vars(K[1]).update(a)]
spoil = lambda i, aim, **ways: lambda K: [lies(K, i, answer=shifted(), **ways), setattr(K[i], "aim", aim)]
queue = lambda *ways: lambda K: [lies(K, i, **{st: w(K, i)}) if st else mute(K, i) for i, st, w in ways]
row = lambda rules, text, *plays: (rules, text, list(plays))

TABLE = [
    row("version", "A, the version: an honest party is late", against(calm, hurt, odd={3: dict(form=1)}, always=True)),
    row("pools die", "A, no pool after a restart: the key", restored),
    row("state of a link", "A, a state for each link: an honest party is late", against(calm, hurt, between=elsewhere_link("close", pid=lambda L, i: L.cur["pid"], b=lambda L, i: None))),
    row("state of a link", "A, a state for each link, outside the set: an honest party is late, and a false response names nobody",
        against(spoil(1, 7, check=lambda s, l, m, run: (setattr(s, "got", m), run())[1]), lambda L: L.hurt == {7} and L.lost >= 8 and not L.sigs and not L.named and 1 not in L.stays, between=asked_again)),
    row("approval for each set", "B, hosts approve each set: an honest party is late", against(lambda K: mute(K, 1), hurt)),
    row("a pool keeps its set", "A, a pool keeps the values of its set: the key", mixed),
    row("loads in a row", "A, f + 1 loads in a row: an honest party is late", against(lambda K: mute(K, 1), hurt)),
    row("no count of sets", "A, no count of sets: signing stops after a restart", against(calm, lambda L: len(L.sigs) == L.before < 30, want=30, rounds=300, between=spaced)),
    row("count after the drop", "A, pools are counted after the drop: an honest party is late", against(calm, hurt, want=12)),
    row("drops the others", "A, step 1 drops the other pools: an honest party is late", against(calm, hurt, want=12)),
    row("pool of the message", "A, a step reads the pool that pid picks: a release outside the window", called(other=newer)),
    row("test of the toss", "A, (D1): the coordinator picks the shifts", ground),
    row("test of the turn", "A, (D4): the coordinator picks the signs of the turns", spun),
    row("says complaint", "A, a complaint after a failed sum: an honest party is late", against(each((1, dict(toss=bent("toss")))), hurt), against(each((1, dict(spin=bent("turn")))), hurt)),
    row("bars only readers of the sum", "A, the other pool goes on: an honest party is late", against(each((1, dict(toss=nth(2, bent("toss"))))), hurt)),
    row("a repeat starts a run", "A, a repeated request of step 1 is served: an honest party is late", recurs),
    row("not once shown", "A, no opening once the own value is shown: the scores of the others show", spoken),
    row("not after the sum", "A, no opening of a ready pool: all scores show", opened("after")),
    row("marks dead", "A, an opened pool is dead: all scores show", opened("before")),
    row("close in its pool", "A, a close reaches its own pool only: an honest party is late", against(calm, hurt)),
    row("close keeps the turn", "A, a close leaves the other blocks of a turn: an honest party is late", against(calm, hurt)),
    row("approved set", "B, the set in the approval: a signature with approvals for another set", signed((b"", b"message 0"), sets=[(1, 2, 3, 6, 7)])),
    row("zero, second computation", "B, (Z) and (E6), after a fault in a proof: the hidden seed opens", pair("fault")),
    row("second computation", "B, (E6), after a fault in a seed, a point or a row: the hidden seed opens", pair("seed"), pair("point"), after_release("tie", flip=True)),
    row("group of a pool key, own path", "B, both ends in the group of a pool key, with (E7): the hidden seed opens", stranger),
    row("each place", "B, a summary for each place: a release outside the window", called(false5, less5, omit=True)),
    row("whole proof", "B, whole proofs at the places read: a release outside the window", called(false5, again(gap5, gap5), whole=False)),
    row("own score first", "B, the own summary before the window: a release outside the window", called(elsewhere, edit9=own_false)),
    row("held score first", "B, the score of step 8 before all else: a release outside the window", called(false5, again(gap5, score5), copies=True)),
    row("window", "B, (D9): a release outside the window", called(false5, again(none, score5))),
    row("point", "B, (D10): a release outside the window", called(false5)),
    row("digest in R1", "B, the digest of weights in R1, with two builds: the hidden seed opens", after_release("norm", odd={2: dict(build=2)})),
    row("R3 leaves the ends", "B, R3 leaves what R2 has shown: an honest party is late", against(each((1, dict(answer=shifted(3)))), hurt)),
    row("replaces the open test", "B, R3 outside the set drops the last end: an honest party is late, and a cheater spoils each release", against(both(spoil(1, 7, own=silent), lambda K: lies(K, 2, answer=lambda s, l, m, run: shifted()(s, l, m, run) if 6 in s.L(l)["set"]["S"] else run()), sets(p2=("aim", 7))), lambda L: hurt(L) and L.vain + L.lost >= 8 and 2 not in L.named | set(L.queue))),
    row("pid in the name of an end", "B, pid in the name of an end: an honest party is late", against(down, hurt, sizes=[3], checks=1, audits=0, hold=12)),
    row("round of a halving", "B, the round of a halving: an honest party is late", against(blame("tie", 3, spot=0), hurt, always=True)),
    row("a gate for each end", "B, a gate for each end: the hidden seed opens", pair("beside")),
    row("bytes in D", "B, the tested bytes in D: the hidden seed opens", pair("changed")),
    row("complaint at the owner", "B, (E3): the hidden seed opens", pair("forged")),
    row("claim at the other end", "B, (E4): the hidden seed opens", pair("bare")),
    row("record of the key", "C, the record of the key: an honest party is named", false_record),
    row("a new set only after an event", "C, a new set only after an event: an honest party is late", against(calm, hurt, want=12, sizes=[3], rounds=300)),
    row("one next pool", "C, one pool beside the current one: signing stops", against(calm, lambda L: len(L.sigs) < 6)),
    row("the older pool has ended", "C, a pool waits for the older one: an honest party is late", against(calm, hurt, sizes=[3, 3], always=True)),
    row("names the current pool", "C, the next pool names the current one: an honest party is late", against(calm, hurt)),
    row("a withheld value is late", "C, a proof with no g0 makes late: an honest party is named after a fault", against(sets(p3=("fault", "proof")), named), against(sets(p3=("fault", "norm")), named, always=True)),
    row("a complaint excuses", "C, a complaint excuses the steps on its sum: an honest party is late", against(each((1, dict(toss=bent("toss")))), hurt)),
    row("only as a first reply", "C, a complaint counts as a first reply only: an honest party is late", against(both(late_turn, each((1, dict(close=silent)))), hurt)),
    row("the list waits for all", "C, the list of step 4 waits for all: an honest party is late", against(each((1, dict(roots=lambda *a: dict(failed=True)))), hurt)),
    row("digest at the referee", "C, the summary of R1 with its digest: an honest party is late", against(sets(p1=("fault", "norm")), hurt, always=True)),
    row("R3 goes to all", "C, R3 goes to all: signing stops and nobody is found", against(spoil(1, 7), stalls)),
    row("kind of a complaint, question at the referee", "C, no complaint on norms from outside, with (E1) at the referee: an honest party is late", against(outsider, hurt, C=(1, 6), always=True)),
    row("claim tested first", "C, the claim of the owner is tested first: an honest party is late", against(both(down, each((1, dict(own=lambda s, l, m, run: s.fresh())))), hurt, checks=1)),
    row("close waits for singles", "C, a block closes after its single polynomials: an honest party is late", against(each((2, dict(spin=bent("turn")))), hurt), against(down, hurt, checks=1)),
    row("close waits for block", "C, a block closes after its steps 6 to 9: an honest party is late", against(calm, hurt)),
    row("groups in P2, question at the referee", "C, the groups in P2, with (E1) at the referee: an honest party is late", against(foreign, hurt), against(listing(1, "out"), hurt)),
    row("senders in P1", "C, the keys of P1 are those that the rule gives: an honest party is named", against(listing(5, "over"), named, C=(4, 5))),
    row("groups in P2", "C, a signer lists all its groups in P2: signing stops and nobody is found", against(listing(1, "less"), lambda L: not L.sigs and not L.named and not L.stays)),
    row("no reply to a close", "C, a close makes nobody late: an honest party is late", against(each((1, dict(start=nth(3, silent)))), hurt, want=12)),
    row("sketches compared", "C, sketches are compared: signing stops and nobody is found", against(each((1, dict(answer=shifted(3)))), stalls)),
    row("one dispute with its questions", "C, one dispute with its questions: an honest party is late", against(spoil(1, 7), hurt, sizes=[6] * 4, audits=0)),
    row("one question for a pair", "C, one question on pool keys for a pair: an honest party is late", against(false_keys, hurt)),
    row("complaint tested first", "C, the complaint is tested first: an honest party is late", against(both(blame("proof", 3), each((1, dict(singles=lambda s, l, m, run: dict(owner=3, claim=s.fresh()))))), hurt)),
    row("less a0", "C, the first sums add up to the value less a0: an honest party is named", against(blame("proof", 3), named), against(blame("norm", 3), named, always=True), against(blame("tie", 3), named, always=True)),
    row("the value differs", "C, the value differs from a: signing stops and nobody is found", against(blame("proof", 3, fault="plain"), stalls, rounds=250)),
    row("sums add up", "C, sums add up: signing stops and nobody is found", against(both(down, sets(p1=("fault", "plain"))), stalls, checks=1, rounds=250)),
    row("path", "C, the path of a leaf: an honest party is named", against(both(blame("proof", 3), each((1, dict(opens=lambda s, l, m, run: dict(run(), leaf=s.fresh()))))), named)),
    row("place of the leaf", "C, the place of a leaf: an honest party is named", against(both(blame("proof", 3), each((1, dict(opens=other_leaf)))), named)),
    row("named never join", "C, a named party never joins the queue: more than f events", against(queue((1, None, None), (2, "reveal", then_mute(2, "junk"))), over)),
    row("named leave the queue", "C, a named party leaves the queue: more than f events", against(both(queue((2, None, None)), each((1, dict(begin=nth(3, silent), prove=lambda *a: "junk")))), over, checks=1)),
    row("one place in the queue", "C, one place in the queue: more than f events", against(queue((1, "reveal", then_mute(2, None)), (2, "reveal", then_mute(4, None, "reveal"))), over)),
    row("close waits", "C, a block closes after its dispute: an honest party is late", against(calm, hurt, always=True)),
    row("drop waits", "C, pools drop after all has ended: an honest party is late", against(queue((1, "reveal", then_mute(2, None))), hurt, always=True)),
    row("place in the last claim", "C, the place in a last claim: a judge names an honest party", framed("place")),
    row("kid of the judge", "C, the kid of the judge: a judge names an honest party", framed("key")),
    row("last claim", "C, the signature on a last claim: a judge names an honest party", framed("forged")),
    row("another term", "C, the leaf gives another term: a judge names an honest party", framed("true")),
    row("digest of the terms", "C, the digest of weights at a judge, with two builds: a judge names an honest party", other_build),
    row("one set for each link", "D, rests for each coordinator: an honest party is late",
        against(calm, hurt, between=elsewhere_link("begin", kid=lambda L, i: L.pub.kid, S=lambda L, i: (3, 4, 5, 6, 7), sizes=lambda L, i: [1], stays=lambda L, i: None))),
    row("served outside the term", "D, a link is served outside its term: an honest party is late", against(calm, hurt, between=lambda L: [setattr(x, "term", "next") for x in L.K.values() if L.round == 9])),
    row("own chain", "D, the message comes from the own chain: a signature on a block that is not final", signed((b"7", b"another block"), chain={b"7": b"final block"})),
    row("kid of the chain", "D, the chain names one key: a signature under another key", signed((b"7", b"final block"), chain={b"7": b"final block"}, kid=b"another key")),
    row("new height", "D, a new height keeps a term: one signature keeps it", term("replay")),
    row("signature", "D, a signature keeps a term: none keeps it", term("claim")),
    row("no reports", "D, no step takes a report: an honest party is late", against(calm, hurt, between=lambda L: L.round == 9 and L.report(3))),
]

IDLE = [
    row("zero", "(Z), beside (E6)", pair("fault")),
    row("group of a pool key", "both ends in the group of a pool key, beside (E7)", stranger),
    row("own path", "(E7), beside (E1)", stranger),
    row("approved load", "the approval of a set for a load", signed((b"", b"message 0"), sets=[(1, 2, 3, 6, 7)], loads=[(1, 2, 3, 6, 7)])),
    row("listed names", "the own names in summaries at places that it does not read", called(false5, replayed)),
    row("own g0", "the own g0", other_g0),
    row("names in R3", "the own names in summaries of ties", after_release("tie", edit=other_c)),
    row("kind of a complaint", "the kind of a complaint in R3, beside (E1) at the referee", against(outsider, hurt, C=(1, 6), always=True)),
    row("question at the referee", "(E1) at the referee, beside this kind and the groups in P2", against(outsider, hurt, C=(1, 6), always=True), against(foreign, hurt), against(listing(1, "out"), hurt)),
    row("no pool after an event", "the stop on pools at a complaint or an event",  # without it three plays start a pool after a complaint, and in the last a pool runs on after an event
        against(each((2, dict(spin=bent("turn")))), worse), against(blame("turn", 3), worse), against(each((2, dict(spin=nth(3, bent("turn"))))), worse, always=True),
        against(each((1, dict(score=silent)), (2, dict(roots=nth(2, lambda *a: dict(failed=True))))), worse)),
]


def ends_well(setup=calm, f=2, C=(1, 2), want=8, found=None, layer=None, **k):
    """All signatures verify, no honest party is late or named, there are at most f events, and the cheaters in found are out."""
    def play(net):
        K = group(net, f, C, layer and layer())
        setup(K)
        L = lead(net, K, want, 300, **k)
        SEEN.append((len(L.sigs), L.made, L.events) if layer else ())
        other = not layer or not any(net.L.verify(net.pub.rec["pk"], c, m + b"x", sig) for c, m, sig in L.sigs)
        return L.well(want) and other and L.events <= f and not L.vain and set(found or ()) <= L.named | set(L.queue)
    return play


def carried(net):
    """A certificate from one coordinator names the cheater at another."""
    K = group(net)
    K[1].blame = "proof", 3
    one, two = lead(net, K), Lead(net, K, link="second")
    two.certificate(**one.certs[0])
    return two.named == {1} and two.run(4).well(4) and two.events == 0


def heights(net):
    K, T = group(net), Terms(net)
    T.chain = {b"%d" % h: b"block %d" % h for h in range(9)}
    for x in K.values():
        x.chain = T.chain
    L = lead(net, K, 5, messages=lambda n: (b"%d" % (n + 1), b"block %d" % (n + 1)))
    return L.well(5) and all(T.keeps_term(height=int(c), sig=sig) for c, _, sig in L.sigs)


SEEN, copying = [], lambda K: [setattr(x, "copies", True) for x in K.values()]
HONEST = [ends_well(want=20), ends_well(f=1, C=(1,), want=20), ends_well(always=True), ends_well(f=1, C=(1,), always=True), ends_well(copying, always=True), ends_well(sizes=[3], hold=12, checks=1), carried, heights, lambda net: recurs(net, lambda L: L.well(4) and L.events == 6)]
HONEST += [ends_well(setup, found=who, **k) for setup, who, k in (
    (each((1, dict(toss=bent("toss")))), [1], {}), (each((1, dict(toss=nth(2, bent("toss"))))), [1], {}), (each((2, dict(spin=bent("turn")))), [2], {}), (blame("toss", 3), [1], {}),
    (blame("turn", 3), [1], {}), (down, [1], {}), (each((1, dict(score=moved(40)))), [1], {}), (blame("proof", 3), [1], {}), (blame("norm", 3), [1], dict(always=True)),
    (blame("tie", 3), [1], dict(always=True)), (spoil(1, 7), [1], {}), (spoil(1, 4), [1], {}), (each((1, dict(answer=shifted(3))), (2, dict(answer=shifted(4)))), [1, 2], {}),
    (false_keys, [1], {}), (each((1, dict(start=lambda s, l, m, run: [[(x + 1) % Q for x in b] for b in run()]))), [1], {}), (each((1, dict(roots=lambda *a: dict(failed=True)))), [1], {}),
    (each((1, dict(start=nth(2, lambda s, l, m, run: [[(x + 1) % Q for x in b] for b in run()])))), [1], dict(always=True)),
    (both(late_turn, each((1, dict(close=silent)))), [1], {}), (queue((1, None, None), (2, "reveal", then_mute(2, "junk"))), [1, 2], {}), (both(down, spoil(2, 7)), [1, 2], {}))]
HONEST += [ends_well(layer=True65, want=10), ends_well(layer=True65, want=2, always=True), ends_well(each((1, dict(answer=shifted(3))), (2, dict(answer=shifted()))), layer=True65, want=3, found=[1, 2])]

if __name__ == "__main__":
    failed = []

    def check(name, ok):
        print("ok  " if ok else "FAIL", name, flush=True)
        failed.extend([] if ok else [name])
    controls(check, TABLE, IDLE, HONEST, World)
    print("signatures for the stock verifier, pools and events:", [x for x in SEEN if x])
    sys.exit(bool(failed))
