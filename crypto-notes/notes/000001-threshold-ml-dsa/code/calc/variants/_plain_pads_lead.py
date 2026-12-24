"""The board, the schedule and the judges for plain_pads_inputs.py. The adversary sees each post, also one that never becomes final."""
from itertools import combinations

from _plain_pads_first import *

# The small code has the shape of the code in section 9: a row has about 1.5 t values and the domain about 19 t points. So a third opening of a tree shows about half of each row.
SMALL = (((PRIME, 3, 2),), 9, 6, 112, 21)
TWO = (((PRIME, 3, 2), (32009, 3, 2)), 9, 6, 112, 21)
LOOSE = (((PRIME, 3, 2),), 2, 6, 48, 14)      # a false proof passes once in about 4,100 tries


class Game:
    def __init__(g, net, N=4, T=3, bad=(), D=None, spec=SMALL, key=None, data=None, start=True, **form):
        g.net, g.spec, g.data, g.board, g.all, g.words, g.earlier = net, spec, data, [], [], [], []
        g.form = dict(coin=False, chain=False, degree=bool(D), zero=False) | form
        g.key = key or [net.key((m, spec[1]), p) for p, m, _ in spec[0]]
        g.old = {j: g.make((0, j), j in bad) for j in range(1, N + 1)}
        g.K, g.dealer = dict(T=T, D=D or T, desc=None, keys=[(p.ek, p.vk) for p in g.old.values()]), Dealer(net)
        for p in g.old.values():
            p.dealer = g.dealer.vk
        g.ok = start and g.hand_out(g.dealer, g.key)

    def make(g, name, bad, old=None):
        g.all.append(First(g.net, name, bad, old))
        return g.all[-1]

    def hand_out(g, dealer, key, change=None):
        out = dealer.deal(g.K, key, g.form, g.spec, g.data)
        g.net.show([out[1]["rec"]] + [out[j] for j, p in g.old.items() if p.corrupt])
        g.src = first_src(g.K, out[1]["rec"], out[1]["name"], g.form, g.spec)
        if not all([p.take(**(change(m) if change else m)) for p, m in zip(g.old.values(), out.values())]):
            return False
        return all([p.ended(word=dealer.ended(out[j]["name"], p.vk)) for j, p in g.old.items()])

    def generate(g, ident=None, upto=9):
        """A key generation, up to a step."""
        g.engine, g.ident = Engine(g.net, g.K, g.key, g.spec), ident or g.net.rng.bytes(32)
        return g.commit() and upto > 1 and g.finish(g.roots, upto)

    def commit(g):
        g.roots = [p.commit(K=g.K, j=j, rows=g.engine.rows[j], form=g.form, code=g.spec, ident=g.ident) for j, p in g.old.items()]
        return None not in g.roots

    def finish(g, roots, upto=9):
        g.sigs = [p.sign_list(roots=roots) for p in g.old.values()]
        g.ys = [g.post(p.post_y(sigs=g.sigs), upto > 3) for p in g.old.values()]
        if None in g.ys or upto < 4:
            return False
        if g.form["zero"]:
            g.engine.open({p: p.ask_zero(sigs=g.sigs) for p in g.old.values()})
        return g.close()

    def close(g, **more):
        """All test, and then read the end."""
        [g.post(p.test(view=g.board, **more)) for p in g.old.values()]
        if [p.end(view=g.board) for p in g.old.values() if "gen" in p.disk] != ["ended"] * len(g.old):
            return False
        g.src = g.old[1].disk["hold"]["src"]
        return True

    def post(g, it, final=True):
        if isinstance(it, dict):
            g.net.show(it)
            if final:
                g.board.append(it)
        return it

    def enrol(g, p, orders=(1, 2), final=True, **told):
        m = dict(K=g.src["K"], form=g.form, code=g.spec, orders=list(orders), term=g.src["term"]) | told
        p.post = g.post(p.enrol(**m), final)
        return p

    def cands(g, N=4, bad=(), orders=(1, 2), **told): return [g.enrol(g.make((g.src["term"] + 1, k), k in bad), orders, **told) for k in range(1, N + 1)]

    def desc(g, o, ps, T=3, D=None, **more):
        d = dict(K=hashK(g.src["K"]), source=g.src["name"], o=o, T=T, D=D or T, entries=[Hh("post", p.post) if p and p.post else NOPOST for p in ps], silent=[])
        return d | ({"data": Hh(g.data)} if g.data else {}) | more

    def fit(g, d):
        """The application in the form with chains. It knows the corrupt places, and judges the count of section 10."""
        if not g.form["chain"] or not g.src["K"]["desc"]:
            return True
        R, bad = read(g.net, g.src, g.board), {p.vk for p in g.all if p.corrupt}
        U = set(d["silent"]) | {j for j, k in enumerate(g.src["K"]["keys"], 1) if k is None or k[1] in bad or g.net.on("slots that slept count") and slept(R, j)}
        U |= {j for x in g.words if x["source"] == d["source"] for j in x["silent"] if g.net.on("lists of all descriptions count")}
        U |= {j for K in g.earlier for j, (k, _) in enumerate(zip(K["keys"], g.src["K"]["keys"]), 1) if k and k[1] in bad and g.net.on("slots held before count")}
        A = [e for e in d["entries"] if e not in R["posts"] or e in R["older"] or R["posts"][e]["vk"] in bad]
        ok = len(U) < g.src["K"]["T"] or len(A) < d["T"]
        g.words += [d] * ok
        return ok

    def without(g, leave):
        """A view less items that the reader on K once skipped."""
        return [x for x in g.board if g.net.on("the board keeps the words") or not leave(x)]

    def approve(g, d, by=None, board=None):
        for j in by or g.old:
            it = (g.old[j].corrupt or g.fit(d)) and g.old[j].approve(desc=d, view=g.board if board is None else board)
            g.post(it, board is None)
            if it and board is not None:
                board.append(it)
        return d

    def deals(g, by=None, view=None, final=True):
        out = []
        for j in by or g.old:
            out.append(g.post(g.old[j].deal(view=view or g.board), final))
            if out[-1] and g.form["coin"] and final:
                g.post(dict(kind="coin", post=Hh("head", out[-1]["head"]), value=g.net.rng.bytes(32)))
                g.post(g.old[j].answer(view=g.board))
        return out

    def out(g, view=None): return read(g.net, g.src, view or g.board)["out"]

    def wake(g, p, view=None, src=None, **more):
        s = src or g.src
        word = p.wake(view=view or g.board, **{k: s[k] for k in ("K", "rec", "name", "term", "older", "before")}, **({"data": g.data} if g.data else {}) | more)
        if word == "claimed" and g.form["chain"]:
            g.all.append(p.made)
            return p.made
        return p if word == "claimed" else None

    def turn(g, ps, asleep=(), erase=True, held=()):
        """Old places erase, new ones claim, and the game goes on from the output. Gives the new holders."""
        out = g.out()
        if not out:
            return None
        g.hands = {j: g.post(p.erase(view=g.board), j not in held) for j, p in g.old.items() if erase and not p.corrupt or g.form["chain"]}
        new = {k: g.wake(p) for k, p in enumerate(ps, 1) if p and k not in asleep}
        g.past, g.gone, g.earlier = g.src, g.old, g.earlier + [g.src["K"]]
        g.src = dict(g.src, K=out["K"], rec=out["rec"], name=out["name"], term=out["term"], older=out["older"] if g.form["chain"] else {}, before=out["before"])
        g.old = {k: p for k, p in new.items() if p}
        return g.old

    def move(g, ps, o=1, T=3, D=None, by=None, asleep=(), **more):
        g.approve(g.desc(o, ps, T, D, **more))
        g.deals(by)
        return g.turn(ps, asleep)

    def drop(g, ps, o=1, by=None, T=3):
        """A naming gets fewer than T deals. The next naming drops it."""
        g.approve(g.desc(o, ps, T))
        return g.deals(by)

    # Judges

    def fixed(g):
        for p in g.all:
            if p.corrupt:
                p.read()
        return g.net.fixes()

    def falls(g): return g.fixed() == len(g.net.keyvars) > 0

    def points(g): return {k: p.disk["hold"]["share"] for k, p in g.old.items() if not p.corrupt and "hold" in p.disk}

    def whole(g):
        """Each set of honest holders of the right size gives the key."""
        pts, D = g.points(), g.src["K"]["D"]
        return len(pts) >= D and all(Hh(rebuild(pts, S)) == Hh(g.key) for S in combinations(pts, D))

    def false(g):
        """Some set of honest holders of the right size gives another value than the key."""
        return len(g.points()) >= g.src["K"]["D"] and not g.whole()

    def lost(g):
        """Honest holders are enough in number, and no set of them of the right size gives the key."""
        pts, D = g.points(), g.src["K"]["D"]
        return len(pts) >= D and all(Hh(rebuild(pts, S)) != Hh(g.key) for S in combinations(pts, D))


def rebuild(pts, S): return [sum((pts[k][f].bare() * w for k, w in zip(S, weights(S, 0, v.p))), 0 * v.bare()) for f, v in enumerate(pts[S[0]])]
