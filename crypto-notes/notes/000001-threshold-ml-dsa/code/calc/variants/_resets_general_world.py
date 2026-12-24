"""The network of resets_general_inputs.py: set-up, a coordinator that relays and adds, and the judges of a play."""
from itertools import combinations

from _resets_general_parties import *

OPEN = b"open"


class World:
    """One key and one list. With key or shared, a second list holds the same key or shares a machine."""

    def __init__(w, n, N=3, T=2, f=1, C=(0,), sets=None, deg=None, form="mask", exchange=None, named=False, cap=2, reject=0, key=None, shared=None, pk=b"pk", low=False, level4=False, ask=2, bits=False, dealers=None):
        w.n, w.N, w.C = n, N, set(C)
        deg = T - 1 if deg is None else deg
        w.poly = list(n.secret(deg + 1)) if key is None else [key] + list(n.secret(deg))
        base, pair = [n.pair("kem") for _ in range(N)], {ab: n.rng.bytes(32) for ab in combinations(range(N), 2)}
        link, own = [n.pair("kem") for _ in range(N)], {ab: n.rng.bytes(32) for ab in pair}
        w.d = dict(pk=pk, N=N, T=T, f=f, deg=f if low else deg, sets=sets or {tuple(range(N)): N}, form=form, exchange=exchange, named=named, cap=cap, reject=reject, level4=level4, ask=ask, bits=bits, dealers=dealers, base=[e for _, e in base], link=[e for _, e in link])
        w.disk = [dict(name=(pk, len(n.keyvars), i), kappa=n.rng.bytes(32), dk=link[i][0], records=[]) for i in range(N)]
        for i, disk in (shared or {}).items():
            w.disk[i] = disk
        for i in range(N):
            w.disk[i]["records"].append(dict(desc=w.d, i=i, share=at(w.poly, i), dk=base[i][0], **{x: {j: k[min(i, j), max(i, j)] for j in range(N) if j != i} for x, k in (("pair", pair), ("own", own))}))
        w.rec = [len(x["records"]) - 1 for x in w.disk]
        w.p = {i: w.new(i) for i in range(N)}
        w.down = set(C)
        n.show([w.d, ZERO])
        n.worlds.append(w)

    def new(w, i, *supply):
        p = Signer(w.n, w.disk[i], i in w.C)
        p.supply = list(supply)
        if p.corrupt:
            p.fall()
        return p

    def fall(w, i, *copies):
        w.down.add(i)
        for p in (w.p[i],) + copies:
            p.fall()

    def twins(w, *I, of=None): return {i: (of or w.p)[i].twin() for i in I}
    def opens(w): return w.n.spans(w.poly[0])      # the key
    def shows(w): return any(w.n.spans(at(w.poly, j)) for j in range(w.N) if j not in w.down)      # the share of a party that stands
    def signs(w, msg, W): return w.n.spans(W + chal(H("mu", msg), W) * w.poly[0])

    def forged(w, msg, W):
        """A valid signature on msg that no request excuses at level 4."""
        yes = [(x, q) for x, pk, q in w.n.log if q["msg"] == msg and pk == w.d["pk"]]
        fine = lambda q: all((w.disk[j]["name"], q) in yes for j in set(q["S"]) - w.C) and len(set(q["S"]) | w.C) >= w.d["T"]
        return W != 1 and w.signs(msg, W) and not any(fine(q) for _, q in yes)

    def second(w, shares=None, **change):
        """A second record at each party, on the same list and pair keys."""
        d = dict(w.d, **change)
        for i, x in enumerate(w.disk):
            x["records"].append(dict(x["records"][0], desc=d, **({} if shares is None else dict(share=shares[i]))))
            if i in w.C:
                w.p[i].fall()

    # links

    def hello(w, P, **extra): return {i: w.n.see(p.period(record=w.rec[i], **extra)) for i, p in P.items()}

    def link(w, P, skip=(), hello=None, **extra):
        """An exchange among the processes P. skip lists pairs (receiver, sender) whose ciphertext is held back."""
        m = hello or w.hello(P, **extra)
        for i, j in [(i, j) for i in P for j in P if i != j and m[i] and m[j] and m[i]["out"][j]["mac"] is None and (i, j) not in skip]:
            m[i]["out"][j]["mac"] = (w.n.see(P[i].confirm(peer=j, ct=m[j]["out"][i]["ct"])) or {}).get("mac")
        w.linked = all([P[i].take(peer=j, **m[j]["out"][i]) for i in P for j in P if i != j and m[i] and m[j] and (i, j) not in skip])
        return m

    def false(w, p, j):
        """A ciphertext of the adversary toward p under the number j, with a MAC under the pair key if it knows this key."""
        i = p.disk["records"][p.per["R"]]["i"]
        ct, _ = w.n.encaps(w.d["link"][i], w.n.show(w.n.rng.bytes(32)))
        if p.per["ex"] in ("confirmed", "both"):
            w.n.see(p.confirm(peer=j, ct=w.n.show(ct)))
        true = p.mac(j, i, w.n.show(ct), p.per["own"][j][0], p.per["p"])
        return dict(peer=j, ct=ct, mac=w.n.use(true))

    # sessions

    def begin(w, P, S=None, strings=None, request=OPEN, **extra):
        """Strings and the opening request. strings replaces entries of the list, and numbers with no process get random strings."""
        S = S or tuple(range(w.N))
        u = {i: (w.n.see(p.start(record=w.rec[i])) or {}).get("u", ZERO) for i, p in P.items()}
        w.strings = [(strings or {}).get(j) or u.get(j) or w.n.rng.bytes(32) for j in S]
        return all([p.open(S=S, request=request, strings=w.strings, **extra) for p in P.values()])

    def round(w, P, r, calls, a=0, fake=(), tags=None):
        """One round. It gives the messages with seals and echoes taken off. The adversary forms the tags of the numbers in fake under keys that it knows."""
        n, out = w.n, {}
        m = {i: n.see(getattr(p, ("one", "two", "three")[r - 1])(attempt=a, **calls[i])) for i, p in P.items()}
        for i, p in P.items():
            A = m[i] and p.ses["att"][a]
            if not A or "silent" in m[i]:
                continue
            tau, S = A["node"][r], p.ses["S"]      # a node is a hash of public values
            got = {j: m[j]["tags"][i] for j in P if j != i and m[j] and m[j].get("tags")} | {j: n.show(p.tag(n.use(w.expects(p, j)), j, i, tau)) for j in fake if j != i}
            if A["wait"]:
                out[i] = n.see(p.go(attempt=a, tags=tags(i, got, m[i]) if tags else sorted(got.items())[:p.ses["h"] - 1]))
                if p.ses["form"] == "tags":
                    out[i] = m[i] | (out[i] or {})
            elif p.ses["form"] == "seal":
                K = n.mix(tuple(got.get(j, ZERO) for j in S if j != i), "seal", tau, S, i)
                out[i] = {k: {o: xor(v, n.F(K, k, o, size=len(v))) if k == "bytes" else v - n.stream(K, len(v), k, o) for o, v in m[i][k].items()} for k in ("bytes", "z", "img") if k in m[i]}
            else:
                out[i] = m[i]
        return {i: x for i, x in out.items() if x}

    def expects(w, p, j):
        try:
            return p.key(j, "inn")
        except Refused:
            return ZERO

    def add(w, out, kind, slot=None):
        xs = [x[kind][slot] for x in out.values() if slot in x.get(kind, {})]
        return (xors(xs, len(xs[0])) if kind == "bytes" else sum(xs)) if xs else None

    def forge(w, o, S, tau, a, by=0):
        """Points of the adversary under the number o, moved by a known amount, with tags under keys that it knows."""
        n, R, b, v = w.n, w.disk[o]["records"][w.rec[o]], b"", []
        for j in S:
            if j != o:
                ct, ss = n.encaps(w.d["base"][j], n.show(n.rng.bytes(32)))
                v.append(Lin(3 + 2 * j + by) + n.stream(ss, 1, "pad")[0])
                b += ct + bound(n, ss, n.use(R["own"][j]), o, j, tau, a, v[-1])
        return b, v

    def deal(w, P, a=0, **k):
        """Round 1. It gives the private inputs of round 2."""
        out = w.round(P, 1, {i: {} for i in P}, a, **k)
        S = next((p.ses["S"] for p in P.values() if p.ses and p.ses["tau"]), ())
        mine = {j: {} for j in S}
        for o in (w.d["dealers"] or S[:w.d["f"] + 1]) if S else ():
            b, v = w.add(out, "bytes", o), w.add(out, "z", o) if o in P or o not in w.down else None
            if o in w.down and o not in P:      # the adversary deals for a fallen dealer
                b, v = w.forge(o, S, next(p.ses["tau"] for p in P.values() if p.ses and p.ses["tau"]), a)
            if o in w.C and o in P:      # the adversary holds the entry of a corrupt dealer
                b, v = P[o].ses["att"][a]["clear"]
            for x, j in enumerate(j for j in S if j != o):
                mine[j][o] = (bytes(LEN), Lin(0)) if b is None else (b[LEN * x:LEN * x + LEN], v[x])
                w.n.show(mine[j][o][0][:32])
        return mine

    def image(w, P, mine, msg=b"m", a=0, yes=None, names=None, digests=None, each=None, **k):
        """Round 2. It gives the sum W, or a value of the adversary if nobody sent."""
        S = tuple(mine)
        ask = dict(request=dict(msg=msg, S=names or S, name=0)) if w.d["ask"] == 2 else {}
        calls = {i: dict(mine=mine[i], digests=digests or [H("private", mine[j]) for j in S]) | ask | (each or {}).get(i, {}) for i in P}
        for i in P:
            if ask and (yes is None or i in yes):
                P[i].approve(w.rec[i], calls[i]["request"])
        out = w.round(P, 2, calls, a, **k)
        W, w.bits = w.add(out, "img"), [w.add(out, "bytes", o) for o in S]
        return Lin(1) if W is None else W[0]

    def answer(w, P, W, senders=None, a=0, shift=0, more={}, **k):
        """Round 3."""
        senders = senders or next((p.ses["S"] for p in P.values() if p.ses and p.ses["tau"]), ())
        return w.round(P, 3, {i: dict(W=W, P=senders, shift=shift) | more for i in P}, a, **k)

    def ahead(w, S=None, P=None, **extra):
        """An honest start up to the sum W."""
        P = P or {i: w.p[i] for i in S or range(w.N)}
        if w.d["exchange"] and P[min(P)].per is None:
            w.link(w.p)
        w.begin(P, S, **extra)
        w.mine = w.deal(P)
        return w.image(P, w.mine)

    def split(w, P, fake, whole=True):
        """Two copies of the processes P answer two false sums. With whole, they first run rounds 1 and 2."""
        if whole:
            w.image(P, w.deal(P, fake=fake), fake=fake)
        for x in (5, 6):
            w.answer(w.twins(*P, of=P), Lin(x), fake=fake)
        return w.shows()
