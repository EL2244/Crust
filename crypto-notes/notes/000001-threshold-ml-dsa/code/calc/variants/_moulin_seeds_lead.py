"""The coordinator and the judge of moulin_seeds_inputs.py and moulin_seeds_scalars.py."""
from _moulin_seeds import *

LO, HI = ROW["window"]
SHIFT = P - HI + LO + 2 * 10**11          # added to v, it admits the cells that the true v refuses


class Three(Lead):
    """Batches of kind 4 unless a call names another kind. The methods upto and four run the rounds before the last one, and the last one."""
    kind = 4

    def __init__(s, net, N=3, bad=(2, 3), layer=False, places=None, corrupt=True):
        super().__init__(net, N, bad, False, places, corrupt, Seeded)
        s.known = {}

    def batch(s, na=8, S=None, K=0, setting=4, kind=None, swap=None):
        """swap gives, for a receiver and the list of fingerprints, the list that it gets."""
        S, K, kind = S or list(s.all), KEYS[K], kind or s.kind
        nonces = s.ask(S, "nonce")
        s.ask(S, "start", kind=kind, file=K.file, S=S, na=na, nonces=nonces)
        E, sid = Rows(np.random.default_rng(s.net.rng.integers(2**62)), K, S, na, kind), H("sid", kind, K.file, S, na, nonces)
        B = dict(sid=sid, S=S, K=K, E=E, na=na, kind=kind)
        if kind == 2:
            s.ask(S, "loaded", dw=[sum(x) % P for x in zip(*[s.p[j].load(**E.part[j]) for j in S])])
            return B
        got = {j: s.p[j].fix(**E.part[j]) for j in S}
        B["dw"], lists = [sum(x) % (2**14 if kind == 4 else P) for x in zip(*[x for x, _ in got.values()])], {j: x for j, (_, x) in got.items()} if kind == 4 else None
        got = s.ask(S, "fixed", dw=B["dw"], lists=lists)
        xs = {j: x for j, (x, _) in got.items()}
        B["lists"] = {j: swap(B, j, xs) if swap else xs for j in S}
        tag = lambda l, j, name, x: flow(32, s.p[l].pairs[K.file, j], "echo", name, l, j, s.dg(B, j), x)         # a cheater tags on the digest of the receiver
        s.dg = lambda B, j: H("view", sid, B["dw"], lists)
        got = s.ask(S, "listed", {j: dict(xs=B["lists"][j], tags={l: tag(l, j, "load-commit", B["lists"][j][l]) if l in s.bad else t[j] for l, (_, t) in got.items() if l != j}) for j in S})
        s.dg = lambda B, j: H("view", H("view", sid, B["dw"], lists), B["lists"][j])
        if not got or not s.ask(S, "ready", {j: dict(tags={l: tag(l, j, "load-open", None) if l in s.bad else t[j] for l, t in got.items() if l != j}) for j in S}):
            return None
        return B | dict(dg=H("view", s.dg(B, S[0])), dgs={j: H("view", s.dg(B, j)) for j in S})

    def mask(s, B, i, a, ws): return mask(B["kind"], B["sid"], 0 if B["kind"] == 9 and "index in the stream" in s.net.drop else i, a, ws)
    def w(s, B, a, ws): return unmask(B["kind"], B["dw"][a], [s.mask(B, l, a, x)[1] for l, x in ws.items()])

    def opened(s, B, got, dg):
        """The seeds by attempt and party, from the messages of round 1. dg gives the digest of each party, on which cheaters form their parts and pads."""
        S = B["S"]
        if B["kind"] == 9:
            pad = lambda l, i, d: s.p[l].ring(dict(file=B["K"].file, S=[l, i]), 0 * got[l], 256, "online", 1, d, rule="pad of round 1")
            x = sum(got.values()) + sum(pad(l, i, dg[i]) - pad(l, i, dg[l]) for l in S if l in s.bad for i in S if dg[i] != dg[l] and (i not in s.bad or l < i))
            return [{l: bytes(y.astype(np.uint8)) for l, y in zip(S, row)} for row in x % 256]
        part = lambda i, l: s.p[l if l in s.bad else i].part(dict(file=B["K"].file), i, l, dg[i]) if {i, l} & set(s.bad) else got[l][1][i]
        x = {i: m if "gate" in s.net.drop else xor(m, flow(len(m), "gate", dg[i], i, fold(part(i, l) for l in S if i in guards(S, l)))) for i, (m, _) in got.items()}
        return [{i: y[t:t + 64] for i, y in x.items()} for t in range(0, len(x[S[0]]), 64)]

    def upto(s, B, attempts, msg=MSG, shift=0, seeds=None, other={}, retry=None, base=False, short=False, **extra):
        """seeds edits the seeds of each attempt on their way, and shift is added to the returned scalars. After retry the request comes again to parties that refused it. With base the reply to round 1 is a false W, as in kind 2. With short the request waits after round 2."""
        if B["kind"] == 2:
            return super().upto(B, attempts, msg, shift, other=other, **extra)
        s.rid += 1
        R = dict(B=B, rid=s.rid, msg=msg, mu=extra.get("mu", B["K"].mu(msg)), dg=H("sign", B["dg"], attempts, msg))
        first = dict(rid=s.rid, sid=B["sid"], attempts=attempts, msg=msg, **extra)
        if retry:
            got = {j: s.p[j].one(**first) for j in B["S"]}
            retry()
            got = {j: s.p[j].one(**first) if x is None else x for j, x in got.items()}
        else:
            got = s.ask(B["S"], "one", other, **first)
        if not got:
            return None
        R["ws"] = s.opened(B, got, {j: H("sign", B["dgs"][j], attempts, other.get(j, {}).get("msg", msg)) for j in B["S"]})
        ws = [seeds(w) for w in R["ws"]] if seeds else R["ws"]
        R["W"] = [(s.w(B, a, w) + 1024 * base) % P for a, w in zip(attempts, ws)]
        picks = [B["K"].chosen(R["mu"], w.tobytes()) for w in R["W"]]
        R["on"] = [(a, x) for a, x in zip(attempts, picks) if x]
        reply = {l: b"".join(w[l] for w in ws) for l in B["S"]} if B["kind"] == 4 else np.array([[list(w[l]) for l in B["S"]] for w in ws], np.int64)
        held = picks if "mu" in s.net.drop else [B["K"].chosen(B["K"].mu(msg), w.tobytes()) for w in R["W"]]      # the picks in the digest of the signers
        R["dg"] = H("pick", H("view", R["dg"], reply), [x and (x["k"], x["ct"]) for x in held])
        R["v"] = s.sums(R, "two", W=R["W"]) if base else s.sums(R, "picks", seeds=reply)
        if not R["v"]:
            return R | dict(d=None) if other else None
        if short:
            return R
        shift = shift if isinstance(shift, list) else [shift] * len(R["v"])
        if B["kind"] == 4:
            return R | dict(d=[(x + [e, 0, 0, 0]) % P for x, e in zip(R["v"], shift)])
        d = s.sums(R, "check", v=[(x + e) % P for x, e in zip(R["v"], shift)])
        return d and R | dict(d=d)

    def four(s, R, d=None, other={}, **extra):
        """For kind 4 it gives one response for each lock, and one for seeds that an earlier signature on this attempt showed."""
        B, d, out = R["B"], d or R["d"], []
        if B["kind"] != 4:
            return super().four(R, d, other, **extra)
        got = s.ask(B["S"], "locks", other, rid=R["rid"], d=d, **extra)
        R["dg3"], R["sums"] = H("view", R["dg"], d), got and [(sum(x for x, _ in row) % P, sum(z for _, z in row) % Q) for row in zip(*got.values())]
        for (a, x), (lock, z) in zip(R["on"], R["sums"] or ()):
            for ks in [lock[1].reshape(-1, 2, 3), lock[0].reshape(-1, 2, 3)] + s.known.get((B["sid"], a), []):
                out.append((a, x, s.strip(R, a, z, ks)))
                if s.signature(B, R["msg"], x, out[-1][2]):
                    s.known[B["sid"], a] = [ks]
        return out

    def strip(s, R, a, z, ks): return (z - sum(hide(R["B"]["sid"], l, a, R["dg3"], k) for l, k in zip(R["B"]["S"], ks))) % Q

    def last(s, R, word):
        """An honest coordinator sends the reply before the last round on the word of its caller that the consents are given."""
        return s.four(R) if word or not s.keeps("the reply waits for the word") else None

    def own(s, B, j, a): return s.p[j].batches[B["sid"]]["A"][a]
    def shows(s, B, a, W): return bool((B["K"].unpack(W) == B["K"].unpack(sum(s.net.truth["w", B["sid"], j, a] for j in B["S"]) % P)).all())
    def answered(s, B, out): return [(a, x) for a, x, z in out if (z == s.true(B, a, x)).all()]


class Four(Three):
    kind = 9
