"""Rows, coordinators and judges of rime_capped_any_inputs.py."""
from types import SimpleNamespace

from scipy.special import ndtr

from _capped_any_parties import *

CTX, MSG, BIG = b"", b"m", 10**6
def rated(r): g = r.N - r.T + 1; return r._replace(hat=tuple(.999*(1/a**2 + g*p)**-.5 for a, p in zip(r.sigma, r.bounds[2:])))
def small(**k): return rated(Row(2, 3, False, (9, 12, 8), (4, 2, 8, 3), False, (1.2, .6), 1, (), (1, 1), 1, 4, 4, .5, 6.5, None, (BIG, BIG, .9, 1.5), (9, 9, 0, 8), 1, 48)._replace(**k))
def full(**k): return rated(Row(3, 5, True, (64663, 20785, 8083), (16, 4, 38, 240), False, (12.97, 3.75), 1, (), (1, 1), 1, 1, 1, .25, 490, None, (BIG, BIG, 1e-3, 1e-3), (1.1, 2, 2, 16), 1, 48)._replace(**k))
STOCK = (sqrt(20/3),)*2
TESTED = dict(ups=(0, 0), M=15, K=16, ns=16, eta=0, bounds=(BIG, BIG, 0, 0))


def ask(f, **m):
    p = f.__self__
    try: out = p.net.show(f(**m))
    except (LookupError, ValueError, TypeError, AttributeError):      # only corrupt code, or code with a rule dropped, may break on a message
        if p.corrupt or p.net.drop: return None
        raise
    return out if p.net.race else settle(p, out)
def settle(p, out):
    """The process makes its open writes, and then a reply that waited for them leaves."""
    p.flush(); return p.net.show(wire(p.waiting.pop(0))) if isinstance(out, str) else out
def world(net, row, C=(), N=None, way="disk", takes=False, tape=False):
    hosts = {i: Host(net, i in C, {1: row}) for i in range(1, (N or row.N) + 1)}
    for h in hosts.values(): h.takes, h.tape = takes, tape and net.rng.bytes(32)
    return SimpleNamespace(net=net, row=row, C=tuple(C), hosts=hosts, p={i: Proc(h) for i, h in hosts.items()}, way=way, good=[i for i in hosts if i not in C])
def describe(W, T=None, rates=None, start=0, end=64):
    """A description, which each caller names if it has named none yet."""
    r, times = W.row, dict(rates=(), start=None, end=None) if W.way == "disk" else dict(rates=rates or tuple(b/(end - start) for b in W.row.bounds), start=start, end=end)
    d = dict(form=FORM, row=1, digest=H(r), T=T or r.T, N=len(W.hosts), way=W.way, list=[h.enrolment for h in W.hosts.values()], **times)
    for h in W.hosts.values(): h.named = h.named or H(d)
    return d
def rounds(W, desc, upto=7, last={}, skip=()):
    """Key generation under a coordinator that relays. It stops after the entries of round upto, or gives the replies of round 8. Parties in skip get no last message."""
    got = {i: ask(p.begin, desc=desc) for i, p in W.p.items()}
    if not all(got.values()): return None
    run, entries = {i: x[0] for i, x in got.items()}, [x[1] for x in got.values()]
    for k in range(1, upto):
        entries = [ask(p.go, run=run[i], entries=entries) for i, p in W.p.items()]
        if not all(entries): return None
    close = lambda: {i: ask(p.go, run=run[i], entries=entries, **last) for i, p in W.p.items() if i not in skip}
    return SimpleNamespace(entries=entries, close=close)
def made(W, desc, out, load=True):
    """A key from the replies of round 8, if all certify it."""
    if not out or not all(out.get(i) for i in W.p): return None
    x = out[min(out)]; _, gid, _ = names(desc, x["record"], x["view"]); r = W.row._replace(T=desc["T"], N=desc["N"]); R = ring(r, x["record"]["rho"])
    k = SimpleNamespace(gid=gid, row=r, R=R, t=x["record"]["t"], pk=R.public(x["record"]["t"]), certs=[out[i]["cert"] for i in sorted(out)], out=out)
    for i, h in W.hosts.items(): h.approved.add((gid, CTX, MSG)); load and up(W, k, i, not h.takes)
    return k
def up(W, k, i, load=True): return (not load or ask(W.p[i].load, gid=k.gid)) and ask(W.p[i].certified, gid=k.gid, certs=k.certs)
def born(W, tries=8, load=True, last={}, **d):
    desc = describe(W, **d)
    for _ in range(tries):
        g = rounds(W, desc, last=last); k = made(W, desc, g and g.close(), load)
        if k or not g: return k
def restart(W, k, i): W.hosts[i].kill(W.p[i]); W.p[i] = Proc(W.hosts[i]); return up(W, k, i)


class Run:
    """A session up to Reveal, as a coordinator drives it. msgs may give each signer a message of its own."""
    def __init__(s, W, k, S, msgs=None, procs=None, names={}):
        R, r = k.R, k.row; s.W, s.k, s.S, s.p, s.ch = W, k, S, {**W.p, **(procs or {})}, {}; s.com = {i: ask(s.p[i].commit, gid=names.get(i, k.gid)) for i in S}; s.ok = all(s.com.values())
        if not s.ok: return
        s.pairs, s.total = tuple(s.com[i]["pair"] for i in S), sum(s.com[i]["sw"] for i in S) % (16*R.n); low = s.send("open", S=S, pairs=s.pairs, total=s.total)
        if not s.ok: return
        s.sd1 = tuple(low[i] for i in S); s.low = lows(R, k.gid, S, s.total, s.sd1); s.named = tuple(R.steer(x) for x in s.low); s.fines = s.send("refine", sds=s.sd1, named=s.named)
        ties = order(R, flow(64, "view", k.gid, S, s.pairs, s.total), s.sd1, r.words); s.sets = [R.places(s.low[j], e, ties[j]) for j, e in enumerate(s.named)]
        s.live = tuple(j for j in range(r.K) if s.ok and all(j in x for x in s.fines.values())); s.ok = s.ok and bool(s.live)
        if not s.ok: return
        s.fine = np.stack([sum(x[j] for x in s.fines.values()) % R.nd for j in s.live]); s.msg = msgs or dict.fromkeys(S, MSG)
        s.rev = s.send("reveal", ctx=CTX, live=s.live, fine=s.fine, own={i: dict(msg=m) for i, m in s.msg.items()})
        if s.ok: s.seeds(tuple(s.rev[i]["sd"] for i in S))
    def seeds(s, sds): s.sd2 = sds; s.ch = challenges(s.k.R, s.k.gid, s.S, digest(s.k.pk, CTX, s.msg[s.S[0]]), s.low, s.sets, s.named, s.live, s.fine, sds) if all(s.sets[j] is not None for j in s.live) else {}
    def send(s, what, who=None, own={}, **m):
        out = {i: ask(getattr(s.p[i], what), cm=s.com[i]["pair"][0], **m, **own.get(i, {})) for i in who or s.S}
        s.ok = s.ok and all(x is not None for x in out.values()); return out
    def tags(s): return {i: dict(tags=tuple(s.rev[l]["tags"][i] for l in s.S if l != i)) for i in s.S}
    def sign(s, **m): x = s.send("sign", sds=s.sd2, own=s.tags(), **m); return sorted(set.intersection(*map(set, x.values()))) if s.ok else []
    def passing(s): return [j for j, x in s.ch.items() if all(s.k.R.filters(x[2]))]
    def end(s): [ask(s.p[i].expire, cm=x["pair"][0]) for i, x in s.com.items() if x]
    def bare(s, j, zs):
        """The sum of these responses less all masks with corrupt signers, centred."""
        R, out = s.k.R, sum(zs.values())
        for l in set(s.S) & set(s.W.C) - set(zs):
            K, vw = s.p[l].keys[s.k.gid], s.p[l].states[s.com[l]["pair"][0]]["vw"]
            out = out - sum((1 if i < l else -1)*mask(s.W.net, R, K["pair"][i], vw, j, *s.ch[j][1:]) for i in zs)
        return (out + MOD//2) % MOD - MOD//2


def combine(k, w1, ct, c, z):
    """Combine, then Verify: the stock verifier, or the same equations where SampleInBall reads a cut string."""
    R = k.R; x = (ML.mat_vec(R.ahat, z, Z) - times(c, ML.power2round(k.t)[0] << 13)) % Q; h = ML.decompose(ps, x)[0] != w1
    return (ct, z, h) if abs(z).max() < ps.gamma1 - ps.beta and (ML.use_hint(ps, h, x) == w1).all() and h.sum() <= 55 else None
def verify(k, msg, sig):
    ct, z, h = sig; R = k.R
    if k.row.cut == 48: return ML.stock_verify(ps, k.pk, CTX, msg, ML.sig_encode(ps, *sig))
    x = (ML.mat_vec(R.ahat, z, Z) - times(R.ball(ct), ML.power2round(k.t)[0] << 13)) % Q
    return abs(z).max() < ps.gamma1 - ps.beta and h.sum() <= 55 and R.hashed(digest(k.pk, CTX, msg), ML.use_hint(ps, h, x)) == ct
def signature(W, k, S, msg, joined=False, sessions=60):
    """An honest coordinator. With joined, Sign and the first Respond travel in one request."""
    for i in S: W.hosts[i].approved.add((k.gid, CTX, msg))
    for _ in range(sessions):
        s = Run(W, k, S, dict.fromkeys(S, msg)); good = [] if not s.ok else s.passing() if joined else s.sign(); first = joined
        for j in sorted({j % k.row.ns: j for j in good[::-1]}.values())[:4]:
            z = s.send("both", sds=s.sd2, js=(j,), own=s.tags()) if first else s.send("respond", js=(j,)); first = False
            if not s.ok: break
            sig = combine(k, *s.ch[j], (sum(x[0] for x in z.values()) + MOD//2) % MOD - MOD//2 + k.R.offset(s.named[j])[0])
            if sig and verify(k, msg, sig): s.end(); return sig
        s.end()
def spend(W, k, i, most=10**9, sessions=400, pick=None, proc=None, together=False, name=None, **m):
    """Sessions of the holder i beside corrupt signers, until it has refused three requests. It gives the pairs of a challenge and a response with no mask."""
    S, out, bad = tuple(sorted(W.C[:k.row.T - 1] + (i,))), [], 0
    for _ in range(sessions):
        s = Run(W, k, S, procs=proc and {i: proc}, names={i: name or k.gid}); js = s.sign(**m) if s.ok else []; bad += not hasattr(s, "sd1")
        js = pick(s, js) if pick else sorted({j % k.row.ns: j for j in js[::-1]}.values())[:4]
        for group in ([tuple(sorted(js))]*bool(js) if together else [(j,) for j in js]):
            z = s.send("respond", who=(i,), js=group)[i]
            if z is None: bad += 1; break
            out += [(s.ch[j][2], s.bare(j, {i: x})) for j, x in zip(group, z)]
        s.end()
        if bad >= 3 or len(out) >= most: break
    return out


# ---- judges, which read the log of honest parties and what the adversary computed ----
def hidden(W):
    """The log of holders, by hidden piece (seed and salt)."""
    out = {}
    for e in W.net.log:
        if W.C in e["K"]["seeds"]: out.setdefault((e["K"]["seeds"][W.C], e["K"]["record"]["salt"]), []).append(e)
    return out.values()
def passed(W):
    """Did one holder pass one of its four bounds on one hidden piece?"""
    for es in hidden(W):
        for i in W.good:
            mine = [e for e in es if e["i"] == i]; R = es[0]["K"]["R"]; u = [R.charge(e["I"], e["c"]) for e in mine if e["what"] == "respond"]
            got = sum(R.K for e in mine if e["what"] == "open"), len(u), max(sum(x[0] for x in u)) if u else 0, np.linalg.eigvalsh(sum(x[1] for x in u)).max() if u else 0
            if any(a > b*(1 + 1e-9) for a, b in zip(got, W.row.bounds)): return True
    return False
def narrowed(W):
    """Did the releases of all holders, each signing alone, take the precision of the hidden piece past the rated width at some root?"""
    return any(1/W.row.sigma[0]**2 + max(sum((e["K"]["R"].spectrum(e["c"])/e["K"]["R"].v1 for e in es if e["what"] == "respond"), np.zeros(4))) > 1/W.row.hat[0]**2 for es in hidden(W))
def piece(W, k): return next(e["K"]["x"][W.C] for e in W.net.log if e["K"]["gid"] == k.gid and W.C in e["K"]["x"])
def solve(k, got):
    """Least squares for the vector that these responses follow."""
    if len(got) < 8: return np.zeros(8)
    C = np.vstack([np.stack([k.R.times(c, e) for e in np.eye(8, dtype=np.int64)], 1) for c, _ in got]); return np.linalg.lstsq(C, np.concatenate([z for _, z in got]), rcond=None)[0]
def whole(W, k): return (piece(W, k) + 512 >> 10)[:8]
def left(W, k):
    """The variance that the hidden piece keeps given the estimates of its holders' groups, which the game hands out, over the variance of the row."""
    K = {e["i"]: e["K"] for e in W.net.log if e["K"]["gid"] == k.gid}; x, v = piece(W, k), dict(W.row.sizes); G = {G: e - sum(y for U, y in K[i]["x"].items() if U != W.C and not set(U) & set(G)) for i in K for G, e in K[i]["est"].items() if not set(G) & set(W.C)}
    centre = sum(e/v[len(g)] for g, e in G.items())/(1/W.row.gam + sum(1/v[len(g)] for g in G)); return float((((x - centre)/1024/k.R.dev)**2).mean())
