"""Parties that take messages, for exact_rounds_inputs.py: the tests of Tables A to D of proofs/exact-fewer-rounds.md.

All steps after the message run on real points, seeds, pads, keys, blinds and locks, at full size. Batches and key generation are ideal: a trusted
party reads the points that each preparer hands in at Join, runs the program on values and deals the outputs. need() makes a test, which a cheater
skips. forms() marks a rule on how a value is formed, which all parties drop together.
"""
import copy
import hmac

from cryptography.hazmat.primitives.asymmetric import mldsa

import _inputs_kit as kit
from _exact_engine import *
from _fips204 import expand_a, high_bits, pk_encode, power2round, sig_encode
from _inputs_kit import Refused, step

RING, CUT = {r.name: r for r in (B, P, K, F, N_, W_)}, 10      # CUT: blocks of a short check
OF = dict(y=P, m=P, U=P, w1=B, lam=B, A=B, B=B, N=B, pay=B, a=N_, b=N_, zeta=N_, R=N_, S=N_)
GAM = K.zero(64); GAM[:, 0] = [1 << i for i in range(64)]
BASE = dict(M=0, T=0, nS=0, fixed=True, approval=False, form="whole", E=0, chain=False, ride=False, turn=0, hot="", late=False, level="pick", early=False, after=False, carry=None, cap=5, panels=False, omega=55)
shape = lambda c, x: {"w": (33 if c["form"] == "three" else 26, 24, 64), "K": (17, 24, 32), "F": (15, 16, 32)}[x]
stream = lambda ring, n, g, name, j, keys: values(ring, n, None, "shut", g, name, j, *keys)
pack = lambda m: K.total(K.sc(m, GAM[:len(m)]))
hot1 = lambda i, n: (np.asarray(i)[:, None] == np.arange(n)).astype(np.int64)
carried = lambda c: c["form"] in ("whole", "staged") if c["carry"] is None else c["carry"]
once = lambda xs: len(set(xs)) == len(xs)


@lru_cache(None)
def signing(i):
    rng = np.random.default_rng(900 + i); s1, s2, rho = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256)), rng.bytes(32)
    A = expand_a(rho); mv = lambda v: intt(mat(A, ntt(v % Q))); t1, t0 = power2round((mv(s1) + s2) % Q)
    return Box(s1=s1, s2=s2, mv=mv, t1=t1, t0=t0, pk=pk_encode(rho, t1))


@lru_cache(256)
def weights(W, n, g, tag): return values(W, n, None, "weights", g, tag)


@lru_cache(64)
def pairs(n, g, tag):
    """Weights in K for n rows, as products of two vectors."""
    side = int(n**0.5) + 1; w = weights(K, 2 * side, g, tag)
    return K.mul(w[np.arange(n) // side], w[side + np.arange(n) % side])


def deal(rng, ring, x, js, f):
    co = [rng.integers(0, 32 if ring is B else ring.mod, x.shape).astype(ring.dtype) for _ in range(f)]
    out = {}
    for j in js:
        a = np.zeros_like(co[0])
        for t in co: a = ring.mul(ring.add(a, t), ring.at(j)[0])
        out[j] = ring.add(a, (x if ring is B else x % ring.mod).astype(ring.dtype))
    return out


def read(ring, pts):
    out = 0
    for j, x in pts.items():
        t = ring.mul(weight(ring.fam, 0, j, tuple(pts)), x)
        out = t if isinstance(out, int) else ring.add(out, t)
    return out.astype(np.int64)


def count(c, f, V, e, w1):
    """Sure places and places in doubt, from V or, in the form of section 5, from the two windows of T."""
    some, every, R = np.zeros(len(V), bool), np.ones(len(V), bool), (f + 1) * 1023
    for top, width in (((V // 16, 1023), ((V + Q) // 16, 1023)) if c["form"] == "three" else ((V, R),)):
        lo, hi = np.maximum(top - width, 197), np.minimum(top, G - 197); live = (lo <= hi) | (c["form"] != "three")
        a, b = hints(lo, e, w1), hints(hi, e, w1); some |= live & (a | b); every &= ~live | (a & b)
    return every, some & ~every


def far(kind, v): return np.where(v // 16 < G // 2, v // 16, v // 16 - G) if kind == "w" else np.where(v < 0, v + G1, v - G1)


def slots(rng, c, x, v):
    J, Hh, I = shape(c, x); a, lo, lone = far(x, v), -512 + (x != "w"), (v == Q - 1) & (x == "w")
    at = np.nonzero(((a >= lo) & (a <= lo + 1023)) | lone)[0]; ok = len(at) <= J; at = at[:J * ok]
    place = np.concatenate([at, rng.integers(0, len(v), J - len(at))]); A = np.where(np.arange(J) < len(at), a[place] - lo, 512) % 1024
    live, lam = (np.arange(J) < len(at)) & (A >= 3) & ~lone[place], lone[place] & (np.arange(J) < len(at)); lam[0] |= not ok
    return {("a", x): hot1(place // I, Hh), ("b", x): hot1(place % I, I), ("lam", x): lam * 1, ("pay", x): np.concatenate([bits(A, 9).T, 1 - (A >> 9)[:, None], live[:, None]], 1)}


def mask(rng, x, pay):
    A = word(pay[:, :9].T) + 512 * (1 - pay[:, 9]); zeta = rng.integers(0, p, len(pay)); n = (A - 512 + (x != "w") - zeta) % p
    n = n + p * ((n + p < 1088) & (rng.random(len(n)) < 0.5))
    return {("zeta", x): zeta, ("A", x): hot1(n >> 5, 34) * pay[:, 10:], ("B", x): hot1(n & 31, 32)}


def turned(c, x, a, b, s1, s2):
    s, I = {"w": s2, "K": s1[:3], "F": s1[3:]}[x], b.shape[1]
    R = a @ np.array([np.concatenate([s[h * I // 256], -s[h * I // 256]])[h * I % 256:][:256] for h in range(a.shape[1])]) % p
    ext = np.concatenate([-R, R], 1)
    return {("R", x): R} | ({("S", x): sum(b[:, i:i + 1] * ext[:, 256 + i - np.arange(256)] for i in range(I)) % p} if c["turn"] == 2 else {})


def stock(key, y, msg, omega=55):
    """One pass of FIPS 204 on a nonce, with the places that fail."""
    w = key.mv(y); w1 = high_bits(w); ct = challenge(message_rep(key.pk, msg), w1); c = sample_in_ball(ct)
    z, r, e = y + centre(times(c, key.s1, Q)), (w - times(c, key.s2, Q)) % Q, centre(times(c, key.t0, Q))
    h, low, bad = high_bits(r + e) != high_bits(r), abs(centre(r - G * high_bits(r))).max() >= G2 - BETA, abs(z) >= G1 - BETA
    why = "low" if low else "z" if bad.any() else "hints" if h.sum() > omega else "sign"
    return Box(why=why, c=c, z=z, y=y, e=e.ravel(), w1=w1.ravel(), K=int(bad[:3].sum()), F=int(bad[3:].sum()), bad=bad, hint=h.ravel(), sig=sig_encode(ct, z, h) if why == "sign" and h.sum() <= 55 else None)


class Holder(kit.Party):
    def __init__(s, net, keys, j, corrupt):
        super().__init__(net, j, corrupt)
        s.j, s.N, s.f, s.su, s.sets = j, keys.N, keys.f, keys.kid, keys.sets
        s.disk = Box(seeds=dict(keys.seeds[j]), pairs={x: k for x, k in keys.pairs.items() if j in x}, keys={}, saved={})
        s.items, s.runs, s.jobs, s.approved, s.kept, s.salt_, s.gone = {}, {}, {}, {}, {}, None, set()

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def held(s, box, name):
        if name not in box: raise Refused("not held")
        return box[name]

    @step("c")
    def profile(s, c):
        T, M, f, staged = c["T"], c["M"], s.f, c["form"] == "staged"
        few, full = T <= 3 * f, c["turn"] == 2
        s.need(sizes=2 * f < T <= M <= s.N and f < c["nS"] <= T, overlap=c["fixed"] or T < M and 2 * T - M > f, approval_fixed=c["fixed"] or not c["approval"],
               ride_chain=c["chain"] or not c["ride"], ride_fixed=c["fixed"] or not c["ride"], carried=carried(c) == (c["form"] in ("whole", "staged")),
               staged_lazy=not staged or not c["E"], staged_chain=not staged or not c["chain"], staged_level=not staged or c["level"] != "ride", level_round=c["level"] in ("pick", "ride"),
               eager=not (few and c["E"]) or full, tables=not few or set("wKF" if full or c["chain"] else "w" if c["form"] == "whole" else "") <= set(c["hot"]),
               late_tables=c["turn"] or not c["late"], Fetch_first=not (few and (c["early"] or c["after"])) and (staged or not c["after"]), three=c["form"] != "three" or full or not few,
               three_plain=c["form"] != "three" or not (c["chain"] or c["ride"]), panels_fixed=c["fixed"] or not c["panels"], caps=c["cap"] <= 64 and (c["level"] == "pick" or c["cap"] * 2 * CUT <= 128))
        return True

    @step("kid", "c", "key", "share")
    def store(s, kid, c, key, share): s.disk.keys[kid] = Box(c=c, pub=signing(key), **share)      # from the ideal key generation

    @step("kid", "msg")
    def approve(s, kid, msg): s.approved[kid, H("message", msg)] = message_rep(s.held(s.disk.keys, kid).pub.pk, msg)

    @step()
    def restart(s):
        s.items, s.runs, s.jobs, s.kept, s.salt_ = {} if s.forms("restart") else copy.deepcopy(s.disk.saved), {}, {}, {}, None

    @step("kid")
    def salt(s, kid):
        s.salt_ = (kid, s.fresh(64))
        return s.salt_[1]

    def erase(s, name):
        if not s.corrupt: s.items.pop(name, None)

    def end(s, a):
        """Closes an attempt, and the run that has taken it."""
        A = s.items.get(a)
        if A is None: return
        if A.state == "running" and not s.runs[A.run].closed: return s.shut(s.runs[A.run])
        if A.state == "waits" and not s.runs[A.run].closed: s.shut(s.runs[A.run])
        Kp = s.items.get(A.K); s.erase(a)
        if Kp and (Kp.state, Kp.att) == ("bound", a): Kp.state = "free"
        if Kp and Kp.state == "free" and not carried(s.disk.keys[A.kid].c) and s.keeps("K goes"): s.erase(A.K)

    @step("item")
    def drop(s, item):
        x = s.held(s.items, item)
        s.end(item if x.kind == "A" else x.att)
        if x.kind == "G" and x.run in s.runs: s.shut(s.runs[x.run])
        s.erase(item)

    def wire(s, rule, name, role, x, given):
        """The wire that the record binds to this item, role and part. With the rule dropped the request may name another, or another order of the slots."""
        name, order = (given or {}).get((name, role, x), (name, None)) if not s.forms(rule) else (name, None)
        it = s.held(s.items, name)
        v = s.held(it.w if (role, x) in it.w or it.kind != "A" else s.held(s.items, it.K).w, (role, x))
        return v if order is None else v[order]

    def common(s, r, names):
        key = s.held(s.disk.keys, r["kid"]); c = key.c | (r.get("form", {}) if not s.forms("form") else {})
        s.need(salt=s.salt_ == (r["kid"], r["salts"].get(s.j)), preparers=once(r["prep"]) and len(r["prep"]) == c["M"] and r["su"] == s.su, no_outsider=not r["outs"],
               names_O=(once(r["O"]) and len(r["O"]) == c["T"] and set(r["O"]) <= set(r["prep"])) if c["fixed"] and c["T"] < c["M"] else not r["O"])
        its = [s.held(s.items, x) for x in names]
        return key, c, its, H("name", sorted(r.items(), key=str))

    @step("kid", "su", "prep", "outs", "O", "salts", "parts", "gates", "form?", "wires?")
    def join(s, **r):
        old = [x for x in r["parts"] if x]
        key, c, its, rid = s.common(r, old)
        s.need(carries=not old or carried(c), part_once=once(old), part_state=all(x.kind == "K" and x.state in ("free", "bound") for x in its), part_kid=all(x.kid == r["kid"] for x in its),
               part_preparers=all(x.prep == r["prep"] for x in its), part_O=all(x.O == r["O"] for x in its))
        anew, own = c["form"] != "staged" and s.forms("new mask"), s.forms("N with attempt")
        for x in its:
            if x.state == "bound" and s.keeps("join closes"): s.end(x.att)
        reads = {(i, role): s.wire("payload", x, role, "K", r.get("wires")) for i, x in enumerate(r["parts"]) if x for role in ["y"] + ["pay"] * anew}      # after the close, which may erase K
        for x in its: x.state, x.run = "locked", rid
        s.jobs[rid], s.salt_ = Box(r=r, c=c, locked=old, turn=False), None
        return dict(rid=rid, c=c, anew=anew, own=own, reads=reads)

    @step("kid", "su", "prep", "outs", "O", "salts", "atts", "parts", "form?", "wires?")
    def turn(s, **r):
        key, c, its, rid = s.common(r, r["atts"])
        s.need(turns=c["turn"] > 0, turn_once=once(r["atts"]), passed=all(x.kind == "A" and x.state == "passed" for x in its),
               turn_K=lambda: all((s.held(s.items, x.K).state, s.items[x.K].att) == ("bound", a) for a, x in zip(r["atts"], its)), turn_kid=all(x.kid == r["kid"] for x in its),
               turn_sets=all((x.prep, x.O) == (r["prep"], r["O"]) for x in its), turn_list=lambda: list(r["parts"]) == [x.K for x in its if ("R", "K") not in s.held(s.items, x.K).w])
        reads, get = {"p1": key.p1, "p2": key.p2}, lambda a, role, x: s.wire("turn wires", a, role, x, r.get("wires"))
        for i, (a, A) in enumerate(zip(r["atts"], its)):
            for x in "wKF":
                reads |= {(i, role, x): get(a, role, x) for role in "ab" if x != "K" or A.K in r["parts"]}
                reads |= {(i, role, x): get(a, role, x) for role in "AB" if c["late"] and x in c["hot"] and (x != "K" or c["form"] != "staged" or A.K in r["parts"])}
        s.need(second_output=lambda: not any(("R", x) in s.held(s.items, A.K if x == "K" else a).w for i, (a, A) in enumerate(zip(r["atts"], its)) for x in "wKF" if (i, "a", x) in reads))
        for A in its if s.forms("turn locks") else ():
            A.state, A.run = s.items[A.K].state, s.items[A.K].run = "locked", rid
        s.jobs[rid], s.salt_ = Box(r=r, c=c, locked=[A.K for A in its], turn=True), None
        return dict(rid=rid, c=c, reads=reads)

    @step("rid", "ok", "dg", "out")
    def verdict(s, rid, ok, dg, out):      # from the ideal engine
        job = s.held(s.jobs, rid); del s.jobs[rid]
        mine = lambda x: x in s.items and ((s.items[x].state, s.items[x].run) == ("locked", rid) or job.turn and not s.forms("pass reads the lock"))
        for a in job.r["atts"] if job.turn else ():
            if not mine(a): continue
            A = s.items[a]
            if ok and mine(A.K):
                for (role, x), v in out[a].items(): (s.items[A.K] if x == "K" and (role != "N" or job.c["form"] == "staged") else A).w[role, x] = v
                A.state, A.dgs, Kp = "ready", A.dgs + (dg,), s.items[A.K]
                Kp.state, Kp.att, Kp.dgs = "bound" if s.forms("pass binds") else "locked", a, Kp.dgs + (dg,) * (A.K in job.r["parts"])
            elif s.forms("turn fail"): s.erase(a), s.erase(A.K)
            else: A.state, s.items[A.K].state = "passed", "bound"
        for x in job.locked if not ok and not job.turn else ():
            if mine(x) and s.keeps("fail drops"): s.erase(x)
            elif mine(x): s.items[x].state = "free"
        good = {x for x in job.locked if mine(x)}
        for name, o in out.items() if ok and not job.turn else ():
            if name in job.locked: s.items[name].w |= o["w"]; continue
            if name[1] == "A" and o["K"] in job.locked and o["K"] not in good: continue
            s.items[name] = Box(kind=name[1], state={"A": "passed" if job.c["turn"] else "ready"}.get(name[1], "free"), run=None, att=None, K=o["K"], w=o["w"], label=(rid, name[1:]), dgs=(dg,),
                                kid=job.r["kid"], prep=job.r["prep"], O=job.r["O"])
            if name[1] == "A": s.items[o["K"]].state, s.items[o["K"]].att = "bound", name
        s.disk.saved = copy.deepcopy(s.items) if "restart" in s.net.drop else {}
        return ok

    def piece(s, V, ring, use, label, n): return values(ring, n, None, s.disk.seeds[V], V, use, label)

    def draw(s, ring, use, label, n, out=()):
        """The points of a value that sums over all sets that miss out."""
        x = ring.zero(n)
        for V in s.sets:
            if s.j not in V and not set(out) & set(V): x = ring.add(x, ring.sc(weight(ring.fam, s.j, 0, (0,) + V), ring.const(s.piece(V, ring, use, label, n))))
        return x

    def mac(s, g0, a, v): return np.frombuffer(H(s.held(s.disk.pairs, (min(a, v), max(a, v))), "approve", g0, a, v, size=32), np.uint8)

    @step("kid", "mu", "hM", "O", "S", "gate", "blocks", "kept", "form?", "wires?", "panel?")
    def start(s, kid, mu, hM, O, S, gate, blocks, kept, form=None, wires=None, panel=None):
        key = s.held(s.disk.keys, kid); c = key.c | (form or {} if not s.forms("form") else {})
        named, three = [a for b in blocks for a in b], c["form"] == "three"
        if (gate is None) != three or not blocks: raise Refused("one gate")
        gt, its = None if three else s.held(s.items, gate), [s.held(s.items, x) for x in named]
        if any(x.kind != "A" for x in its) or gt and gt.kind != "G": raise Refused("not held")
        every = its + [gt] * (not three); prep = every[0].prep
        s.need(O_size=len(O) == c["T"], O_once=once(O), O_inside=set(O) <= set(prep), self_in_O=s.j in O, S_size=len(S) == c["nS"], S_once=once(S), S_inside=set(S) <= set(O),
               approved=s.j not in S or (kid, hM) in s.approved, mu=s.j not in S or s.approved.get((kid, hM), mu) == mu,
               named_once=once(named), no_empty_block=all(blocks), block_cap=max(map(len, blocks)) <= c["cap"], past_the_turn=all(x.state not in ("passed", "locked") for x in its),
               run_kid=all(x.kid == kid for x in every), run_preparers=all(x.prep == prep for x in every), run_O=all(not x.O or set(x.O) == set(O) for x in every),
               O_fixed=not c["fixed"] or set(prep) <= set(O) or all(x.O for x in every), gate_free=three or gt.state == "free", kept=kept is None or s.kept.get(kept) == (kid, mu, hM, set(O), set(S)))
        O = tuple(sorted(O)) if s.forms("O as a set") else tuple(O)
        g0 = H("run", kid, s.su, O, tuple(S) if s.forms("name reads S") else sorted(S), mu, hM, gate if s.forms("name reads gate") else 0, blocks, kept, [x.dgs + (s.items[x.K].dgs if x.K in s.items else ()) for x in every], form, wires, panel)
        s.need(one_start=g0 not in s.runs or s.runs[g0].closed)
        if gt and s.forms("gate locks"): gt.state, gt.run = "locked", g0
        handle = g0 if g0 not in s.runs or s.runs[g0].closed else g0 + b"2"      # a second open run of one name, if the rule is dropped
        R = s.runs[handle] = Box(handle=handle, g0=g0, g=g0, old=g0, r=0, key=key, c=c, O=O, S=tuple(S), keep=tuple(S[:s.f + 1]), mu=mu, gate=gate, blocks=blocks, wires=wires, panel=panel, kept=kept,
                             tag=(kid, mu, hM, set(O), set(S)), out=[], own={}, sent=set(), taken=[], parts={}, rides={}, order=named, linked=set(), closed=False, log={})
        R.gen = s.go(R)
        return s.push(R, None)

    def push(s, R, msg):
        try: return R.gen.send(msg)
        except StopIteration as end:
            s.shut(R)
            return end.value
        except (Refused, KeyError) as e:      # a cheater, or a party with a rule dropped, may reach for a value that it lacks
            s.shut(R)
            raise Refused("not held") if isinstance(e, KeyError) and (s.corrupt or s.net.drop) else e

    @step("run", "vals", "then")
    def reply(s, run, vals, then):
        R = s.held(s.runs, run)
        if R.closed: raise Refused("not held")
        try:
            want = R.ask(then)
            if want.keys() != vals.keys() or any(getattr(vals[k], "shape", 0) != (n,) + ring.vtail for k, (ring, n) in want.items()): raise Refused("length")
            s.need(form_of_values=all(fits(vals[k], ring, n) for k, (ring, n) in want.items()))
        except Refused:
            s.shut(R)
            raise
        if R.stage != "approve" or not s.forms("MACs apart"): R.old, R.g = R.g, H("chain", R.r, R.g, then if s.forms("chain reads the word") or not then or then[0] != "on" else 0, *[vals[k] for k in want])
        return s.push(R, (vals, then))

    @step("run")
    def close(s, run): s.shut(s.held(s.runs, run))

    def shut(s, R):
        if R.closed and s.keeps("close once"): return
        R.closed, gt, keeper = True, s.items.get(R.gate), s.j in R.keep; s.gone.add(R.g0)
        if gt and gt.state == "locked" and (gt.run == R.g0 or not s.keeps("own gate")): gt.state = "free"
        if gt and gt.state == "spent": s.erase(R.gate)
        here = lambda x: x.state == "waits" and (x.run == R.g0 or not s.keeps("own run"))
        for a in R.order:
            A, Kp = s.items.get(a), s.items.get(R.parts.get(a))
            if A and (A.state, A.run) == ("running", R.g0): A.state = "closed"; s.end(a)
            if A and here(A) and not (keeper and s.keeps("attempt waits")): A.state = "ready"
            if Kp and here(Kp) and not (keeper and s.keeps("K waits")): Kp.state = "free"
            if Kp and Kp.state == "spent": s.erase(R.parts[a])
        s.forget(R)

    def forget(s, R):
        if R.closed and not any(y.state == "waits" and y.run == R.g0 for y in s.items.values()) and s.keeps("keys go"): R.own, R.sent = {}, set()

    @step("run", "item", "lock", "key")
    def prove(s, run, item, lock, key):
        """Gives what the time of the comparison shows: nothing, or the number of equal bytes if it stops early."""
        R, x = s.held(s.runs, run), s.held(s.items, item)
        s.need(after_the_close=R.closed if s.keeps("none open") else run in s.gone, waits_for_this_run=x.state == "waits" and x.run == run)
        if x.state != "waits": raise Refused("not held")
        use, at, pos, keep = lock[0], lock[1], next((a for a, k in R.parts.items() if k == item), None), s.keeps
        one = lock[2:] == ("K",) or not keep("lock 1 in K")
        if x.kind == "A": fits_ = use == "lock 1" and one and (at in R.rides.get(item, ()) or not keep("block of the ride")) or use != "lock 1" and not keep("kind of lock")
        elif use == "refused": fits_ = at == pos or not keep("own refusal")
        elif use == "lock 1": fits_ = one and (at in R.linked or not keep("a linked position")) and (pos and at in R.order[:R.order.index(pos)] or not keep("an earlier position"))
        else: fits_ = not keep("kind of lock")
        mine = R.own[lock].tobytes() if lock in R.sent and lock in R.own else None if keep("a lock that it sent") else bytes(len(key))
        true = fits_ and mine is not None and (hmac.compare_digest(mine, key) or not keep("key"))
        if true: x.state = "ready" if x.kind == "A" else "free"
        elif keep("a false proof drops"): s.drop(item=item)
        s.forget(R)
        return true if keep("constant time") or true or mine is None else next(i for i in range(len(mine) + 1) if mine[i:i + 1] != key[i:i + 1] or i == len(mine))

    def place(s, R, kind, ring, name, x, senders, needs=(), pad=True, as_=None):
        val, needs, as_ = None, list(needs), as_ or name
        if s.j in senders:
            val = ring.pr(ring.sc(weight(ring.fam, 0, s.j, senders), x())) if pad else x()
            for l in senders if pad else ():
                if l != s.j: val = plus(ring, val, values(ring, len(val), None, s.held(s.disk.pairs, (min(l, s.j), max(l, s.j))), "pad", R.r + 1, R.g, name), None, 1 if s.j < l else -1)
            if s.j in R.keep and needs: val = plus(ring, val, stream(ring, len(val), R.g, as_, s.j, [s.held(R.own, k) for k in needs]))
        R.out.append(dict(kind=kind, ring=ring.name, name=name, val=val, senders=senders, needs=needs, shut=as_))

    def send(s, R, stage, want, test=None, more={}, **rest):
        """test reads the word of a reply. The message lists the sizes of the replies, which are public."""
        def ask(then):
            if not test and then: raise Refused("not held")
            return want | (more.get(test(then) if test else None) or {})
        R.r, R.stage, R.ask, out, R.out = R.r + 1, stage, ask, R.out, []
        size = lambda d: {k: (ring.name, m) for k, (ring, m) in (d or {}).items()}
        return dict(run=R.handle, g=R.g, stage=stage, keep=R.keep, places=out, want=size(want), more={k: size(d) for k, d in more.items()}, **rest)

    def secret(s, R, W, name):
        """Points of the key of each keeper. A keeper notes its own."""
        label = lambda g: (s.items[name[1]].label, name[0], name[2:], g if s.forms("keys by number") else R.keep.index(g))
        out = lambda g: (g,) if s.forms("all sets") else R.keep
        if s.j in R.keep:
            R.own[name] = W.zero(1)
            for V in s.sets:
                if not set(out(s.j)) & set(V): R.own[name] = W.add(R.own[name], s.piece(V, W, "key", label(s.j), 1))
        return {g: s.draw(W, "key", label(g), 1, out(g)) for g in R.keep}

    def lock(s, R, W, name, wires, needs, back=False):
        """A lock on wires, or a reverse lock on one form, toward each keeper."""
        k = s.secret(R, W, name); R.sent.add(name)
        for g in dict.fromkeys(R.keep):
            x = W.mul(k[g], wires) if back else k[g]
            for i, d in enumerate(() if back else wires): x = W.add(x, W.mul(s.draw(W, "blind", (s.items[name[1]].label, name[0], name[2:], g if s.forms("a blind for each keeper") else 0, i), 1), d))
            s.place(R, "back" if back else "lock", W, (name, g), lambda: x, R.O, needs, as_=(name, g if s.forms("place names keeper") else 0))

    def cut(s, R, ring, name, x, shift):
        """An open place in pieces, each from a panel of f + 1."""
        T, ends = len(R.O), [len(x) * i // len(R.O) for i in range(len(R.O) + 1)]
        for i in range(T): s.place(R, "open", ring, name + (i,), lambda: x[ends[i]:ends[i + 1]], tuple(R.O[(i + shift + t) % T] for t in range(s.f + 1)))
        return {name + (i,): (ring, ends[i + 1] - ends[i]) for i in range(T)}

    def take(s, R, block, state):
        its = [s.held(s.items, a) for a in block]
        s.need(ready=all(A.state == "ready" for A in its))
        for A in its: A.state, A.run = state, R.g0

    def rows(s, R, W, t, g):
        """Left and right factors, and the linear part as a function, of the rows of one position in one ring."""
        skip = lambda r: not s.forms("row of " + r)
        if W is K:
            forms = [] if skip("Mark") else [t.mark(x) for x in t.parts]
            o = pairs(6144 + 70, g, t.a); at, X, Y, Z = 6144, [], [], K.zero(1) if skip("Top") else K.total(K.sc(t.w1 ^ t.told, o[:6144]))
            for prods, lin in forms:
                w, at = o[at:at + len(lin)], at + len(lin); Z = Z ^ K.total(K.sc(lin, w))
                X += [K.sc(x, w) for x, _ in prods]; Y += [K.up(y) for _, y in prods]
            return X, Y, lambda: Z
        al, be, X, Y, late, at, lins = weights(W_, 70, g, (t.a, 0)), weights(W_, 65, g, (t.a, 1)), [], [], [], 0, []
        R.log["weights", t.a] = (al, be)
        for x in t.parts:
            S, a = t.S[x], al[at:at + len(t.S[x].zeta)]; at += len(a); a0 = W_.mul(a, be[:1])
            if x in t.Y and not skip("Fetch"):
                X.append(S.b.T @ a % p); Y.append(t.e[x].T @ be[1:len(t.e[x]) + 1] % p)
                lins.append(lambda x=x, a=a: W_.total(W_.mul(a, t.Y[x] @ be[1:t.Y[x].shape[1] + 1] % p)))
            if not skip("Shift"):
                left, right = (S.a, t.Y[x]) if x in t.Y else (S.b, t.cR[x]) if R.c["turn"] == 1 else (S.b[:, :0], S.b[:, :0])
                late.append((W_.sc(left.ravel(), np.repeat(a0, left.shape[1], 0)), W_.up(right.ravel())))
                lins.append(lambda x=x, S=S, a0=a0: W_.total(W_.sc((s.held(t.v, x) - S.zeta - t.lin[x]) % p, a0)))
        X, Y = [v for v in X + [u for u, _ in late] if len(v)], [v for v in Y + [u for _, u in late] if len(v)]
        return X, Y, lambda: sum(z() for z in lins) % p if lins else W_.zero(1)

    def level(s, R, W, t, needs):
        """Forms the rows of a lock. If they have products among 3f or fewer, it sends the level of a short check."""
        X, Y, Z = s.rows(R, W, t, R.g if s.forms("newest digest") else R.old)
        L = t.level[W] = Box(Z=Z, X=np.concatenate(X) if X else None, Y=np.concatenate(Y) if X else None, G=None)
        if not X or len(R.O) > 3 * s.f or t.eager or R.c["form"] == "three": return {}
        m, lab = -(-len(L.X) // CUT), s.items[t.a].label
        last = s.draw(W, "last", lab, m) if s.forms("block x0") else W.zero(m)
        L.X, L.Y = (np.concatenate([v, W.zero(CUT * m - len(v)), e]).reshape((CUT + 1, m) + W.tail) for v, e in ((L.X, last), (L.Y, W.zero(m))))
        def node(v, u):
            out = v[u] if u <= CUT else W.zero(m)
            for i in range(CUT + 1 if u > CUT else 0): out = W.add(out, W.sc(weight(W.fam, u, i, tuple(range(CUT + 1))), v[i]))
            return out
        L.G, L.m = s.draw(W, "level", lab, 2 * CUT - 1), m
        s.place(R, "open", W, ("level", t.a, W.name), lambda: W.sub(np.concatenate([W.dot(node(L.X, u), node(L.Y, u)) for u in range(1, 2 * CUT + 1) if u != CUT]), L.G), R.O, needs)
        return {("level", t.a, W.name): (W, 2 * CUT - 1)}

    def opens(s, R, W, t, needs):
        L = t.level[W]
        if L.G is None: return {}
        z = R.log["coin", W.name] = W.up(SE.POINT[W.fam].at(3)) if s.net.plant else values(W, 1, None, "coin", R.g if s.forms("coin after the reply") else R.old, t.a)
        s.need(coin=all(W.sub(z, W.up(SE.POINT[W.fam].at(u))).any() for u in range(2 * CUT + 1)))
        mix = lambda v, n: W.total(np.stack([W.mul(c, x) for c, x in zip(basis(W, n, z.tobytes()), v)]))[0]
        Gk = W.add(L.G, t.got["level", t.a, W.name])
        L.Gz = mix(np.concatenate([W.sub(L.Z(), W.total(Gk[:CUT - 1])), Gk[:CUT - 1], W.zero(1), Gk[CUT - 1:]])[:, None], 2 * CUT + 1)
        L.X, L.Y = mix(L.X, CUT + 1), mix(L.Y, CUT + 1)
        s.place(R, "open", W, ("open", t.a, W.name), lambda: L.X, R.O if s.forms("all open") or not R.panel else R.panel, needs)
        return {("open", t.a, W.name): (W, L.m)}

    def tested(s, R, W, t):
        L = t.level[W]
        if L.G is None: return [W.sub(W.dot(L.X, L.Y), L.Z()) if L.X is not None else L.Z()]
        x = t.got["open", t.a, W.name]
        return [W.total(W.mul(weights(W, L.m, R.g if s.forms("chi after the reply") else R.old, ("chi", t.a)), W.sub(L.X, x))), W.sub(W.dot(x, L.Y), L.Gz)]

    def position(s, R, a, told):
        c, key, A = R.c, R.key, s.held(s.items, a)
        w1 = word(told.reshape(4, -1)) % 16; ct = challenge(R.mu, w1); ch = sample_in_ball(ct); e1, e2 = times(ch, key.p1, p), times(ch, key.p2, p)
        get = lambda role, x: s.wire("run wires", a, role, x, R.wires)
        t = Box(a=a, K=A.K, w1=A.w["w1", "w"], told=told, top=w1, ct=ct, c=ch, e={"w": e2.reshape(24, 64), "K": e1[:3].reshape(24, 32), "F": e1[3:].reshape(16, 32)}, Y={}, v={}, cR={}, lin={}, got={}, level={}, eager=False,
                S={x: Box(**{r: get(r, x) for r in ["a", "b", "zeta", "lam", "A", "B"] + ["N"] * (x in c["hot"]) + ["R", "S"][:c["turn"]]}) for x in "wKF"})
        t.y = np.concatenate([get("y", "K"), get("y", "F")]); t.x = ((Q - 1) // 2 - 16 * key.pub.mv(t.y)).ravel() % Q
        for x, S in t.S.items():
            t.lin[x] = S.S @ ch % p if c["turn"] == 2 else 0 * S.zeta
            if c["turn"] == 1: t.cR[x] = times(ch, S.R, p)[:, :S.b.shape[1]]
        def mark(x):
            S = t.S[x]; T = (np.arange(34 * 32).reshape(1, 34, 32) + s.held(t.v, x)[:, None, None] + 196) % p < 393
            if x in c["hot"]: return [], S.lam ^ np.bitwise_xor.reduce((S.N * T).reshape(len(T), -1), 1)
            full, some = T.all(2), T.any(2) & ~T.all(2); r = np.arange(len(T)); i = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, i, 1)
            return [(S.A[r, i[:, u]] * use[:, u], np.bitwise_xor.reduce(S.B * T[r, i[:, u]], 1)) for u in range(3)], S.lam ^ np.bitwise_xor.reduce(S.A * full, 1)
        def point(xs):
            out = []
            for prods, lin in map(mark, xs):
                for u, v in prods: lin = lin ^ B.mul(u, v)
                out.append(lin)
            return np.concatenate(out)
        t.mark, t.point = mark, point
        return t

    def go(s, R):
        c, O, keep, f, key = R.c, R.O, R.keep, s.f, R.key
        form, flat, none, only = c["form"], len(O) > 3 * f, {}, lambda want: want
        listed = lambda rule, x: x if s.forms(rule) else []
        if c["approval"] and R.kept is None:
            vals, _ = yield s.send(R, "approve", only({"mac": (Box(name="mac", vtail=(), dtype=np.uint8, mod=256), 32)}), macs={v: s.mac(R.g0, s.j, v) for v in O if v != s.j} if s.j in R.S else {})
            R.r -= 1
            s.need(approval=lambda: (vals["mac"] == np.bitwise_xor.reduce([s.mac(R.g0, a, s.j) for a in R.S if a != s.j] + [np.zeros(32, np.uint8)])).all())
            s.kept[R.g0] = R.tag
        links, told, seen, b = [], None, {}, 0
        def state(at, rides=None):
            mine = lambda x: all(t.a in s.items and (s.items[t.a].state, s.items[t.a].run) == (x, R.g0) for t in at)
            s.need(**{"still_taken": mine("running")} if rides is None else {"first_message": mine("waits" if rides else "running")}, K_bound=all((s.held(s.items, t.K).state, s.items[t.K].att) == ("bound", t.a) for t in at))
        def holds(at, *more): [s.held(s.items, x) for t in at for x in (t.a, t.K, *more)]      # no step reads an item that the party has erased
        def fetch(at, xs):
            ask = {}
            for t, x in ((t, x) for t in at for x in xs):
                S, lab = t.S[x], s.items[t.a].label; t.Y[x] = mu = s.draw(N_, "mask", (lab, x), S.a.size).reshape(S.a.shape); t.cR[x] = psi = S.b @ t.e[x].T % p
                s.place(R, "open", N_, ("fetch", t.a, x), lambda: ((psi - mu) % p).ravel(), O); ask["fetch", t.a, x] = (N_, S.a.size)
            return ask
        def shift(at, xs, early):
            holds(at)
            for t, x in ((t, x) for t in at for x in xs):
                S = t.S[x]; pr = (S.b * t.cR[x]).sum(1) if c["turn"] == 1 else 0 if c["turn"] else (S.a * (t.cR[x] if early else t.Y[x]) % p).sum(1)
                s.place(R, "open", N_, ("shift", t.a, x), lambda: (S.zeta + t.lin[x] + pr) % p, O)
            if R.gate and s.keeps("gate spent"): s.held(s.items, R.gate).state = "spent"
            return {("shift", t.a, x): (N_, len(t.S[x].zeta)) for t in at for x in xs}
        def store(at, vals):
            for t in at:
                t.got |= {k: v for k, v in vals.items() if k[1] == t.a}
                for x in "wKF":
                    if ("fetch", t.a, x) in vals: t.Y[x] = (t.Y[x] + vals["fetch", t.a, x].reshape(t.Y[x].shape)) % p
                    if ("shift", t.a, x) in vals: t.v[x] = vals["shift", t.a, x]
        def parts(t): t.parts = "wKF" if s.forms("lock 1 on all parts") else "".join(t.v)      # else the parts that have a reply to Shift
        def first(t, needs):      # lock 1, and Low under it
            parts(t)
            for W in (W_, K):
                if W not in t.level: s.level(R, W, t, needs)
                s.lock(R, W, ("lock 1", t.a, W.name), s.tested(R, W, t), needs + (listed("K lists P", [("lock 1", t.a, "P")]) if form == "three" and W is K else []))
            t.keys = needs + listed("lock 1 over Low", [("lock 1", t.a, "K"), ("lock 1", t.a, "P")])
            if form != "three":
                t.V = ((t.x - t.top) * pow(16, -1, Q) + times(t.c, key.q2, Q).ravel() + s.held(s.items, R.gate).w["m", "G"]) % Q
                s.place(R, "hidden", P, ("low", t.a), lambda: t.V, keep, t.keys)
        def under(t, n, row, got):      # a lock in F on an opened vector
            name = ("lock " + n, t.a); s.lock(R, F, name, [F.total(F.sc((row - got) % Q, weights(F, len(row), R.g, name)))], listed("list of lock " + n, t.keys) if n != "T" else [])
            t.keys = t.keys + listed("lock " + n, [name])
        def last(t):      # the count, then Band or Release
            t.e0 = centre(times(t.c, key.pub.t0, Q).ravel()); sure, doubt = count(c, f, t.Vs, t.e0, t.top); t.sure = sure.sum()
            if s.keeps("count") and t.sure > c["omega"]:
                if form == "three": return None
                raise Refused("count")
            if s.keeps("approval ends"): s.kept.pop(R.kept or R.g0, None)
            if form != "three": under(t, "2", t.V, t.Vs)
            t.doubt = np.nonzero(doubt)[0] if (sure | doubt).sum() > c["omega"] else []
            if not len(t.doubt):
                if form != "three": s.need(count_after_Band=t.sure <= c["omega"])      # a count that is not decided takes Band, here on no place
                return release(t)
            t.m = (s.items[t.a].w["U", "w"] if form == "three" else s.items[R.gate].w["m", "G"])[t.doubt]
            s.place(R, "hidden", P, ("band", t.a), lambda: t.m, keep, t.keys if form != "three" or s.forms("Band under all locks") else t.keys[1:])
            return {("band", t.a): (P, len(t.doubt))}
        def release(t):
            s.place(R, "hidden", P, ("z", t.a), lambda: (t.y + times(t.c, key.q1, Q)).ravel() % Q, keep, t.keys)
            return {}
        def banded(t, m):
            u = ((t.Vs[t.doubt] - m) % Q) // 16 if form == "three" else t.Vs[t.doubt] - m
            if form == "three": s.need(range_of_u=(m < 2**14).all() and ((t.Vs[t.doubt] - m) % Q % 16 == 0).all() and (u >= 197).all() and (u <= G - 197).all())
            else: s.need(range_of_Band=(m >= 0).all() and (m <= (f + 1) * 1023).all())
            s.need(count_after_Band=t.sure + hints(u, t.e0[t.doubt], t.top[t.doubt]).sum() <= c["omega"])
            under(t, "3", t.m, m); release(t)
        def tops(block, needs, rides):
            ask = {}
            for a in block:
                w1 = s.items[a].w["w1", "w"]
                if c["approval"] and not rides and (c["fixed"] or not s.forms("Top from all")): ask |= s.cut(R, B, ("top", a), w1, 0); continue
                who = R.S if not rides and (c["fixed"] or not s.forms("Top from all")) else O
                if rides and not s.forms("all send a ride") and R.panel: who = tuple(sorted(set(R.panel) | set(listed("keepers send", keep))))
                s.place(R, "open", B, ("top", a), lambda: w1, who, needs); ask["top", a] = (B, 6144)
            return ask
        join = lambda vals, n, a: np.concatenate([vals[k] for k in sorted(k for k in vals if k[:2] == (n, a))])
        while True:
            block, after = R.blocks[b], R.blocks[b + 1] if b + 1 < len(R.blocks) else None
            rides = told is not None
            if not rides:
                s.take(R, block, "running"); told, _ = yield s.send(R, "top", only(tops(block, [], False)))
            at = [s.position(R, a, join(told, "top", a)) for a in block]; told = None; state(at, rides)
            for t in at:
                R.parts[t.a] = t.K
                if (s.items[t.a].state, s.items[t.a].run) == ("waits", R.g0): s.items[t.a].state = "running"
            ask = {} if c["turn"] or c["after"] else fetch(at, "wKF")
            for t, x in ((t, x) for t in at if c["after"] for x in ("w" if form == "staged" else "wKF")): t.cR[x] = t.S[x].b @ t.e[x].T % p
            if ask and not (flat or c["early"]):
                vals, _ = yield s.send(R, "fetch", only(ask)); store(at, vals); ask = {}
            state(at); ask |= shift(at, "w" if form == "staged" else "wKF", flat or c["early"])
            for t in at if c["level"] == "two" else (): t.parts = "wKF"; ask |= s.level(R, W_, t, [])
            for t in at if form == "whole" else (): s.items[t.K].state, s.items[t.K].run = "waits", R.g0
            for t in at if form == "three" else ():
                t.V = (t.x - t.top + s.items[t.a].w["U", "w"] + 16 * times(t.c, key.q2, Q).ravel()) % Q
                if c["panels"]: ask |= s.cut(R, P, ("T", t.a), t.V, t.a[2] if s.forms("panels") or R.panel is None else R.panel)
                else: s.place(R, "open", P, ("T", t.a), lambda: t.V, O); ask["T", t.a] = (P, 1536)
            vals, _ = yield s.send(R, "shift", only(ask)); store(at, vals); holds(at); ask, more = {}, {}
            if form == "staged":
                for t in at:
                    s.place(R, "mark", B, ("mark", t.a, "w"), lambda: t.point("w"), O); t.parts = "wKF"
                    if c["level"] == "ride": ask |= s.level(R, W_, t, [])
                def words(then):
                    if not then or (not after if then[0] == "next" else then[0] != "on" or not then[1] or not once(then[1]) or not set(then[1]) <= set(range(len(at)))): raise Refused("not held")
                vals, then = yield s.send(R, "marks w", ask, words); store(at, vals); ask = {}
                if then[0] == "next": b += 1; continue
                on = [at[i] for i in then[1]]; state(on); ask = fetch(on, "wKF") if c["after"] else {}; ask |= shift(on, "KF", c["after"])
                for t in on:
                    if s.keeps("staged K spent"): s.items[t.K].state = "spent"
                vals, _ = yield s.send(R, "shift", only(ask)); store(at, vals); holds(on); ask = {}
            if c["after"] and form != "staged": ask |= fetch(at, "wKF")
            if not s.forms("links of the run"): links = []
            for i, t in enumerate(at):
                a, t.eager = t.a, i < c["E"]; t.needs = needs = list(links); seen[b, i] = t
                if form == "three":
                    t.Vs = join(t.got, "T", a)
                    if s.keeps("count") and count(c, f, t.Vs, centre(times(t.c, key.pub.t0, Q).ravel()), t.top)[0].sum() > c["omega"]: continue
                    first(t, []); under(t, "T", t.V, t.Vs)
                    if t.eager: more[b, i] = last(t)
                    for g in dict.fromkeys(keep) if not t.eager and s.forms("note") else (): s.place(R, "note", B, ("note", a, g), lambda: B.zero(64), (g,), t.keys, pad=False)
                    continue
                if form == "whole":
                    mw, my, wrap = t.point("w"), t.point("KF"), needs + listed("wrap over marks", [("wrap", a)])
                    s.lock(R, K, ("refused", a), pack(mw), needs, True); s.lock(R, K, ("wrap", a), listed("wire of wrap", [pack(mw)]), needs)
                    s.place(R, "mark", B, ("mark", a, "w"), lambda: mw, O, needs)
                    for x, v in (("y", my),) if s.forms("one place") else (("K", my[:17]), ("F", my[17:])): s.place(R, "mark", B, ("mark", a, x), lambda: v, O, wrap, as_=("mark", a, "y"))
                elif "K" in t.v:
                    my, wrap = t.point("KF" if form == "staged" else "wKF"), needs; s.place(R, "mark", B, ("mark", a, "y"), lambda: my, O, needs)
                if form != "staged" and (c["chain"] or t.eager):
                    s.lock(R, K, ("chain", a), pack(my), wrap, True); R.linked.add(a); links = links + listed("links", [("chain", a)])
                    for g in dict.fromkeys(keep) if form == "whole" else ():
                        s.place(R, "link", K, ("link", a, g), lambda: R.own["chain", a], (g,), needs + listed("refused over the link", [("refused", a)]), pad=False)
                if t.eager and "K" in t.v: first(t, needs); more[b, i] = {("low", a): (P, 1536)}
                if c["level"] == "ride" and form != "staged":
                    t.parts = "wKF"
                    for W in (K, W_): ask |= s.level(R, W, t, needs)
            if c["ride"] and after:
                s.take(R, after, "waits"); R.rides |= dict.fromkeys(after, block); more["next"] = tops(after, listed("links of a ride", links), True)
            def choice(then):
                if then == ("next",) and after: return "next"
                if not then or then[0] != "pick": raise Refused("not held")
                t = s.held(seen, then[1]); s.need(current_block=then[1][0] == b, Shift_on_all_parts=len(t.v) == 3)
                return then[1]
            vals, then = yield s.send(R, "three", ask, choice, more); store(at, vals)
            if then[0] == "next":
                b, told = b + 1, vals if c["ride"] else None
                continue
            while True:
                t = seen[then[1]]; holds([t])
                if s.keeps("a pick spends K"): s.items[t.K].state = "spent"
                if form == "three":
                    ask = more.get(then[1]) if t.eager else last(t)
                    if t.eager and not ask: return None
                    if not t.eager:
                        if not ask: return s.send(R, "end", none)
                        vals, _ = yield s.send(R, "band", only(ask)); holds([t])
                    banded(t, vals["band", t.a]); return s.send(R, "end", none)
                if not t.eager:
                    parts(t)
                    for do in (lambda W: s.level(R, W, t, t.needs) if W not in t.level else {}, lambda W: s.opens(R, W, t, t.needs)):
                        ask = do(K) | do(W_)
                        if ask: vals, _ = yield s.send(R, "check", only(ask)); store([t], vals); holds([t])
                    first(t, t.needs)
                    vals, then = yield s.send(R, "low", {("low", t.a): (P, 1536)}, lambda then: s.need(one_pick=then is None))
                    if then: continue
                break
            holds([t], R.gate); t.Vs = vals["low", t.a]
            s.need(range_of_Low=t.Vs.min() >= 197 and t.Vs.max() <= G - 197 + (f + 1) * 1023)
            ask = last(t)
            if ask:
                vals, _ = yield s.send(R, "band", only(ask)); holds([t], R.gate); banded(t, vals["band", t.a])
            return s.send(R, "end", none)


class Over(Exception):
    """The play cannot go on."""


keyring = lru_cache(None)(lambda N, f: Keys(N, f, 5))


class Rig(kit.Net):
    """A group, with ideal key generation and batches. want says how the standard's pass on a new nonce is to end, so that plays reach their cases."""
    plant = False

    def group(n, N, f=1, C=(1,), keys=1, **c):
        n.N, n.f, n.C, n.true, n.c = N, f, set(C), {}, BASE | dict(M=N, T=N) | c
        n.c["nS"] = n.c["nS"] or n.c["T"]
        n.h = {j: Holder(n, keyring(N, f), j, j in n.C) for j in range(1, N + 1)}
        if not all([h.profile(c=n.c) for h in n.h.values()]): raise Over
        n.kids = [H("kid", i, sorted(n.c.items())) for i in range(keys)]; n.kid = n.kids[0]
        for i, kid in enumerate(n.kids):
            k = signing(i); d = {a: deal(n.rng, ring, v, n.h, f) for a, ring, v in (("q1", P, k.s1), ("q2", P, k.s2), ("p1", N_, k.s1), ("p2", N_, k.s2))}
            for j, h in n.h.items(): h.store(kid=kid, c=n.c, key=i, share={a: v[j] for a, v in d.items()})
        return n

    def key(n, kid=None): return signing(n.kids.index(kid or n.kid))

    def ask(n, kid=None, prep=None, outs=(), O=None, **more):
        kid, prep = kid or n.kid, prep or tuple(range(1, n.c["M"] + 1))
        O = (prep[:n.c["T"]] if n.c["fixed"] and n.c["T"] < n.c["M"] else ()) if O is None else O
        return dict(kid=kid, su=n.h[1].su, prep=prep, outs=outs, O=O, salts={j: n.h[j].salt(kid=kid) for j in prep + outs}, **more)

    def enter(n, how, r):
        """All targets join. The batch goes on only if all honest ones have joined one name."""
        got = {j: getattr(n.h[j], how)(**r) for j in sorted(set(r["prep"] + r["outs"]) | n.C)}
        job = Box(r=r, rid=next((x["rid"] for x in got.values() if x), None), js=[j for j in got if got[j]], out=None)
        if any(x is None for x in got.values()) or len({x["rid"] for x in got.values()}) > 1: return job, None
        job.val = {k: read(N_ if k in ("p1", "p2") else OF[k[1]], {j: got[j]["reads"][k] for j in r["prep"]}) for k in got[r["prep"][0]]["reads"]}
        job.dg, job.rng = H("last", job.rid), np.random.default_rng(int.from_bytes(job.rid[:8], "little"))
        return job, got[max(r["prep"])]

    def give(n, job, out):
        d = {name: {k: deal(job.rng, OF[k[0]], v, job.js, n.f) for k, v in o["w"].items()} for name, o in out.items()}
        job.out = {j: {name: dict(K=o["K"], w={k: v[j] for k, v in d[name].items()}) for name, o in out.items()} for j in job.js}
        for name, o in out.items(): n.true.setdefault(name, {}).update(o["w"], K=o["K"])
        return job

    def ends(n, job, ok=True, to=None):
        for j in to or job.js:
            o = job.out[j] if ok and job.out else {}
            n.h[j].verdict(rid=job.rid, ok=bool(ok and job.out), dg=getattr(job, "dg", b""), out={a: x["w"] for a, x in o.items()} if "atts" in job.r else o)
        if ok and not job.out: raise Over
        return job

    def first(n, parts, gates=1, want=(), edge=False, r=None, **more):
        job, by = n.enter("join", r or n.ask(parts=tuple(parts), gates=gates, **more))
        if by is None: return job
        c, rng, key, out = by["c"], job.rng, n.key(job.r["kid"]), {}
        for i, x in enumerate(job.r["parts"]):
            msg, good = want[i] if i < len(want) else (b"", None)
            for _ in range(3000):
                y, U = rng.integers(-G1 + 1, G1 + 1, (5, 256)), rng.integers(0, 2**14, 1536)
                if edge: y[0, 5] = G1 - 196
                if x: y[:3] = job.val[i, "y"].reshape(3, 256); y = centre(y)
                w = ((Q - 1) // 2 - 16 * key.mv(y)).ravel() % Q
                if not good: break
                st = stock(key, y, msg, c["omega"]); st.U, st.T = U, (w - st.w1 + U + 16 * times(st.c, key.s2, Q).ravel()) % Q
                if good(st) if callable(good) else st.why == good: break
            else: raise Over
            a, Kn = (job.dg, "A", i), x or (job.dg, "K", i)
            new = {} if x else {("y", "K"): y[:3]} | slots(rng, c, "K", y[:3].ravel())
            A = {("w1", "w"): bits(w % 16, 4).ravel(), ("y", "F"): y[3:]} | slots(rng, c, "w", w) | slots(rng, c, "F", y[3:].ravel()) | ({("U", "w"): U} if c["form"] == "three" else {})
            for part in "wF": A |= mask(rng, part, A.pop(("pay", part)))
            if by["anew"]: A |= mask(rng, "K", job.val[i, "pay"] if x else new["pay", "K"])
            elif not x: new |= mask(rng, "K", new["pay", "K"])
            for part in c["hot"] if not c["late"] else "":
                home = new if part == "K" and not (by["anew"] and by["own"]) else A
                if home is A or not x: src = A if ("A", part) in A else new; home["N", part] = src["A", part][:, :, None] * src["B", part][:, None, :]
            if new: out[Kn] = dict(K=None, w=new)
            out[a] = dict(K=Kn, w=A); n.true[a] = {"y": y}
        for i in range(job.r["gates"]): out[job.dg, "G", i] = dict(K=None, w={("m", "G"): rng.integers(0, 1024, (n.f + 1, 1536)).sum(0)})
        job.atts, job.gates = [x for x in out if x[1] == "A"], [x for x in out if x[1] == "G"]
        return n.give(job, out)

    def second(n, atts, parts=None, **more):
        mem = n.h[min(set(more.get("prep") or range(1, n.c["M"] + 1)) - n.C)].items
        parts = tuple(n.true[a]["K"] for a in atts if n.true[a]["K"] in mem and ("R", "K") not in mem[n.true[a]["K"]].w) if parts is None else parts
        job, by = n.enter("turn", n.ask(atts=tuple(atts), parts=parts, **more))
        if by is None: return job
        v, out = job.val, {}
        for i, a in enumerate(atts):
            out[a] = dict(K=n.true[a]["K"], w={})
            for x in "wKF":
                if (i, "a", x) in v: out[a]["w"] |= turned(by["c"], x, v[i, "a", x], v[i, "b", x], v["p1"], v["p2"])
                if (i, "A", x) in v: out[a]["w"]["N", x] = v[i, "A", x][:, :, None] * v[i, "B", x][:, None, :]
        return n.give(job, out)

    def batch(n, parts, gates=1, want=(), **more):
        """Both batches, to their pass. Gives attempts and gates."""
        job = n.ends(n.first(parts, gates, want, **more))
        if n.c["turn"] and parts: n.ends(n.second(job.atts, **{k: v for k, v in more.items() if k in ("kid", "prep", "outs", "O")}))
        return job.atts, job.gates

    def pool(n, msg, *want, gates=2, **more):
        atts, gts = n.batch([None] * len(want), gates, [(msg, w) for w in want], **more)
        return (*atts, *gts)

    def serves(n, a, **more):
        """Whether a batch that carries the K of this attempt goes on."""
        return n.first([n.true[a]["K"]], 0, **more).out is not None

    def stock(n, a, msg, kid=None): return stock(n.key(kid), n.true[a]["y"], msg, n.c["omega"])

    def low(n, a, gate, c, w1, kid=None):
        key = n.key(kid)
        return ((((Q - 1) // 2 - 16 * key.mv(n.true[a]["y"])).ravel() - w1) * pow(16, -1, Q) + times(c, key.s2, Q).ravel() + n.true[gate]["m", "G"]) % Q


class Talk(kit.Party):
    """The coordinator of one run. It adds messages, and takes off the streams of the keys that it holds. It plays the cheaters on its own view."""

    def __init__(t, n, blocks, gate, msg, O=None, S=None, to=None, kid=None, approve=True, each=None, lies=True, **more):
        super().__init__(n, "coordinator")
        t.n, t.kid, t.blocks, t.msg, t.log, t.held, t.raw, t.b, t.at, t.rounds, t.lies, t.noise, t.fix, t.all = n, kid or n.kid, blocks, msg, {}, {}, {}, 0, None, 0, lies, None, {}, {}
        O = O or tuple(range(1, n.c["T"] + 1)); S = S or O[:n.c["nS"]]
        for j in set(S) & set(n.h) if approve else (): n.h[j].approve(kid=t.kid, msg=msg)
        t.mu = more.pop("mu", message_rep(n.key(t.kid).pk, msg))
        r = dict(kid=t.kid, mu=t.mu, hM=H("message", msg), O=O, S=S, gate=gate, blocks=blocks, kept=None) | more
        t.hear({j: n.h[j].start(**r | (each or {}).get(j, {})) for j in sorted(set(to or O) & set(n.h))})

    def hear(t, sent):
        t.sent = {j: m for j, m in sent.items() if m}
        if not t.sent: t.stage = None; return
        lead = t.sent[max(t.sent)]; t.stage, t.runs, t.keep, t.now = lead["stage"], {j: m["run"] for j, m in t.sent.items()}, lead["keep"], {}
        t.rounds += t.stage != "approve"; t.all = t.runs | t.all
        if t.stage == "shift": t.g2 = lead["g"]
        for x in lead["places"]:
            ring, name, total, whole = RING[x["ring"]], x["name"], None, True
            for j, m in t.sent.items():
                y = next((y for y in m["places"] if y["name"] == name and y["val"] is not None), None)
                if y is None: continue
                v = t.raw[name, j] = y["val"] if t.noise not in (j, (j, name[1])) or name[0] != "z" else y["val"] * 0 if t.noise == j else (y["val"] + 1) % Q
                keys = [t.knows(j, m["run"], k) for k in y["needs"]] if j in m["keep"] else []
                if any(k is None for k in keys): whole = False
                elif keys: v = plus(ring, v, stream(ring, len(v), m["g"], y["shut"], j, keys), None, -1)
                total = v if total is None else plus(ring, total, v)
            t.log["sum", name] = (total, x, lead["g"])
            if total is None or not whole: continue
            t.log[name] = t.now[name] = total
            if x["kind"] == "lock": t.held[name] = total
            if x["kind"] == "link": t.held[("chain", name[1]), name[2]] = total
        for x in lead["places"]:      # a reverse lock shows its key beside marks that have shown, and then more places open
            (name, g), new = x["name"] if x["kind"] == "back" else (None, 0), False
            m = name and t.log.get(("mark", name[1], "w" if name[0] == "refused" else "y"))
            if m is not None and m.any() and (name, g) in t.log and (name, g) not in t.held:
                t.held[name, g] = K.mul(t.log[name, g], K.inv(K.total(GAM[:len(m)] * m[:, None].astype(U)))); new = True
            if new or x["kind"] == "link" and (("chain", x["name"][1]), x["name"][2]) in t.held and ("seen", x["name"]) not in t.log:
                t.log["seen", x["name"]] = True; t.rounds -= 1
                return t.hear(t.sent)

    def knows(t, j, run, k): return t.n.h[j].runs[run].own.get(k) if j in t.n.C and t.lies else (t.held | t.fix).get((k, j))
    def clear(t, a, x): return ("mark", a, x) in t.log and not t.log["mark", a, x].any()

    def passes(t, a):
        c = t.n.c
        if c["form"] == "three": return any(k in t.log and t.fair(k) and (t.lies or not t.keeps("eager pass") or t.true(k)) for k in (("z", a), ("band", a))) or all(("note", a, g) in t.log and not t.log["note", a, g].any() for g in t.keep)
        return t.clear(a, "y") and (c["form"] == "bare" or t.clear(a, "w"))

    def fair(t, k): return (t.log[k] < 2**14).all() if k[0] == "band" else (abs(centre(t.log[k])) < G1).all()

    def true(t, k):
        """Table D: Release verifies, or Band meets the range of u and the count."""
        key, join = t.n.key(t.kid), lambda n: np.concatenate([t.told[x] for x in sorted(x for x in t.told if x[:2] == (n, k[1]))])
        if k[0] == "z": return verify(key, t.encode(k[1]), t.msg)
        w1, T = word(join("top").reshape(4, -1)), join("T"); e = centre(times(sample_in_ball(challenge(t.mu, w1)), key.t0, Q).ravel())
        sure, doubt = count(t.n.c, t.n.f, T, e, w1); d = (T[doubt] - t.log[k]) % Q; u = d // 16
        return (d % 16 == 0).all() and (u >= 197).all() and (u <= G - 197).all() and sure.sum() + hints(u, e[doubt], w1[doubt]).sum() <= t.n.c["omega"]

    def step(t, change=None, to=None):
        """One reply. change may alter values and the word that goes with them."""
        block, then = t.blocks[t.b], None
        if t.stage == "approve":
            return t.hear({j: t.n.h[j].reply(run=t.runs[j], vals={"mac": np.bitwise_xor.reduce([m["macs"][j] for m in t.sent.values() if j in m["macs"]] + [np.zeros(32, np.uint8)])}, then=None) for j in t.sent if j in (to or t.sent)})
        if t.stage == "marks w": on = tuple(i for i, a in enumerate(block) if t.clear(a, "w")); then = ("on", on) if on else ("next",)
        if t.stage == "three": then = next((("pick", (t.b, i)) for i, a in enumerate(block) if t.passes(a)), ("next",))
        box = Box(then=then, now=t.now, stage=t.stage, vals={})
        if change: change(box)
        if box.then == ("next",) and t.b + 1 == len(t.blocks): return t.close()
        lead = t.sent[max(t.sent)]; want = lead["want"] | lead["more"].get(box.then and box.then[-1], {})
        vals = {k: box.vals.get(k, box.now.get(k, t.log.get(k, RING[ring].values(bytes(RING[ring].size(m)), m) * 0))) for k, (ring, m) in want.items()}
        if box.then and box.then[0] == "next": t.b += 1
        if box.then and box.then[0] == "pick": t.at = t.blocks[box.then[1][0]][box.then[1][1]]
        t.told = getattr(t, "told", {}) | vals
        t.hear({j: t.n.h[j].reply(run=t.runs[j], vals=vals, then=box.then) for j in t.sent if j in (to or t.sent)})

    def until(t, stage="end", change=None, to=None):
        while t.stage not in (stage, "end", None): t.step(change, to)
        return t

    def close(t):
        for j, run in t.all.items(): t.n.h[j].close(run=run)
        t.stage = None
        return t

    def prove(t, item, lock, to=None, key=None, run=None):
        return [t.n.h[g].prove(run=run or t.all[g], item=item, lock=lock, key=key or t.held.get((lock, g), K.zero(1)).tobytes()) for g in to or set(t.keep) & set(t.all) - t.n.C]

    def z(t, a=None): return centre(t.log["z", a or t.at].reshape(5, 256)) if ("z", a or t.at) in t.log else None

    def encode(t, a):
        z, key = t.z(a), t.n.key(t.kid)
        w1 = word(np.concatenate([t.told[k] for k in sorted(k for k in t.told if k[:2] == ("top", a))]).reshape(4, -1)).reshape(6, 256); ct = challenge(t.mu, w1)
        h = high_bits(key.mv(z) - times(sample_in_ball(ct), key.t1 << 13, Q)) != w1
        return sig_encode(ct, np.clip(z, -G1 + 1, G1), h) if h.sum() <= 55 else bytes(3309)

    def signature(t):
        if t.z() is None: return None
        sig = t.encode(t.at)
        return sig if not t.keeps("Verify") or verify(t.n.key(t.kid), sig, t.msg) else None


def verify(key, sig, msg):
    try: mldsa.MLDSA65PublicKey.from_public_bytes(key.pk).verify(sig, msg); return True
    except Exception: return False
