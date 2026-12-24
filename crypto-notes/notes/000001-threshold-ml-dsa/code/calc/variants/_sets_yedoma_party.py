"""Holders of proofs/other-sets-yedoma.md. They take messages and make the tests of Tables A to D. The engine is ideal and lies in _sets_yedoma_lead.py.

Key generation, batches and runs are generators: each yield is what the party enters for a round, and what comes back is the reply.
Tests by need() and keeps() have a name, under which a play drops them. Tests by must() always run.
"""
import hashlib

from _inputs_kit import H, Net, Party, Refused, step
from _sets_yedoma_values import *

def must(ok, why):
    if not ok: raise Refused(why)
once = lambda xs: len(set(xs)) == len(xs)
def mu_of(pk, m): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([0, 0]) + m).digest(64)
def shaped(v, shape, under): return isinstance(v, np.ndarray) and v.shape == shape and v.min(initial=0) >= 0 and v.max(initial=0) < under
DELTA = {44: 2**-71.59, 87: 2**-70.56, 65: 2**-70 * 2 / 3}


class Holder(Party):
    def __init__(s, net, j): super().__init__(net, j); s.P, s.key, s.approved, s.items, s.work, s.holds, s.closed, s.salt = None, None, [], {}, {}, {}, {}, None

    # ---- Table A
    @step("profile")
    def take_profile(s, profile):
        R = profile; name, N, f, parts = R["set"], R["N"], R["f"], R["parts"]; P = par(name); c0 = R["ripple"]; lists = list(R["codes"].items())
        must(R["column"] in {44: ("lean", "as specified"), 87: ("large",), 65: ("65",)}[name] and all(2 * f < M <= N for M, _ in lists) and (R["robust"] or len(lists) == 1) and (N > 3 * f or not R["flat"] and not R["robust"]), "sizes")
        must(all(x["late"][-1] == x["J"] and math.prod(x["fan"]) * 8 == x["n"] for x in parts.values()) and all(form(c, Q).seats <= M and (form(c, Q).lead or form(c, Q).seats > f) for M, C in lists for c in C.values()), "trees")
        every = [C for _, C in (lists if s.keeps("each M") else lists[:1])]; must(all(hides(C[k], f, Q) for C in every for k in "yx"), "rank")
        s.need(parts={k: x["n"] for k, x in parts.items()} == {k: x[0] for k, x in P.parts.items()} and all(parts[k]["J"] >= x[1] and parts[k]["digits"] == x[2:] for k, x in P.parts.items()),
               delta=sum(overflow(name, k, x["n"], x["fan"], x["caps"], x["late"]) for k, x in parts.items()) <= DELTA[name if s.keeps("delta of the set") else 65], bits_of_a_gate=R["b"] == P.b,
               rank_modulo_p=all(hides(C["p"], f, P.p) for C in every), Q_modulo_q=all(top(C["y"], Q) <= (30 if name == 44 else 126) and top(C["x"], Q) <= (30 if name == 44 else 63) for C in every),
               Q_modulo_p=all(top(C["p"], P.p, MORE[name]["w"]) <= 19 for C in every), one_ripple=not c0 or (f + 1) * 2**c0 + 8191 * (f + 1) + 8192 + f <= 2**P.nb, least_coordinates=R["short"] >= COLUMNS[R["column"]][2])
        s.P = R
        return True
    @step("message")
    def approve(s, message): s.approved.append(message)
    @step()
    def new_salt(s): s.salt = s.fresh(); return s.salt

    def go(s, name, value):
        try: out = s.work[name].send(value)
        except StopIteration as end: s.work.pop(name, None); return dict(end=end.value)
        except Refused: s.work.pop(name, None); raise
        if out.get("last"): s.end(name)
        return out
    def end(s, name):
        if name in s.work: s.work.pop(name).close()
    def begin(s, gen): name = next(gen); must(name not in s.work, "open"); s.work[name] = gen; return s.go(name, None)
    @step("salts")
    def keygen(s, **req): return s.begin(s.key_batch(req))
    @step("kid", "salts", "prep", "dealers", "attempts", "gates")
    def request(s, **req): return s.begin(s.batch(req))
    @step("kid", "O", "message", "attempts", "gates", "t0?")
    def start(s, **req): return s.begin(s.run(req))
    @step("name", "values")
    def reply(s, name, values): must(name in s.work, "in work"); return s.go(name, values)
    @step("name")
    def close(s, name): s.end(name)

    def key_batch(s, req):
        R = s.P; must(R and s.salt and req["salts"][s.name - 1] == s.salt, "name"); P, rid, s.salt = par(R["set"]), H("name", R, req), None; c = P.nw + P.ny
        lines = -(-(c + (61 * c // 448 + 5 * math.isqrt(c) // 2 if s.keeps("counts of item 6") else c // 16 + 3 * math.isqrt(c) // 2) + 8) // 7); n = 7 * lines; pairs = n + n // 5 + 3 * math.isqrt(n) + 8
        yield rid
        flags = yield dict(rid=rid, pairs=pairs, own=s.keeps("a bit for each candidate")); must(shaped(flags, (pairs,), Q), "form")
        kept = np.nonzero(flags != 1)[0][:n]; s.need(a_flag_is_a_bit=flags.max() <= 1, enough_candidates=len(kept) == n)
        out = yield dict(rid=rid, kept=kept, n=n, codes=R["codes"][R["N"]], row=s.keeps("the row of a flag"), span=21 if s.keeps("21 digits") else 20, less=5 if s.keeps("h less 5") else 7); must(out, "Verdict")
        s.key = dict(out, kid=H("keyname", rid, out["pk"]))
        return s.key["kid"]

    # ---- Table B
    def shut(s, a, keep=False):
        """To close an attempt: it goes with its F, and a K that is still bound to it goes if it is spent and is free if not."""
        x = s.items.pop(a, None)
        if not x: return
        if x["F"] in s.items and s.keeps("a close erases F"):
            if keep: s.items[x["F"]]["state"] = "kept"
            else: del s.items[x["F"]]
        K = s.items.get(x["K"])
        if K and (K["state"] == ("bound", a) or not s.keeps("own bindings")):
            if K.get("spent"): del s.items[x["K"]]
            else: K["state"] = "free"

    def batch(s, req):
        R, held, prep, atts = s.P, s.items, req["prep"], req["attempts"]; P, f = par(R["set"]), R["f"]
        must(s.key and req["kid"] == s.key["kid"] and s.salt and len(prep) in R["codes"] and once(prep) and s.name in prep and req["salts"][prep.index(s.name)] == s.salt and once(req["dealers"]) and set(req["dealers"]) <= set(prep), "name")
        old = [x for a in atts for x in a if x]; must(once(old) and all(x in held and held[x]["kind"] in ("K", "F") and held[x]["prep"] == prep for x in old) and max(len(atts), req["gates"]) <= 64, "parts")
        s.need(kind_of_a_part=all(held[x]["kind"] == k for a in atts for k, x in zip("KF", a) if x))
        must(all(held[x]["state"] == "free" or held[x]["kind"] == "F" or held[x]["state"][0] == "bound" and not held[x].get("spent") for x in old), "free"); s.need(a_taken_F=all(held[x]["state"] == "free" for x in old if held[x]["kind"] == "F"))
        C = R["codes"][len(prep)]; low = 5 if P.p == 509 and (top(C["p"], P.p) <= 8 or not s.keeps("window by Q")) else 6; plus = f == 1 and form(C["x"], Q).lead; rid, s.salt = H("name", req), None
        yield rid
        s.carried = old
        for x in old:
            if held[x]["state"] != "free" and held[x]["kind"] == "K": a = held[x]["state"][1]; [s.end(g) for g in list(s.work) if a in s.holds.get(g, ())]; s.shut(a)
            held[x]["state"] = ("locked", rid)
        done = False
        try:
            out = yield dict(rid=rid, codes=C, dealers=req["dealers"], key=s.key["share"], attempts=atts, gates=req["gates"], wires={x: held[x]["wires"] for x in old}, plus=plus, window={4: low, 5: low, 6: 6 if s.keeps("six hidden bits") else low},
                             trim=s.keeps("zone of p values"), absorb={k: Y.absorb(P if s.keeps("constant of a mask") else par(65), k) for k in "wy"})
            must(out, "Verdict"); done, g, ready = True, H("chain", rid), []
            for i, a in enumerate(atts):
                names = [x or (g, k, i) for k, x in zip("KF", a)]
                if ("attempt", i) not in out: [held.pop(x) if held[x]["kind"] == "F" else held[x].update(state="free") for x in a if x]; continue
                me = (g, "attempt", i); held[me] = dict(kind="attempt", state="ready", prep=prep, wires=out["attempt", i], K=names[0], F=names[1], names=names_of(top(C["x"], Q), plus) if P.name == 44 else None, label=(rid, i)); ready.append(me)
                for k, x, y in zip("KF", a, names):
                    if k in R["parts"]: held[y] = dict(held[x] if x else dict(kind=k, prep=prep, wires=out[k, i]), state=("bound", me))
            for i in range(req["gates"]): held[g, "gate", i] = dict(kind="gate", state="free", prep=prep, wires=out["gate", i])
            s.newest = names_of(top(C["x"], Q), plus)
            return dict(attempts=ready, gates=[(g, "gate", i) for i in range(req["gates"])])
        finally:
            for x in () if done else old: held.pop(x, None)

    # ---- Table C
    def third(s, ct, t0): P = par(s.P["set"]); return abs(centre(times(P.S.sample_in_ball(ct), t0))).max() < s.P["bound"]
    def run(s, req):
        R, held, O, atts, gates = s.P, s.items, req["O"], req["attempts"], req["gates"]; P, f, flat, robust = par(R["set"]), R["f"], R["flat"], R["robust"]; S_, G, four = P.S, P.G, P.name == 44
        must(s.key and req["kid"] == s.key["kid"] and req["message"] in s.approved and once(O) and len(O) > (3 if flat else 2) * f and s.name in O and 1 <= len(gates) <= len(atts) <= 8 and once(atts + gates), "request")
        must(all(held.get(a, {}).get("state") == "ready" for a in atts) and all(held.get(g, {}).get("kind") == "gate" and held[g]["state"] == "free" for g in gates) and all(set(O) <= set(held[x]["prep"]) and (robust or set(O) == set(held[x]["prep"])) for x in atts + gates), "items")
        t0 = (req.pop("t0", None), s.key["t0"])[1] if s.keeps("own t0") else req.get("t0", s.key["t0"]); must(t0.shape == s.key["t0"].shape and abs(t0).max() <= 4096, "form")
        g0, mu, Rr, beta = H("run", req), mu_of(s.key["pk"], req["message"]), (f + 1) * (2**R["b"] - 1), S_.BETA if s.keeps("beta of the set") else 78
        yield g0
        s.holds[g0], live, spent, c, w1, refused, facts, open_, rec, view = atts + gates, list(atts), [], {}, {}, {}, [], {a: [] for a in atts}, {a: dict(held[a]) for a in atts}, [g0]
        for a in atts: held[a]["state"] = ("taken", g0)
        for g in gates: held[g]["state"] = ("locked", g0)
        def wire(x): must(x in held, "held"); return held[x]["wires"]
        part = lambda a, x: wire(a) if x == "w" else wire(held[a][x]); d = COLUMNS[R["column"]][0]
        def send(*places, last=False):
            e = yield dict(name=g0, view=view[0], places=list(places), last=last); must(isinstance(e, list) and len(e) == len(places), "form")
            for (kind, a, x, t), v in zip(places, e):
                lay = R["parts"].get(x, {}); J = lay.get("J")
                must(isinstance(v, bool) if kind == "check" else shaped(v, *{"top": ((P.nw,), 2**S_.W1BITS), "low": ((P.nw,), Q), "band": ((len(t.get("D", ())),), Q), "shift": ((J,), P.p), "mark": ((J,), 2)}.get(kind) or ((J, lay["n"] >> lay["digits"][0]), P.p)), "form")
                if kind != "check": open_[a].append((kind, a, x))
            view[0] = H("chain", view[0], [v for v, t in zip(e, places) if t[0] != "check"]); return e
        def read(a, x):
            low = four and x == "w"; J = R["parts"][x]["J"]
            return dict(S=part(a, x), key=s.key["share"], c=c[a], label=(held[a]["label"], x if s.keeps("positions by part") else stage[x]), times=11 if low and s.keeps("eleven in Fetch") else 1, less=(w1[a] >> 2) * (low and s.keeps("a quarter of w1")),
                        flat=flat, size=-(-J // -(-J // d)) if s.keeps("columns of a dot") else J)
        one, two = [x for x in "wF" if x in R["parts"]], ["K"]; stage = dict(w=0, F=0, K=1)
        fetch, shift = (lambda a, x: ("fetch", a, x, read(a, x))), (lambda a, x: ("shift", a, x, read(a, x)))
        marks = lambda todo, v: [("mark", a, x, dict(S=part(a, x), v=e, beta=beta, inv=pow(11, -1, P.p) if four and x == "w" and s.keeps("inverse of 11") else 1, rows=18 if four and x == "w" and s.keeps("18 rows") else 3)) for (a, x), e in zip(todo, v)]
        def check(a, n, but=()):
            rows = [r for r in open_[a] if r[2] not in but]; open_[a] = [r for r in open_[a] if r[2] in but]
            return ("check", a, n, dict(rows=rows, short=R["short"], top=2**S_.W1BITS - 1 if s.keeps("six rows of Top") else 15))
        def out(a, audit=True, third=False):
            live.remove(a); refused[a] = audit
            if third and not s.keeps("a drop frees nothing") and held.get(held[a]["K"], {}).get("state") == ("bound", a) and not held[held[a]["K"]].get("spent"): held[held[a]["K"]]["state"] = "free"
        def sift(todo, v, m):
            facts.append(v[:len(todo)])
            for a in {a for (a, _), e in zip(todo, m) if e.any()}: out(a)
            if not live: raise Refused("marks")
            facts.append([not e.any() for e in m[:len(todo)]])      # a reply that closes the run gives no fact
        def spend():
            for a in live: K = held.get(held[a]["K"], {}); s.need(K_bound=K.get("state") == ("bound", a) and not K.get("spent")); must(K, "held"); K["spent"] = True
        def mark_gate(g): must(held.get(g, {}).get("state") == ("locked", g0), "gate"); held[g]["state"] = "spent"; spent.append(g)
        on, several = (lambda xs: [(a, x) for a in live for x in xs]), len(atts) > 1
        try:
            e = yield from send(*[("top", a, "w", dict(w=wire(a))) for a in atts])
            for a, v in zip(atts, e):
                if four:
                    up = np.array(held[a]["names"] if s.keeps("table of the batch") else s.newest)[v >> 2]
                    if up.min() < 0 and s.keeps("a name"): refused.update(dict.fromkeys(atts, s.keeps("refused in round 1"))); raise Refused("a name")
                    v = (v & 3) + 4 * np.maximum(up, 0)
                w1[a] = v
            ct = {a: S_.challenge(mu, w1[a]) for a in atts}; c.update({a: S_.sample_in_ball(ct[a]) for a in atts})
            for a in atts:
                if four and s.keeps("third test") and not s.third(ct[a], t0): out(a, s.keeps("refused in round 1"), True)
            if not live: raise Refused("third test")
            facts.append([ct[a] for a in atts])
            if not flat:
                for xs in (one, two):
                    if xs is two: spend()
                    todo = on(xs); yield from send(*[fetch(*t) for t in todo]); v = yield from send(*[shift(*t) for t in todo]); sift(todo, v, (yield from send(*marks(todo, v))))
            else:
                todo = on(one); v = yield from send(*[shift(*t) for t in todo]); sift(todo, v, (yield from send(*marks(todo, v))))
                spend(); todo = on(two); v = yield from send(*[shift(*t) for t in todo], *[fetch(*t) for t in on(one)])
                if several: sift(todo, v, (yield from send(*marks(todo, v), *[fetch(*t) for t in todo])))
                else: mark_gate(gates[0]); m = yield from send(*marks(todo, v), check(atts[0], 1, "K" if s.keeps("F under check 1") else "KF")); sift(todo, v, m); must(m[-1], "check 1")
            for a, g in zip(list(live), gates):
                later = flat and not several
                if not later: mark_gate(g); ok, = yield from send(check(a, 1)); must(ok, "check 1")
                y = lambda: [wire(held[a][x]) for x in "KF" if x in R["parts"]]; y()      # Low and Release each read the parts of the nonce
                V = (yield from send(("low", a, "w", dict(x=wire(a), gate=wire(g), key=s.key["share"], c=c[a], w1=w1[a])), *[fetch(a, "K")] * later))[0]
                e0 = centre(times(c[a], t0).ravel()); lo, hi = hints(np.maximum(V - Rr, S_.BETA + 1), e0, w1[a], G), hints(np.minimum(V, G - S_.BETA - 1), e0, w1[a], G)
                if V.min() <= S_.BETA or V.max() > G - S_.BETA - 1 + Rr or (lo & hi).sum() > R["omega"]: out(a); continue
                ok, = yield from send(check(a, 2)); must(ok, "check 2")
                if (lo | hi).sum() > R["omega"]:
                    D = np.nonzero(lo ^ hi)[0]; m, = yield from send(("band", a, "w", dict(gate=wire(g), D=D)))
                    if m.max(initial=0) > Rr or (lo & hi).sum() + hints(V[D] - m, e0[D], w1[a][D], G).sum() > R["omega"]: out(a); continue
                    ok, = yield from send(check(a, 3)); must(ok, "check 3")
                yield from send(("release", a, "w", dict(y=y(), key=s.key["share"], c=c[a])), last=True)
        finally:
            if robust: s.closed[g0] = dict(atts=atts, refused={a for a, x in refused.items() if x}, rows=open_, facts=facts, after=[a for a in atts if facts and (not four or s.third(ct[a], t0))], audited=set())
            for a in atts: s.shut(a, robust)
            for g in gates:
                if g in spent: held.pop(g, None)
                elif held.get(g, {}).get("state") == ("locked", g0): held[g]["state"] = "free"
            s.holds.pop(g0, None)

    # ---- Table D
    @step("name", "attempt")
    def audit(s, name, attempt):
        must(name in s.closed and attempt in s.closed[name]["refused"] - s.closed[name]["audited"], "audit"); s.closed[name]["audited"].add(attempt)
        return [r for r in s.closed[name]["rows"][attempt] if r[2] != "F" or s.keeps("an audit reads F")]
    @step("name")
    def account(s, name): must(name in s.closed, "account"); x = s.closed[name]; return dict(atts=x["atts"], facts=x["facts"], after=x["after"])
    @step("atts", "facts")
    def build(s, atts, facts):
        """The attempts that go on after Top, as a holder forms them from a story. It tests the form of the facts of the first stage."""
        P = par(s.P["set"]); must(not facts or len(facts[0]) == len(atts) and all(len(x) == P.S.CT for x in facts[0]), "facts")
        live = [a for a, x in zip(atts, facts[0] if facts else ()) if s.P["set"] != 44 or not s.keeps("third test on facts") or s.third(x, s.key["t0"])]; J = [s.P["parts"][x]["J"] for _ in live for x in "wF"]
        must(all(len(x) == len(J) for x in facts[1:3]) and all(shaped(v, (n,), P.p) for x in facts[1:2] for v, n in zip(x, J)), "form of facts")
        return live
    @step("number")
    def residue(s, number):
        """Part, vector and place of carried residues of the last batch that it has joined, with f leaders."""
        n = s.P["parts"]["K"]["n"]; v, at = divmod(number, n if s.keeps("stride") else 768); i, v = divmod(v, 1 + s.P["f"]); must(number.min(initial=0) >= 0 and i.max() < len(s.carried) and at.max() < n, "row")
        return i, v, at
