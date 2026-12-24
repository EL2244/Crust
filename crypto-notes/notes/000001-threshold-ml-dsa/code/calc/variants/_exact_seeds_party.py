"""Holders of proofs/yedoma.md in the forms beside the build. They take messages and make the tests of Tables A to C. The engine is ideal and lies in _exact_seeds_lead.py.

Batches and runs are generators, many at once: each yield is what the party enters for a round, and what comes back is the reply.
Tests by need() and keeps() have a row in the plays. Tests by must() are made with no play.
"""
import hashlib
import hmac

from _exact_seeds_values import *
from _fips204 import challenge, sample_in_ball
from _inputs_kit import H, Net, Party, Refused, step, xor

CUTS = dict(first=lambda L, U: next(d for d in L if d not in U), omit=lambda L, U: None if 1 in U else next(d for d in L if d not in U), inside=lambda L, U: L[0])
@lru_cache(None)
def cuts(name, N, f):
    """Whether the rule gives each other set a leader, and one that it lacks, for each set of leaders."""
    if name == "first" and f > 4: return True, True      # two sets of one size differ, so a first leader outside U exists
    sets = list(itertools.combinations(range(1, N + 1), f)); got = [(CUTS[name](L, U) in L, CUTS[name](L, U) not in U) for L in sets for U in sets if U != L]
    return all(a for a, _ in got), all(b for _, b in got)
def must(ok, why):
    if not ok: raise Refused(why)
once = lambda xs: len(set(xs)) == len(xs)
formatted = lambda ctx, m: bytes([0, len(ctx)]) + ctx + m
def mu_of(pk, M): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + M).digest(64)
def shaped(v, shape, under): return isinstance(v, np.ndarray) and v.shape == shape and v.min(initial=0) >= 0 and v.max(initial=0) < under
SPLIT = {3: dict(w=(1536, 26), K=(768, 17), F=(512, 15)), 0: dict(w=(1536, 26), F=(1280, 20))}


class Holder(Party):
    def __init__(s, net, j): super().__init__(net, j); s.profiles, s.setups, s.admitted, s.keys, s.approved, s.items, s.kept, s.seen, s.work, s.holds, s.salt = {}, {}, {}, {}, [], {}, {}, {}, {}, {}, None

    # ---- Table A
    @step("profile")
    def take_profile(s, profile):
        P = profile; N, f, M, T, C, parts = P["N"], P["f"], P["M"], P["T"], P["codes"], P["parts"]; more = P["further"]; every = [*C.items(), *more.items()]; led, c0 = any(form(c).lead for c in C.values()), P["ripple"]
        must(1 <= f <= 12 and 2 * f < T <= M <= N and all(len(x) >= M for x in P["lists"]) and f < P["nS"] <= T and (T > 3 * f or not P["flat"]) and all(form(c).seats <= M for c in C.values()) and all(form(c).seats <= N for c in more.values()) and not P["levers"], "sizes")
        must((P["opens"] or form(C["y"]).lead and form(C["x"]).lead) and 1 <= P["kappa"] <= min(M - 2 * f, f + 1) and (not c0 or form(C["y"]).lead) and ("top" not in P["packed"] or P["approval"]), "forms")
        must(P["kappa"] == 1 or all(any(set(A) <= set(X_) for A in P["anchors"]) for X_ in itertools.combinations(range(1, N + 1), M - f)), "anchors")
        must(all(x["late"][-1] == x["J"] and x["late"][0] == x["caps"][-1] and min(x["fan"]) > 1 and math.prod(x["fan"]) == len(x["blocks"]) for x in parts.values()) and parts["w"]["J"] >= 26, "slots")
        each, lacks = cuts(P["cut"], N, f)
        s.need(two_sets_meet=P["flag"] or T == M or 2 * T - M > f, approval_on_a_fixed_O=not P["approval"] or P["flag"] or T == M,
               packed_only_among_all=not P["packed"] or T == M,
               more_than_f_seats=all(form(c).lead or form(c).seats > f for _, c in every), rank=all(hides(c, f, 10 if k == "p" else 23) for k, c in every),
               Q_of_further_codes=all(top(c, 23) <= 126 if k == "y" else top(c, 10, 15) <= 19 for k, c in more.items()), Q_of_nonces=top(C["y"], 23) <= 126, Q_of_roundings=top(C["x"], 23) <= 63, Q_modulo_p=top(C["p"], 10, 1024) <= 19,
               one_ripple=not c0 or (f + 1) * 2**c0 + 8191 * (f + 1) + 8192 + f <= 2**20,
               each_set_in_a_group=each or not led, the_cut_serves_gates=each or led or P["family"] == "all", a_group_lacks_its_leader=lacks,
               parts=any({k: x["n"] for k, x in parts.items()} == {k: n for k, (n, _) in t.items()} and all(parts[k]["J"] >= J for k, (_, J) in t.items()) for t in SPLIT.values()),
               each_block_once=all(list(x["blocks"]) == list(range(x["n"] // 8)) for x in parts.values()), delta=sum(overflow(k, x["n"], x["fan"], x["caps"], x["late"]) for k, x in parts.items()) <= 2**-70 * 2 / 3,
               ten_bits=P["b"] == 10, field_of_an_index=P["cap"] <= 2**P["width"], least_coordinates=P["short"] >= 160)
        s.profiles[H(P)] = P
        return H(P)

    @step("name", "origin", "holders", "f", "pairs", "anchors")
    def store_setup(s, name, **x): s.setups[name] = x
    @step("key", "setup")
    def admit(s, key, setup):
        """From the caller. key is a kid, or the name of a profile before key generation."""
        must(setup in s.setups and (key in s.keys or key in s.profiles), "stored"); x, P = s.setups[setup], s.profiles[s.keys[key]["pf"] if key in s.keys else key]
        must(x["holders"] in P["lists"] and x["anchors"] in ((), tuple(A for A in P["anchors"] if set(A) <= set(x["holders"]))), "terms")
        s.need(own_origin=x["origin"] == "own", f_of_the_key=x["f"] == P["f"])
        s.admitted.setdefault(key, set()).add(setup)
        return True
    @step("kid", "context", "message")
    def approve(s, kid, context, message): must(len(context) < 256, "context"); s.approved.append((kid, context, message))
    @step("disk", "kept")
    def restart(s, disk, kept):
        for k in list(s.work): s.end(k)
        s.salt, s.seen, s.items, s.kept = None, {}, {} if s.keeps("restart drops items") else disk, {} if s.keeps("restart drops approvals") else kept
    @step("key", "setup")
    def new_salt(s, key, setup): s.salt, s.drawn = s.fresh(), (key, setup); return s.salt

    # ---- the steps on messages
    def go(s, name, value):
        try: out = s.work[name].send(value)
        except StopIteration as end: s.work.pop(name, None); return dict(end=end.value)
        except Refused: s.work.pop(name, None); raise
        if out.get("last"): s.end(name)
        return out
    def end(s, name):
        if name in s.work: s.work.pop(name).close()
    def begin(s, gen):
        name = next(gen); must(name not in s.work, "open"); s.work[name] = gen
        return s.go(name, None)
    @step("pf", "setup", "salts", "dealers")
    def keygen(s, **req): return s.begin(s.key_batch(req))
    @step("kid", "setup", "salts", "prep", "outs", "O", "new", "attempts", "gates", "dealers", "codes?", "b?")
    def request(s, **req): return s.begin(s.batch(req))
    @step("kid", "O", "S", "attempts", "gates", "kept", "message?", "mu?", "digest?", "program?", "wires?", "slots?", "b?", "short?")
    def start(s, **req): return s.begin(s.run(req))
    @step("name", "values")
    def reply(s, name, values): must(name in s.work, "in work"); return s.go(name, values)
    @step("name")
    def close(s, name): s.end(name)
    @step("item", "link")
    def drop(s, item, link):
        """link names the sender: 0 for the coordinator or the caller."""
        s.need(word_of_the_coordinator=link == 0); must(item in s.items, "held"); x = s.items[item]; a = item if x["kind"] == "attempt" else x["state"][1] if x["state"][0] == "bound" else None
        for g in [g for g in s.work if {item, a} & set(s.holds.get(g, ()))]: s.end(g)
        if a != item: s.items.pop(item, None)
        s.shut(a)

    def shut(s, a):
        """To close an attempt: it goes with its F. A K that is still bound to it goes if it is spent or none is carried, and is free if not."""
        x = s.items.pop(a, None)
        if not x: return
        s.items.pop(x["F"], None); K = s.items.get(x["K"])
        if K and K["state"] == ("bound", a):
            if K.get("spent") or not s.carries(x["kid"]): del s.items[x["K"]]
            else: K["state"] = "free"

    def carries(s, kid): return s.profiles[s.keys[kid]["pf"]]["carry"] or not s.keeps("no K outlasts its attempt")
    def named(s, req, targets, P, key):
        must(req["setup"] in s.setups and s.salt and s.drawn == (key, req["setup"]) and s.name in targets and once(targets) and len(req["salts"]) == len(targets) and req["salts"][targets.index(s.name)] == s.salt, "name")
        s.need(admitted_for_this_key=req["setup"] in s.admitted.get(key, ())); must(set(targets) <= set(s.setups[req["setup"]]["holders"]), "holders")
    def sources(s, req, prep, P, C):
        """The dealers, and the rules by which sources are formed."""
        d, n = req["dealers"], max([form(c).seats for c in C.values()] + [P["f"] + 1]); must(len(d) == n and set(d) <= set(prep), "dealers"); s.need(distinct_dealers=once(d))
        must(once(d[:P["f"] + 1]), "a seed that it holds")
        return dict(dealers=d, codes=C, cut=P["cut"], family=P["family"], f=P["f"], setup=req["setup"],
                    rules={r: s.keeps(r) for r in ("all sets without the dealer", "the group of a leader", "a fresh residue of the set", "the family of a gate", "fresh bits of the set")})

    def key_batch(s, req):
        must(req["pf"] in s.profiles, "profile"); P = s.profiles[req["pf"]]; everyone = tuple(range(1, P["N"] + 1)); s.named(req, everyone, P, req["pf"])
        C = {**P["codes"], **P["further"]}; pr = s.sources(req, everyone, P, C); rid, s.salt = H("name", req), None
        yield rid
        out = yield dict(pr, rid=rid, plus=8191 * (P["f"] == 1 and form(C["y"]).lead and not s.keeps("no 8191 in key generation"))); must(out, "Verdict"); kid = H("keyname", rid, out["pk"])
        s.keys[kid] = dict(out, pf=req["pf"]); s.admitted[kid] = {req["setup"]}
        return kid

    # ---- Table B
    def batch(s, req):
        must(req["kid"] in s.keys, "key"); kid, held = req["kid"], s.items; P = s.profiles[s.keys[kid]["pf"]]; prep, new, atts, f = req["prep"], req["new"], req["attempts"], P["f"]
        s.named(req, prep + req["outs"], P, kid); s.need(no_outsider=not req["outs"]); must(len(prep) == P["M"], "preparers")
        must((once(req["O"]) and len(req["O"]) == P["T"] and set(req["O"]) <= set(prep)) if P["flag"] and P["T"] < P["M"] else not req["O"], "O")
        own = s.keeps("program from the profile"); C, b = (P["codes"], P["b"]) if own else (req.get("codes", P["codes"]), req.get("b", P["b"])); must(0 <= b <= 10, "b")
        if own: req.pop("codes", None); req.pop("b", None)      # a copy that is dropped enters no hash
        pr = s.sources(req, prep, P, C); lead = () if P["opens"] else tuple(sorted(req["dealers"][:f]))
        kind = lambda x: None if x is None else new[x] if isinstance(x, int) else held[x]["kind"]
        used = [x for a in atts for x in a if x is not None]; old = [x for x in used if not isinstance(x, int)]
        must(max(len(atts), req["gates"], new.count("K"), new.count("F")) <= P["cap"] and set(new) <= set(P["parts"]) - {"w"} and once(used) and all(0 <= x < len(new) if isinstance(x, int) else x in held for x in used), "parts")
        must(all((kind(k), kind(x)) == tuple(y if y in P["parts"] else None for y in "KF") for k, x in atts), "kinds")
        must(all(held[x]["state"] == "free" or kind(x) == "K" and held[x]["state"][0] == "bound" and not held[x].get("spent") and s.carries(kid) for x in old), "free")
        must(all((held[x]["kid"], held[x]["prep"], set(held[x]["O"]), held[x]["lead"]) == (kid, prep, set(req["O"]), lead) for x in old), "record")
        must(all(held[x]["setup"] == req["setup"] for x in old), "set-up of a part")
        rid, s.salt = H("name", req), None
        yield rid
        for x in old:
            if held[x]["state"] != "free": a = held[x]["state"][1]; [s.end(g) for g in list(s.work) if a in s.holds.get(g, ())]; s.shut(a)
            if s.keeps("lock at Join"): held[x]["state"] = ("locked", rid)
        done = False
        try:
            D = yield dict(pr, rid=rid, kid=kid, key=s.keys[kid]["share"], parts=P["parts"], opens=P["opens"], ripple=P["ripple"], b=b, new=new, attempts=atts, gates=req["gates"], wires={x: held[x]["wires"] for x in old})
            must(shaped(D, (-(-1536 * len(atts) // form(C["x"]).k) * form(C["x"]).k * P["opens"],), Q), "form")
            out = yield dict(D=D, plus=8191 * (f == 1 and form(C["x"]).lead and s.keeps("plus 8191")), steps=f == 1 and (form(C["x"]).lead or not s.keeps("short steps for leaders only")), rows=[r for r in ["the row of D"] if s.keeps(r)])
            must(out, "Verdict"); done, g, ready = True, H("chain", rid, D), []; name = lambda x: (g, new[x], x) if isinstance(x, int) else x
            rec = lambda k, i, **more: dict(kind=k, state="free", kid=kid, setup=req["setup"], prep=prep, O=req["O"], rid=rid, index=i, lead=lead, wires=out[k, i], **more)
            for i, k in enumerate(new):
                if (k, i) in out: held[g, k, i] = rec(k, i)
            mine = lambda x: x is None or name(x) in held and (isinstance(x, int) or held[x]["state"] == ("locked", rid) or not s.keeps("pass acts on its own locks") or not s.keeps("lock at Join"))
            for i, (k, x) in enumerate(atts):
                if mine(k) and mine(x) and ("attempt", i) in out:
                    me = (g, "attempt", i); held[me] = dict(rec("attempt", i, K=name(k), F=name(x)), state="ready"); ready.append(me)
                    for y in (k, x):
                        if y is not None: held[name(y)]["state"] = ("bound", me)
                else:
                    for y in (x,) if s.carries(kid) else (k, x):
                        if y is not None and mine(y): held.pop(name(y))
            for x in old:
                if held.get(x, {}).get("state") == ("locked", rid): held[x]["state"] = "free"
            for i in range(req["gates"]): held[g, "gate", i] = rec("gate", i)
            return dict(attempts=ready, gates=[(g, "gate", i) for i in range(req["gates"])], parts=[(g, k, i) for i, k in enumerate(new) if held.get((g, k, i), {}).get("state") == "free"])
        finally:
            for x in () if done else old:
                if held.get(x, {}).get("state") != ("locked", rid): continue
                if s.keeps("fail drops"): del held[x]
                else: held[x]["state"] = "free"

    # ---- Table C
    def run(s, req):
        must(req["kid"] in s.keys, "key"); kid, held, O, S, atts, gates, me = req["kid"], s.items, req["O"], req["S"], req["attempts"], req["gates"], s.name
        key = s.keys[kid]; P = s.profiles[key["pf"]]; f, flat = P["f"], P["flat"]
        must(once(O) and len(O) == P["T"] and me in O and once(S) and len(S) == P["nS"] and set(S) <= set(O), "sets")
        must(1 <= len(gates) <= len(atts) <= P["at once"] and once(atts + gates) and all(held.get(a, {}).get("state") == "ready" for a in atts) and all(g in held and held[g]["kind"] == "gate" and held[g]["state"] == "free" for g in gates), "items")
        rec = [held[x] for x in atts + gates]; prep = rec[0]["prep"]; must(all(x["prep"] == prep and x["setup"] == rec[0]["setup"] for x in rec), "one list and set-up")
        s.need(kid_of_the_items=all(x["kid"] == kid for x in rec), O_inside_the_preparers=set(O) <= set(prep))
        fixed = set(O) >= set(prep) or P["flag"] and all(set(x["O"]) == set(O) for x in rec); must(fixed or not P["flag"], "fixed")
        pairs = s.setups[rec[0]["setup"]]["pairs"]
        share = (key["share"], 0 if s.keeps("points by number") else min(s.setups[rec[0]["setup"]]["holders"]) - 1)      # by rank, the points of a list with no gap move by this number
        whole = "message" in req; must(whole != ("mu" in req) and ("mu" in req) == ("digest" in req) and (whole or (len(req["mu"]), len(req["digest"])) == (64, 32)), "fields of the message")
        fields = (req["message"],) if whole else (req["mu"], req["digest"]); mu = mu_of(key["pk"], req["message"]) if whole else req["mu"]
        if me in S:
            mine = [(formatted(c, m), m) for k, c, m in s.approved if k == kid]
            if whole: must(any(req["message"] == M if s.keeps("context in the message") else req["message"].endswith(m) for M, m in mine), "approval")
            else:
                M = next((M for M, _ in mine if H("message", M) == req["digest"]), None); must(M, "approval")
                if s.keeps("mu from the approval"): mu = mu_of(key["pk"], M); s.need(copy_of_mu=mu == req["mu"])
        four = dict(kid=kid, fields=fields, O=set(O), S=set(S))
        if req["kept"] is not None:
            must(P["approval"], "kept"); s.need(own_test=req["kept"] in s.kept); old = s.kept.get(req["kept"]) or s.seen.get(req["kept"]); must(old, "kept")
            s.need(kid_of_the_approval=old["kid"] == kid, message_of_the_approval=old["fields"] == fields if s.keeps("a byte for the form") else b"".join(old["fields"]) == b"".join(fields), S_of_the_approval=old["S"] == four["S"])
            must(old["O"] == four["O"], "O of the approval")
        s.need(no_other_run="program" not in req, all_preparers_for_a_packed_run=not P["packed"] or set(O) >= set(prep), anchors_for_a_run=not P["packed"] or bool(s.setups[rec[0]["setup"]]["anchors"]))
        copy = lambda k, rule, own: (req.pop(k, None), own)[1] if s.keeps(rule) else req.get(k, own)      # a copy that is dropped enters no hash
        other, slots = copy("wires", "second sharings from the record", {}), copy("slots", "a point in its own slot", None)
        b, short = copy("b", "R from the profile", P["b"]), copy("short", "coordinates from the profile", P["short"]); must(0 <= b <= 10 and short >= 1 and all(x in held for x in other.values()), "form")
        g0, R, ahead = H("run", req), (f + 1) * (2**b - 1), req.get("program") == "ahead"
        yield g0
        s.holds[g0], s.seen[g0], view, Ks, spent, live, c, w1 = atts + gates, four, [g0], [held[a]["K"] for a in atts], [], list(atts), {}, {}
        for a in atts:
            if s.keeps("an attempt is taken") and not ahead: held[a]["state"] = ("taken", g0)      # a run ahead of the message leaves its attempt ready, here and at its close
        for g in gates:
            if s.keeps("lock of the gate"): held[g]["state"] = ("locked", g0)
        def wire(x): must(x in held, "held"); return held[x]["wires"]
        part = lambda a, x: wire(a) if x == "w" else (wire(a), wire(held[a][x]))[1]
        parts = lambda a: (wire(a), [x for x in "KF" if held[a][x]])[1]
        label = lambda a: (rec[0]["setup"], held[a]["rid"], held[a]["index"] % 2**P["width"])
        def send(*places, last=False):
            e = yield dict(name=g0, view=view[0], places=list(places), last=last); must(isinstance(e, list) and len(e) == len(places), "form")
            for (kind, a, x, t, _), v in zip(places, e):
                J = P["parts"].get(x, {}).get("J")
                must(isinstance(v, bool) if kind == "check" else shaped(v, *{"top": ((1536,), 16), "low": ((1536,), Q), "band": ((len(t.get("D", ())),), Q), "shift": ((J,), p), "mark": ((J,), 2)}.get(kind) or ((J, t["rows"]), p)), "form")
            view[0] = H("chain", view[0], [v if t[0] != "check" else None if s.keeps("sums stay out of the chain") else ("toward", me) for v, t in zip(e, places)]); return e
        few = lambda k: ("packed", O, P["kappa"], prep if s.keeps("covers over the preparers") else O) if k in P["packed"] else ("panels", O, f + 1)      # last: the parties whose sets give the covers (C5 of proofs/exact-on-slots.md)
        kept_ = lambda k, a, x: (k, a, x, dict(S=part(a, x), key=share, c=c.get(a), label=label(a), rows=P["parts"][x]["n"] >> P["parts"][x]["digits"][0] if k == "fetch" else 256), few(k) if k in P["packed"] else ("all", O))
        fetch, shift = (lambda a, x: kept_("fetch", a, x)), (lambda a, x: ("shift", a, x, dict(S=part(a, x), key=share, c=c[a], label=label(a), flat=flat), ("all", O)))
        marks = lambda todo, v: [("mark", a, x, dict(S=part(a, x), v=e), ("all", O)) for (a, x), e in zip(todo, v)]
        rows = lambda a, *xs: [(k, a, x) for x in xs for k in ("fetch", "shift", "mark")]
        check = lambda a, n, r, left=(): ("check", a, n, dict(rows=r, short=short, label=label(a), left={x: part(a, x) for x in left if not flat}, ahead=ahead), ("all", O))
        nonce_ = lambda a, packed: {x: wire(other.get(x) if packed and x in other else held[a][x]) for x in parts(a)}
        def sift(todo, m):
            for a in {a for (a, _), e in zip(todo, m) if e.any()}: live.remove(a); s.shut(a)
            if not live: raise Refused("marks")
        def spend():
            for a in live:
                if "K" in parts(a): K = held.get(held[a]["K"], {}); s.need(K_bound=K.get("state") == ("bound", a) and not K.get("spent")); must(K, "held"); K["spent"] = True
        def mark_gate(g):
            must(g in held, "held"); s.need(gate_still_locked=held[g]["state"] == (("locked", g0) if s.keeps("lock of the gate") else "free")); held[g]["state"] = "spent"; spent.append(g)
        late, several = flat and (P["flag"] or not s.keeps("late mark only with the flag")), len(atts) > 1
        try:
            if ahead:
                yield from send(kept_("turn", atts[0], "w")); ok, = yield from send(check(atts[0], 1, [("turn", atts[0], "w")], "w")); return ok
            if P["approval"] and req["kept"] is None:
                mac = lambda j, v: H("approve", pairs[v if j == me else j], g0 if s.keeps("g0 in the MAC") else None, (j, v) if s.keeps("ends in the MAC") else None)
                got = yield dict(name=g0, macs={v: mac(me, v) for v in O if v != me and me in S}); want = bytes(32)
                for j in set(S) - {me}: want = xor(want, mac(j, me))
                must(isinstance(got, bytes) and len(got) == 32, "form"); s.need(test_of_the_sum=hmac.compare_digest(got, want)); s.kept[g0] = four
                if not s.keeps("sums stay out of the chain"): view[0] = H("chain", view[0], got)
            fewer = fixed or not s.keeps("Top from all of a free O")
            e = yield from send(*[("top", a, "w", dict(w=wire(a)), ("all", O) if not fewer else few("top") if P["approval"] else ("all", S)) for a in atts])
            ct = {a: challenge(mu, v) for a, v in zip(atts, e)}; w1.update(zip(atts, e)); c.update({a: sample_in_ball(ct[a]) for a in atts})
            on = lambda xs: [(a, x) for a in live for x in (parts(a) if xs == "KF" else xs)]
            if not flat:
                for stage in ("w", "KF"):
                    if stage == "KF": spend()
                    todo = on(stage); yield from send(*[fetch(*t) for t in todo]); v = yield from send(*[shift(*t) for t in todo]); sift(todo, (yield from send(*marks(todo, v))))
            else:
                todo = on("w"); v = yield from send(*[shift(*t) for t in todo]); sift(todo, (yield from send(*marks(todo, v))))
                spend(); todo = on("KF"); v = yield from send(*[shift(*t) for t in todo], *[fetch(a, "w") for a in live])
                if several: sift(todo, (yield from send(*marks(todo, v), *[fetch(*t) for t in todo])))
                else:
                    if not late: mark_gate(gates[0])
                    m = yield from send(*marks(todo, v), check(atts[0], 1, [("top", atts[0], "w")] + rows(atts[0], "w"))); sift(todo, m); must(m[-1], "check 1")
            for a, g in zip(list(live), gates):
                later = rows(a, *parts(a)) if flat and not several else []
                if not later:
                    if not late: mark_gate(g)
                    ok, = yield from send(check(a, 1, [("top", a, "w")] + rows(a, "w", *parts(a)), ["w", *parts(a)])); must(ok, "check 1")
                if late: mark_gate(g)
                packed = "low" in P["packed"]
                V = (yield from send(("low", a, "w", dict(x=wire(other.get("x", a)) if packed else None, y=None if packed else nonce_(a, False), gate=wire(g), key=share, c=c[a], w1=w1[a]), few("low")), *[fetch(a, x) for x in parts(a) if later]))[0]
                e0 = centre(times(c[a], key["t0"]).ravel()); lo, hi = hints(np.maximum(V - R, 197), e0, w1[a]), hints(np.minimum(V, G - 197), e0, w1[a])
                if V.min() < 197 or V.max() > G - 197 + R or (lo & hi).sum() > P["omega"]: s.shut(a); continue
                ok, = yield from send(check(a, 2, [("low", a, "w")] + later)); must(ok, "check 2")
                if (lo | hi).sum() > P["omega"]:
                    D = np.nonzero(lo ^ hi)[0]; m, = yield from send(("band", a, "w", dict(gate=wire(g), D=D), ("panels", O, f + 1)))
                    if m.max(initial=0) > R or (lo & hi).sum() * s.keeps("sure places after Band") + hints(V[D] - m, e0[D], w1[a][D]).sum() > P["omega"]: s.shut(a); continue
                    ok, = yield from send(check(a, 3, [("band", a, "w")])); must(ok, "check 3")
                s.kept.pop(req["kept"] or g0, None)
                yield from send(("release", a, "w", dict(y=nonce_(a, packed), key=share, c=c[a], slots=slots if packed else None), few("low")), last=True)
        finally:
            own = s.keeps("close acts on its own locks")
            for a in () if ahead else atts:
                if held.get(a, {}).get("state") in (("taken", g0), "ready"): s.shut(a)
            for K in () if own else Ks:
                if K in held and not held[K].get("spent"): held[K]["state"] = "free"
            for g in gates:
                if g in spent: held.pop(g, None)
                elif held.get(g, {}).get("state") == ("locked", g0): held[g]["state"] = "free"
            s.holds.pop(g0, None)
