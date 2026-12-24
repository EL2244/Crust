"""Robust Serac (proofs/serac-robust.md): parties that take messages, at full size, the plays of Table 2, and one on the account of a word before its reveal.

Run:  python3 names_serac_inputs.py   (four to seven minutes)

The parties and the plays on Tables A to E are in the modules _names_serac_parties*.py. Set-up, key generation, the gates of batches but one kept place, folds, the KEM,
links and the signatures of holders are ideal. Parallel copies stand for check rings, floats for Gaussians and 40 sums for the 64 of (A3), and a batch has four indices.
Honest runs sign for OpenSSL's verifier. Unless a play says otherwise there are four holders, of which holder 3 is corrupt beside a lying coordinator.
On Table F the coordinator is honest and holder 2 lies (holder 3 on salts, and nobody on drops), or a judge is shown a certificate against an honest holder.
An idle row drops a rule that Table 2 does not list alone. Its plays repeat a move of the table, or only ask a step out of turn and have no goal, so it is no evidence on its rule.
"""
from _names_serac_parties_plays_sign import *

BIG, MSG = 600000, [b"m%d" % i for i in range(40)]
def bump(x, at=0, by=1): y = x.copy().reshape(-1); y[at] = y[at] ^ 1 if x.dtype == np.uint8 else y[at] + by; return y.reshape(x.shape)
def one(d, by=1): k = next(iter(d)); return d | {k: bump(d[k], 0, by)}
big = lambda m, x=None: bump(m, 5, BIG) % q
def kernel(rows, m):
    """A nonzero vector that all rows send to zero, modulo a prime or a power of two."""
    n = len(rows); a = rows[:, :n + 40].astype(object if m == q else np.int64) % m; piv = []
    for i in range(n):
        col = next((k for k in range(a.shape[1]) if k not in piv and a[i, k] % (2 if m != q else m)), None)
        if col is None: a[i] = 0; piv.append(None); continue
        a[i] = a[i] * pow(int(a[i, col]), -1, m) % m; t = a[:, col].copy(); t[i] = 0; a = (a - t[:, None] * a[i]) % m; piv.append(col)
    free = next(k for k in range(a.shape[1]) if k not in piv); v = np.zeros(rows.shape[1], np.int64); v[free] = 1
    for i, col in enumerate(piv):
        if col is not None: v[col] = -int(a[i, free]) % m
    return v
def centre(change):
    def move(m, x): x.e["a"] = (x.e["a"] + change(x)) % R17; return noise(x.p, x.rid, x.a, x.j, x.e["kappa"], x.e["a"])
    return move
def other_key(m, x): x.e["kappa"] = bump(x.e["kappa"]); return noise(x.p, x.rid, x.a, x.j, x.e["kappa"], x.e["a"])
def hidden_response():
    s = {}
    def move(m, x): a = x.c.att[x.msg["al"]]; s["d"] = kernel(weigh("q", 3, 1280, (a["vx"], b"")), q) * BIG % q; return (m + s["d"]) % q
    return {"respond": move, "sent": lambda m, x: (m + s["d"]) % q}
def cells(m, x): return m | dict(cells=tuple((v + 3) % 2**r for v in m["cells"]))
def low_part(m, x): al = x.msg["al"]; return m | dict(low=(x.c.H[x.j].att[al]["dj"] - x.c.att[al]["b"]["got"][x.j]["cells"][al[1]] * OM) % q)
false_low, false_z = {"stage": lambda m, x: {k: (v + BIG) % q if k != "D" else v for k, v in m.items()}}, {"respond": big, "sent": big}
false_entry = {n + " value": lambda m, x: m | {"B": bump(m["B"], x.j)} for n in ("slow", "refusals")}
def explain(m, x):
    if x.msg.get("what", "  ")[0] != "pads": return m
    l = next(iter(m)); s = x.c.__dict__.setdefault("lied", {}); s[x.j] = (m[l] + BIG * (1 if x.j < l else -1)) % q; return m | {l: s[x.j]}
def signs_lie(m, x):
    k = x.msg; a = x.c.H[x.j].att.get(k.get("al")); O, ring, n, lab = a["pads"][k["place"]] if a else (0, "q", 4, ("pad", 1, k["rid"])); v = x.c.lied[x.j]
    return v, x.c.H[x.j].sign(x.c.kid, "claim", dispute(x.c.net, k["rid"], tuple(sorted((x.j, k["other"]))), ring, n, whole_label(lab, x.j, k["other"])), v)
fit_sketch = lambda m, x: (lambda l: m | {l: (m[l] + (1 if x.j < l else -1) * BIG * x.w[:, 5]) % q})(next(iter(m)))
def bent_line(m, x):      # the point on the line through its false key and the point of holder 1, which it computes from the true key
    if x.msg["what"] != ("pair", 1, 2): return m
    k = x.c.H[2].att[x.msg["al"]]["keys"][1]; return through(B, {0: bump(k), 1: through(B, {0: k, 2: m}, 1)}, 2)
def true_sketch():
    s = {}
    def sketch(m, x):
        if hasattr(x, "w"): s.update(m); return fit_sketch(m, x)
        return m
    def sign(m, x): a, l = x.c.att[x.msg["al"]], x.msg["other"]; h = x.c.H[x.j]; return s[l], h.sign(x.c.kid, "sketch", pair_digest(x.c.net, x.c.kid, x.j, l, a["vx"], h.att[x.msg["al"]]["dl"]), s[l])
    return false_z | {"sketch": sketch, "sign_sketch": sign}
LIES = {
    "single points fit": lambda: {"opening": lambda m, x: m | dict(keys=m["keys"] | {1: bump(m["keys"][1])}) if 1 in m["keys"] else m, "single": bent_line}, "signed sketch as sent": true_sketch,
    "forms": lambda: {"first": lambda m, x: m | dict(cells=tuple(v + 3 + 3 * (q - 1) for v in m["cells"]))}, "reveals open": lambda: {"reveal": lambda m, x: (m[0], b"x")}, "word and term give the entry": lambda: false_entry,
    "terms fit": lambda: false_entry | {"claim": lambda m, x: bump(m, x.j) if x.msg["what"] == ("term", "B") else m}, "points fit": lambda: {"bpoint": lambda m, x: bump(m), "told": lambda m, x: bump(m)}, "pads explain a message": lambda: false_low,
    "locks open": lambda: {"take": lambda m, x: b"x" if type(m) is bytes else m}, "tokens open": lambda: {"top": lambda m, x: (m[0], b"x")}, "verify": lambda: false_z,
    "paths": lambda: false_z | {"show": lambda m, x: m | dict(list=big(m["list"])), "shown": big}, "dl after the lists": hidden_response, "sketches agree": lambda: false_z | {"sketch": lambda m, x: fit_sketch(m, x) if hasattr(x, "w") else m},
    "bytes after the claims": lambda: {"noise": centre(lambda x: kernel(np.concatenate([chi(H("weights", ("audit", (x.rid, x.a), i), b"")) for i in range(x.p.idx)]), R17) * 2**12)},
    "part below a cell": lambda: {"first": cells, "opening": low_part}, "a true void": lambda: {"void": lambda m, x: x.a == 0}, "shares meet the sums": lambda: {"noise": centre(lambda x: (np.arange(1280) == 7) * 2**15)},
    "keys meet the sum": lambda: {"noise": other_key}, "lists meet the sum": lambda: false_z | {"lists": lambda m, x: [big(v) for v in m]}, "terms meet the sum": lambda: {"term": lambda m, x: (m + 9000) % (q - 1)}}
MORE = {"a false bit of Top": {"top": lambda m, x: (one(m[0]), m[1])}, "a false D": {"stage": lambda m, x: m | ({"D": (m["D"] + 2**45) % P} if "D" in m else {})}, "a pad that fits": false_low | {"claim": explain, "sign_pad": signs_lie},
        "a false echo": false_low | {"echo value": lambda m, x: one(m)}, "a false Join": {"join value": lambda m, x: one(m)}, "a false place in a batch": {"first": lambda m, x: m | dict(place=(m["place"] + BIG) % q)},
        "with a pad that fits": {"first": lambda m, x: m | dict(place=(m["place"] + BIG) % q), "dead": explain, "sign_pad": signs_lie}, "a false entry in a batch": {"last value": lambda m, x: {"q": (m["q"] + 1) % q}},
        "silence at Top": {"top": lambda m, x: None}, "silence at a response": {"respond": lambda m, x: None}, "no account": false_z | {"account": lambda m, x: None}}
def judged(c): return all(getattr(Judge(c.net, c.p, c.kid, c.su), k)(**m) == {j} for k, m, j in c.certs)
SHOWS = {"the liar goes free": lambda c, who: not who & (c.named | c.late), "an honest holder is named": lambda c, who: bool(c.named - who), "honest holders are late": lambda c, who: bool(c.late - who),
         "a triple with over 55 hints, cut to a signature that Verify refuses, goes out": lambda c, who: c.log["false output"] > 0 and c.log["hints"] > 55}
def lied(net, make, n=2, N=4, who=(2,), cap=60, shows="the liar goes free", at="audits"):
    """A liar follows the steps but for the listed changes, and the play starts again if no event and no step of the kind at has met them. True if the named outcome shows.
    Under all rules it asks more, and is True unless the liars, and only they, are named or late, all messages are signed and no false signature goes out."""
    c = Lead(net, N, (N - 1) // 3); net.lies |= {j: make() for j in who}; c.serve(MSG[:n], rho=0.3, cap=cap); net.last = c
    if not (c.events or c.log[at]): raise Unlucky
    well = c.named | c.late == set(who) and c.log["signed"] == n and not c.log["false output"] and all(e.named or e.late for e in c.events) and judged(c)
    return SHOWS[shows](c, set(who)) or not (net.drop or well)
def cell_at_a_void():
    """A false void, with one cell v at a place where d + 1 = v OM, and q - 1 there in (A2)."""
    s = {}
    def term_(d, x): s["d"] = d; return d
    def void(m, x):
        k = np.flatnonzero(((s["d"] + 1) % OM == 0) & (s["d"] + 1 < 2**r * OM)); s.pop(x.a, None)
        if len(k) and not m: s[x.a] = (int(k[0]), int(s["d"][k[0]] + 1) // OM)
        return m or x.a in s
    def first(m, x):
        for a, v in enumerate(m["cells"]):
            if a in s: v[s[a][0]] = s[a][1]; s[x.msg["rid"], a] = s[a][0]
        return m
    def opening(m, x):
        if x.msg["al"] in s: m["low"][s[x.msg["al"]]] = q - 1; x.c.log["false voids"] += 1
        return m
    return {"term": term_, "void": void, "first": first, "opening": opening}
def false_void(net): return lied(net, cell_at_a_void, at="false voids")
def searched(net):      # the cheater reads the salts of the others, and picks its own among 2,000
    c = Lead(net, bad=(3,)); plan = ((c.nonces(c.all, 1)[0], None, None),); salts = [c.H[j].salt(kid=c.kid) for j in c.all]
    def size(rid): return abs(np.random.default_rng(words(4, "seed", point(c, kappa(rid, 0, 3)), rid, 0, 3)).normal(0, 1, 1280)).max()
    name = lambda s: H("name", dict(kid=c.kid, setup=c.su, M=c.all, kind="att", count=1, S=S3, salts=s, late=b"", plan=plan))
    best = max((tuple(salts[:2] + [net.rng.bytes(32)] + salts[3:]) for _ in range(2000)), key=lambda s: size(name(s))); return size(c.batch("att", c.all, S3, plan, salts=best)["rid"]) > 4.6
def new_lead(net):      # with the rule dropped the new coordinator keeps the list of attempts, and has lost the indices that were used
    c = Lead(net); als = atts(c, n=4); [c.audit(al) for al in als[:3]]; c.restart()
    if als[3] not in c.att: return False
    try: c.audit(als[3])
    except Event as e: return bool(e.late)
    raise Unlucky      # its draw fell on the one index of four that was left
def dropped(net):
    c = Lead(net)
    for _ in range(30):      # an attempt that is held at the window of its first stage
        a = atts(c)[0]
        if c.told(a, top(c, a)) and not c.reply(a, 0, *c.stage(a, 0)): break
    else: raise Unlucky
    c.ask(c.all, "drop", lambda j: dict(name=c.att[a]["items"][2]))
    try: c.ask(S3, "refusals", lambda j: dict(als=(a,)))
    except Event as e: return bool(e.late)
def framed(c, kind, **m): return 1 in (getattr(Judge(c.net, c.p, c.kid, c.su), kind)(**m) or ())
def on_account(net, how):
    c = liar(net); b = c.request("kit", c.all); name = ("join", b["rid"]); m = c.tally(name, b["rid"], c.all, c.ask(c.all, "join", lambda j: dict(req=b["req"])), {"B": B.zero(KEY)})[1]
    sm = summary(net, c.kid, 1, ("word", name, None), {"B": add(term(name, b["rid"], c.all, None)["B"][2], const("B", m[1]["B"]))}); sig = must(c.H[1].account(kind="word", name=name)); h = digest(net, sm); true = {l: c.H[l].answer(sm=sm, sig=sig, seal=True) for l in (2, 3, 4)}
    v = one(true[3][0]); bad = (3, v, c.H[3].sign(c.kid, "value", h, v)); more = {}
    if how == "keys": ks = [net.pair("sig") for _ in c.all]; more = dict(claims=tuple(k for _, k in ks)); sig = net.sign(ks[0][0], c.kid, "summary", 1, h); entries = [(l, v, net.sign(ks[l - 1][0], c.kid, "value", l, h, v)) for l in (2, 3, 4)]
    elif how == "prover": sm = sm | dict(const=v); sig = b"x"; entries = [(l, *must(c.H[l].answer(sm=sm, sig=sig, seal=True))) for l in (2, 3, 4)]
    else: entries = dict(unsigned=[(l, v, b"x") for l in (2, 3, 4)], thrice=[bad] * 3, alone=[bad], misfit=[bad, (2, *true[2]), (4, *true[4])])[how]
    return framed(c, "on_account", sm=sm, sig=sig, entries=entries, **more)
def on_key(net, how):
    c = liar(net); a = held_one(c); name = echoed(c, a); at, lab = ("low", 0, 2), ("low", c.att[a]["at"][0], 0, 2, (1, 3)); c.H[1].claim(name=name, what=("pads", 0, at)); v, sig = c.H[1].sign_pad(rid=a[0], other=3, al=a, place=at)
    m = dict(rid=a[0], pair=(1, 3), ring="q", n=256, label=lab); D = dispute(net, a[0], (1, 3), "q", 256, lab); entries = [(l, *c.H[l].key(kid=c.kid, **m, signed=[(1, v, sig), (3, v + 1, c.H[3].sign(c.kid, "claim", D, v + 1))], seal=True)) for l in (2, 3, 4)]
    if how == "member": return 2 in (Judge(net, c.p, c.kid, c.su).on_key(**m, claim=(2, v + 1, b"x"), entries=entries) or ())
    return framed(c, "on_key", **m, entries=entries, **dict(plain=dict(claim=(1, v, sig), plain=True), setup=dict(claim=(1, v, sig), setup=b"another"), unsigned=dict(claim=(1, v + 1, b"x")))[how])
def on_sketch(net):
    c = liar(net); al = answered(c); vx = c.att[al]["vx"]; c.ask(S3, "show", lambda j: dict(al=al, i=0)); c.ask(S3, "sketch", lambda j: dict(al=al, dl=b"1")); v, sig = c.H[1].sign_sketch(al=al, other=3); D = pair_digest(net, c.kid, 1, 3, vx, b"1")
    entries = [(l, *c.H[l].pair(kid=c.kid, pair=(1, 3), vx=vx, dl=b"1", signed=[(1, v, sig), (3, v + 1, c.H[3].sign(c.kid, "sketch", D, v + 1))], seal=True)) for l in (2, 3, 4)]
    return framed(c, "on_sketch", pair=(1, 3), vx=vx, dl=b"2", claim=(1, v, sig), entries=entries, D=D)
def on_audit(net, how):
    c = liar(net); n = c.nonces(c.all, 3); a, b = atts(c, plan=[(n[0], None, None), (n[2], None, None)])
    for al, i in ((a, 0), (b, 1)): c.opening(al, i); c.att[al]["seed"] = b"s"; c.ask(S3, "sums", lambda j: dict(al=al, seed=b"s")); [c.ask(S3, "single", lambda j: dict(al=al, what=("noise", l))) for l in (1, 2)]
    m = c.certificate(a, ("x",), 1)
    if how == "both": m = c.certificate(b, ("x",), 1) | dict(claim=m["claim"])
    if how == "attempt": m = c.certificate(a, ("list", 1), 1) if c.ask(S3, "single", lambda j: dict(al=a, what=("list", 1))) else m; m |= dict(a=1)
    if how == "index": m |= dict(i=2)
    if how == "slot": m |= dict(slot=1)
    if how == "sum": m = c.certificate(a, ("noise", 2), 1) | dict(what=("noise", 1))
    if how == "joint": cl = c.att[a]["opened"]; m = c.certificate(a, ("keys",), 1) | dict(others={2: cl[2], 3: cl[3] | dict(kappa=bump(cl[3]["kappa"]))})
    if how == "altered": j, cl, sig = m["claim"]; m |= dict(claim=(j, cl | dict(a=(cl["a"] + 1) % R17), sig))
    if how == "signers": m["entries"] = m["entries"][:2] + [(4, *m["entries"][2][1:])]
    return framed(c, "on_audit", **m)

FOLLOWS = {"single points fit": "an honest holder is named", "reveals open": "honest holders are late", "locks open": "honest holders are late", "tokens open": "honest holders are late", "verify": "a triple with over 55 hints, cut to a signature that Verify refuses, goes out"}
MEETS = {"paths": "missed", "dl after the lists": "missed", "sketches agree": "missed", "points fit": "refused", "verify": "false output"} | dict.fromkeys(
    ("signed sketch as sent", "word and term give the entry", "terms fit", "pads explain a message"), "events")      # the count of the step that meets the lie, where it is no audit
TABLE_F = [(k, "%s: %s" % (k, FOLLOWS.get(k, "the liar goes free")), [P_(lied, v, shows=FOLLOWS.get(k, "the liar goes free"), at=MEETS.get(k, "audits"))]) for k, v in LIES.items()] + [
    ("whole at a void", "d is read whole at a void: the liar goes free", [P_(false_void)]),
    ("fresh bytes after the salts", "fresh bytes after the salts: a cheater picks large noise", [P_(searched)]), ("drop at a new coordinator", "a new coordinator drops all: honest holders are late", [P_(new_lead)]),
    ("drop leaves held attempts", "a drop leaves held attempts: the same", [P_(dropped)]), ("keys of a judge", "keys of a judge as published: an honest holder is named", [P_(on_account, "keys")]), ("signed entries", "signed entries: the same", [P_(on_account, "unsigned")]),
    ("distinct signers", "distinct signers: the same", [P_(on_account, "thrice")]), ("count of signers", "2f + 1 signers: the same", [P_(on_account, "alone")]), ("entries fit", "entries fit: the same", [P_(on_account, "misfit")]),
    ("signed claim", "a signed claim: the same", [P_(on_key, "unsigned"), P_(on_audit, "altered")]), ("layer key at a judge", "the layer key: the same", [P_(on_key, "plain")]), ("setup at a judge", "the set-up as published: the same", [P_(on_key, "setup")]),
    ("digest at a judge", "the digest of a sketch is formed: the same", [P_(on_sketch)]), ("attempt in signatures", "the attempt in signatures: the same", [P_(on_audit, "attempt")]), ("index in signatures", "the index: the same", [P_(on_audit, "index")]),
    ("slot in signatures", "the slot: the same", [P_(on_audit, "slot")]), ("sum in signatures", "the sum: the same", [P_(on_audit, "sum")]), ("own claims only", "sums on own claims only: the same", [P_(on_audit, "joint")])]
IDLE_F = [("signed by the prover", "the signature of the prover at a judge", [P_(on_account, "prover")]), ("claim of a member", "a claim of a member at a judge", [P_(on_key, "member")]), ("signers are S", "the signers of points are S", [P_(on_audit, "signers")])]
TABLE, IDLE, COUNT = TABLE_A + TABLE_B + TABLE_C + TABLE_DE + TABLE_F, IDLE_AB + IDLE_CE + IDLE_F, Counter()


def signs(N, form, n, dealt=False, restart=False):
    def run(net):
        c = Lead(net, N, (N - 1) // 3, start=not dealt, ranges=((N - 1, 200),)); origin = ("generated", "joint")
        if dealt: c.given(c.p); dealt_setup(c, c.p); d = Dealer(net, c.p); c.dealt(d); origin = (d.vk, c.H[1].setups[c.su]["origin"])
        ok = publish(c, reports(c), origin); c.serve(MSG[:n // 2], form, 0.15, turns=True)
        if restart: [h.restart() for h in c.H.values()]; c.restart()
        else: c.late = {N}      # the last holder is left out, and items go on among the others
        c.serve(MSG[n // 2:n], form, 0.15, turns=True); L = c.log; COUNT["signed"] += L["signed"]
        print("%d holders, %s form%s%s: %d of %d verify, after %d attempts, %d audits, %d audits of refusals, %d true refusals, %d disputes, %d carried stage items; refusals: %s" % (
            N, form, ", dealt" * dealt, ", a restart" if restart else ", one left out", L["signed"], n, L["attempts"], L["audits"], L["audits of refusals"], L["refused"], L["missed"], L["carried"], sorted({x for _, _, x in net.refused}) or "none"), flush=True)
        return ok and L["signed"] == n and not c.events and not net.refused
    return run
def names(text, make, N, who):
    def run(net):
        good = not lied(net, make, 2, N, who, 60); c = net.last; COUNT["signed"] += c.log["signed"]; COUNT["lies"] += 1; COUNT["certificates"] += len(c.certs)
        print("  %s, %d holders: first event at %s; named %s, late %s; %d certificates hold" % (text, N, c.events[0].at if c.events else "none", sorted(c.named), sorted(c.late), len(c.certs)), flush=True); return good
    return run


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    only = sys.argv[1:]; pick = lambda rows: [x for x in rows if not only or x[0] in only]
    honest = [signs(4, "slow", 12), signs(4, "fast", 12, True, True), signs(7, "fast", 6), signs(7, "slow", 6, restart=True)] + [names(k, lambda v=v: v, 4, (2,)) for k, v in MORE.items()]
    honest += [names(k, LIES.get(k) or (lambda k=k: MORE[k]), 7, (1, 4)) for k in ("a pad that fits", "with a pad that fits", "sketches agree", "keys meet the sum", "points fit")]
    controls(check, pick(TABLE), pick(IDLE), [] if only else honest, World)
    print("%d plays in %d rows that work, on %d rules, and %d idle rows with %d plays; %d signatures verify in the runs above, %d runs beside liars, %d certificates" % (
        sum(len(x[2]) for x in TABLE), len(TABLE), len({y for x in TABLE for y in x[0].split(", ")}), len(IDLE), sum(len(x[2]) for x in IDLE), COUNT["signed"], COUNT["lies"], COUNT["certificates"]))
    sys.exit(0 if all(good) else 1)
