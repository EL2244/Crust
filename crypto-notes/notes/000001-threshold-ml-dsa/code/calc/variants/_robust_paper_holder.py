"""A holder: salts, batches, runs, tallies, the lock, Open, claims and accounts. Set-up, keys and repair are in _robust_paper_keys.py."""
from _robust_paper_view import *


def entry_rows(v, c, j, m):
    """The row of a tally, with an input for each inner form that has products."""
    rows, prods, inner = [], [], []
    for s, b, ps, lin in c.tested:
        if ps: x = W(("input", len(inner))); inner.append((ps, lin)); rows.append((ps, sub(lin, x))); lin = x
        prods.append((times(b, L(j, s, v.P)), lin))
    return rows + [(prods, sub(times(v.tallyword(c, j), L(j, 1, v.P)), m))], inner


def statement(v, c, j, sent, m):
    """One row for each value that j sent under the check c of a run, and for its entry if it was revealed."""
    rows = [(ps, sub(add(lin, v.hide(pl, j)), sent[pl.name])) for pl in c.places if pl.name in sent for ps, lin in [v.form(pl, j)]]
    more, inner = entry_rows(v, c, j, m) if m is not None else ([], [])
    return rows + more, inner


def certificate(n, prof, kid, cert):
    """The holders that a certificate names, at a judge with its own record."""
    j, sm, sig, vals = cert
    who = [l for l, _, _ in vals]
    if not (j in range(1, prof["N"] + 1) and j not in who and all(l in range(1, prof["N"] + 1) for l in who) and rising(who) and n.valid(prof["claims"][j - 1], sig, kid, "summary", j, sm) and all(n.valid(prof["claims"][l - 1], g, kid, "value", l, sm, x) for l, x, g in vals)): return set()
    got = fit(prof["f"], {l: x for l, x, _ in vals} | {j: 0}, 2 * prof["f"] + 1)
    return got[1] if got else set()


class Base(Party):
    def __init__(s, n, j, corrupt=False):
        super().__init__(n, j, corrupt)
        s.n, s.j, s.lie = n, j, lambda name, x: x
        s.sk, s.vk = n.pair("sig")
        if corrupt: n.tell(s.sk)
        s.prof, s.disk = None, dict(setups={}, keys={}, count=0); s.admitted = set()      # admissions lie on disk too
        s.restart()

    def restart(s): s.salt, s.live, s.items, s.tagged, s.approved, s.seeds = None, {}, {}, set(), set(), {}
    def forms(s, rule): s.n.met.add(rule); return rule not in s.n.drop
    def S(s, su): return s.seeds.setdefault(su, Seeds(s.n, s.j, s.prof["N"], s.prof["f"], su, s.disk["setups"][su]["seeds"], s.forms))
    def tied(s, su): return s.disk["setups"][su]["claims"] == s.prof["claims"]
    def use(s, su): return su, H(s.prof), s.prof["origin"] == "dealer" and s.dealer      # an admission serves one profile, and the key of one dealer
    def admit(s, origin, su): s.admitted.add((origin, s.use(su)))
    def admits(s, su): return (s.disk["setups"][su]["origin"], s.use(su)) in s.admitted if s.keeps("origin in an admission") else s.use(su) in {x for _, x in s.admitted}

    def held(s, kid, rule=None):
        """The key under this name, if it was stored under the profile in use."""
        k = s.disk["keys"].get(kid)
        return k if k and (k["prof"] == s.prof or rule and not s.keeps(rule)) else None

    def home(s, kid, rule):
        if kid in s.disk["keys"]: return (s.held(kid, rule) or {}).get("su")
        return next((su for su in s.disk["setups"] if kid0(s.prof, su) == kid and s.prof["origin"] == "names" and (not s.keeps("keys for claims of the set-up") or s.tied(su))), None)

    def st(s, kid, j, fam, rows): return H("st", kid, j, fam if s.forms("family in st") else (), rows)
    def sign(s, *m): return s.n.sign(s.sk, *m)
    def point(s, su, w): return lsum((c * (s.disk["keys"][a[1]]["points"][a[2], a[3]] if a[0] == "key" else s.S(su).atom(a, s.j)) for a, c in w[1]), Lin(w[0]))
    def ev(s, su, ps, lin): return lsum((s.n.mul(s.point(su, a), s.point(su, b)) for a, b in ps), s.point(su, lin))
    def certified(s, kid, E, certs): return set(E) <= {x for c in certs for x in certificate(s.n, s.prof, kid, c)}

    def pads(s, B, label, i, senders):
        v = B.v; fam, name = (v.fam, v.name) if v.fam[0] == "batch" and s.forms("pads from batch keys") else (("all",), v.name if v.kind == "keygen" else B.kid)
        return {l: s.n.x(s.S(B.su).kB(fam, name, tuple(sorted((l, s.j)))), label, i) for l in senders if l != s.j}

    def signed(s, pads): return lsum((x if s.j < l else -x for l, x in pads.items()), Lin(0))
    def placepads(s, B, pl): return s.pads(B, ("pad", pl.r, pl.g), pl.i, pl.panel)

    def message(s, B, pl):
        if pl.kind == "note": return H("lock", B.v.name, s.j, B.secret)
        x = s.ev(B.su, *B.v.form(pl, s.j))
        return x + (s.point(B.su, B.v.hide(pl, s.j)) if B.v.words else s.signed(s.placepads(B, pl)))

    def entry(s, B, c):
        x = lsum((L(s.j, sl, B.v.P) * s.n.mul(s.point(B.su, b), s.ev(B.su, ps, lin)) for sl, b, ps, lin in c.tested), Lin(0))
        return x + L(s.j, 1, B.v.P) * s.point(B.su, B.v.tallyword(c, s.j))

    def tally(s, B, c):
        v, n = B.v, s.n
        m, salt = s.lie(("entry", c.name), s.entry(B, c)), s.fresh()
        h = lambda j, x, y: H("commit", v.name, c.name, c.g, j, n.val(x), y)
        top = yield "commit", h(s.j, m, salt)
        if v.run and c.name == 1: B.gate["state"] = "spent"
        B.entries[c.name] = n.val(m)
        every = yield "reveal", (m, salt)
        if c.name == "audit": raise Stop("mark")
        every = {**every, s.j: (m, salt)}
        return set(every) == set(v.P) and H("root", [h(j, *every[j]) for j in v.P]) == top and sum(n.val(x) for x, _ in every.values()) % P == 0

    def terms(s, B, c, t):
        v = B.v; b = lambda w: (w[0], tuple((a[:2] + ((a[2], t if s.forms("blind for each target") else 0),) + a[3:], k) for a, k in w[1]))
        x = lsum((L(s.j, sl, v.P) * s.n.mul(s.point(B.su, b(bl)), s.ev(B.su, ps, lin)) for sl, bl, ps, lin in c.tested), Lin(0))
        return x, s.pads(B, ("verdict", v.name, c.name, c.g, t if s.forms("target in the pads") else 0), 0, v.P)

    def verdict(s, B, c):
        m = {t: x + s.signed(pads) for t in B.v.P for x, pads in [s.terms(B, c, t)]}
        if c.name == 1 and s.forms("gate at Verdict"): B.gate["state"] = "spent"
        got = yield "verdict", s.lie(("verdict", c.name), {t: x for t, x in m.items() if t != s.j or not s.forms("own term stays")})
        ok = (s.n.val(got) + s.n.val(m[s.j])) % P == 0
        if ok and c.name == 1: B.gate["state"] = "spent"
        return s.lie(("passes", c.name), ok)

    def life(s, B):
        v = B.v
        for stage, c in v.stages:
            if stage in ("round", "release"):
                if stage == "release": B.released = True
                msg = {pl.name: s.lie(pl.name, s.message(B, pl)) for pl in v.now if s.j in pl.panel}
                B.sent.update({k: x if isinstance(x, bytes) else s.n.val(x) for k, x in msg.items()})
                if stage == "release": s.closing(B)
                reply = yield stage, msg
                own = {pl.name: msg[pl.name] for pl in v.now if pl.kind == "note" and pl.panel == (s.j,)}
                if set(reply) != {pl.name for pl in v.now}: raise Refused("form")
                v.take({**reply, **own})
                if v.void and not s.forms("run on"): raise Stop("void")
            elif stage == "close": s.closing(B)
            elif stage == "check":
                ok = yield from (s.verdict if v.req.get("mode") == "verdict" and c.name != "audit" else s.tally)(B, c)
                if not ok: B.failed = c; raise Stop("check")
                if c.name == "join": B.joined = True
                if c.name == "last": s.passed(B)
            else:
                B.locked = True
                every = yield "lock", s.lie("lock", B.secret)
                if any(H("lock", v.name, j, every.get(j)) != v.e["lock", j] for j in v.P): raise Refused("lock")
                s.ready(B)

    def begin(s, req, kid, su, **more):
        B = Box(v=View(s.prof, req, s.forms, s.disk["keys"].get(kid)), kid=kid, su=su, secret=s.fresh(), joined=False, locked=False, dead=False, released=False, failed=None, over=None, sent={}, entries={}, claimed={}, said=set(), **more)
        s.live[B.v.name] = B; B.gen = s.life(B)
        return next(B.gen)

    @step("name", "reply")
    def go(s, name, reply):
        B = s.live.get(name)
        if B is None or B.over: raise Refused("no run")
        try: return B.gen.send(reply)
        except (StopIteration, Stop) as e: B.over = e.args[0] if e.args else "end"; s.closing(B); return "over", B.over
        except Refused: B.over = "refused"; s.closing(B); raise

    def closing(s, B):
        """A carried part is an F: the close of its attempt erases it, which closes each attempt and run that still names it."""
        if not B.v.run: return
        if B.gate["state"] == ("locked", B.v.name): B.gate["state"] = "free"
        part, B.part = B.part, None
        if part is None or s.corrupt: return
        for y in [y for y in s.items.values() if y.get("part") == part]: y["state"] = "spent"
        for R in [R for R in s.live.values() if R.v.run and R.part == part]: R.over = R.over or "closed"; s.closing(R)

    @step("name")
    def close(s, name):
        B = s.live[name]; B.over = B.over or "closed"; s.closing(B); return True

    def passed(s, B):
        if not B.v.req["lock"] or B.v.kind == "keygen" and not s.keeps("store at ready"): s.ready(B, True)
        if B.v.kind == "keygen" and not s.keeps("sign at ready"): s.early = getattr(s, "early", {}) | {H("keyname", B.v.g): (B.kid, B.v.g)}

    def ready(s, B, early=False):
        v = B.v
        if v.kind == "keygen": return s.store(v, B.su, "own")
        for x in () if v.void else v.out["attempts"] + v.out["gates"] + v.out["parts"]: s.items[x["addr"]] = dict(item=x, state="free", kid=B.kid)
        for x, p in () if v.void else zip(v.out["attempts"], v.req["carried"]): s.items[x["addr"]]["part"] = p["addr"]

    # ---- Open and claims
    @step("name")
    def open(s, name):
        B = s.live.get(name)
        if B is None or B.v.run or s.j not in B.v.P: raise Refused("batch")
        s.need(Open_needs_a_lock=B.v.req["lock"], Open_after_Join=B.joined, Open_before_the_lock=not B.locked)
        B.dead, B.over = True, "dead"
        return True

    def basic(s, B): return atoms([(ps + [(b, W())], lin) for c in B.v.checks for _, b, ps, lin in c.tested] + [(pl.prods, add(pl.lin, pl.mu)) for pl in B.v.places.values()]) | atoms([((), x["w"]) for x in B.v.req.get("carried", ())])
    def drawn(s, B, a): return a[0] == "src" and a[1] == B.v.fam and a[2][-1] == B.v.name      # a source of this batch, also of a round that was not reached

    @step("name", "ask", "at")
    def claim(s, name, ask, at):
        B = s.live.get(name)
        if ask == "keys" and s.prof["lever"] == 6:
            s.need(keys_of_an_opened_batch=B is not None and B.dead)
            su = B.su if B else next(iter(s.disk["setups"])); b = {U: s.S(su).bkey(U, name) for U in s.S(su).k}
            b = s.lie("keys", b)
            if B: B.said |= {(W(("bkey", name, U)), s.n.val(x) * phi(U, 1, s.j) % P) for U, x in b.items() if U in at}
            last = {} if s.forms("only batch keys show") else {l: s.S(su).kB(("all",), B.kid, tuple(sorted((l, s.j)))) for l in B.v.P if l != s.j}
            return {U: x for U, x in b.items() if U in at}, s.lie("hash", H("keys", name, s.j, sorted((U, s.n.val(x)) for U, x in b.items()))), last
        if B is None or ask == "verdict" and B.v.req.get("mode") != "verdict": raise Refused("batch")
        s.need(no_claim_on_a_Verdict=ask != "verdict", nothing_of_a_run_opens=not B.v.run)
        if B.v.run: B.over = B.over or "closed"; s.closing(B)      # without this rule a claim closes the run, as an account does
        else: s.need(claims_after_Open=B.dead)
        if ask == "verdict": return s.terms(B, B.v.checks[-1], at)[1]
        if ask == "points":
            s.need(own_wires=lambda: {a for a in at if not s.drawn(B, a)} <= s.basic(B))
            out = {a: s.point(B.su, W(a)) for a in at}
        elif ask == "tally":
            s.need(own_digest=at == B.v.checks[-1].g)
            out = s.point(B.su, B.v.tallyword(Box(name="last", g=at), s.j))
        else:
            pl = B.v.places[at[0]]
            s.need(no_pads_under_batch_keys=B.v.fam[0] != "batch", own_places=pl.name in B.sent, own_digest=at[1] == pl.g)
            pl = Box(**vars(pl) | dict(g=at[1]))
            out = s.point(B.su, B.v.wordof(pl, s.j)) if B.v.words else s.placepads(B, pl)
        out = s.lie(("claim", ask, pl.name, L(s.j, 1, pl.panel)) if ask == "place" else ("claim", ask, ("entry", "last"), L(s.j, 1, B.v.P)) if ask == "tally" else ("claim", ask), out); B.claimed[ask, at if ask == "place" else 0] = out
        B.said |= {(W(a), s.n.val(x)) for a, x in out.items()} if ask == "points" else {(B.v.tallyword(Box(name="last", g=at), s.j), s.n.val(out))} if ask == "tally" else {(B.v.wordof(pl, s.j), s.n.val(out))} if B.v.words else set()
        return out

    @step("name", "at", "peer")
    def spot(s, name, at, peer):
        B = s.live[name]
        if ("place", at) not in B.claimed: raise Refused("claim")
        x = s.lie(("spot", "value", peer), s.n.val(B.claimed["place", at][peer])) % P; D = H("D", name, at, tuple(sorted((s.j, peer))))
        return x, s.lie(("spot", "signature"), s.sign(B.kid, "claim", s.j, D, x))

    @step("kid", "name", "at", "pair", "one", "two")
    def keypoint(s, kid, name, at, pair, one, two):
        D, su = H("D", name, at, pair), s.home(kid, "stored profile in a key dispute")
        s.need(no_point_under_batch_keys=s.prof["lever"] != 6 or kid not in s.disk["keys"])
        if not (su and len(pair) == 2 and all(l in range(1, s.prof["N"] + 1) for l in pair) and one[0] != two[0] and all(s.n.valid(s.prof["claims"][j - 1], g, kid, "claim", j, D, x) for j, (x, g) in zip(pair, (one, two)))): raise Refused("claims")
        return s.lie("keypoint", s.S(su).atom(("kB", ("all",), kid if kid in s.disk["keys"] else name, pair), s.j))

    # ---- accounts
    def prove(s, kid, su, fam, rows, inner=(), certs=()):
        st = s.st(kid, s.j, fam, rows); read = lambda ps, lin: s.n.val(s.n.show(s.ev(su, ps, lin)))      # each number that the prover sends is shown as a form
        ins = tuple(read(ps, sub(lin, src(fam, ("input", s.j, st), k))) for k, (ps, lin) in enumerate(inner))
        if not s.corrupt and any(s.n.val(s.ev(su, *x)) for x in fill(rows, fam, s.j, st, ins)): raise Refused("false row")
        parts = account(fam, s.j, st, rows, ins, read=read)
        sm = H("sm", kid, s.j, fam, rows, ins, parts)
        s.tagged.add((kid, sm))
        if s.prof["lever"] == 1 and kid in s.disk["keys"]: return ins, parts, s.lie("tags", {l: s.tag(su, kid, s.j, l, sm) for l in range(1, s.prof["N"] + 1) if l != s.j})
        return ins, parts, s.lie("signature", s.sign(kid, "summary", s.j, sm))

    def tag(s, su, kid, j, l, sm):
        B = (j, l) if s.forms("tag under the key of the pair") else (j, l, next(x for x in range(s.prof["N"], 0, -1) if x not in (j, l)))
        return H("tag", s.S(su).kB(("all",), kid, tuple(sorted(B))), kid, j, l, sm)

    @step("kid", "sm")
    def vouch(s, kid, sm):
        s.need(signs_what_it_tagged=(kid, sm) in s.tagged)
        return s.lie("signature", s.sign(kid, "summary", s.j, sm))

    @step("name", "what", "fam?")
    def give(s, name, what, fam=None):
        """what is a check of a closed run, Release, or rows on values that the party has claimed."""
        B = s.live[name]; v, fam = B.v, masks(B.v.fam) if s.keeps("family of an account from memory") or fam is None else fam
        if v.run:
            B.over = B.over or "closed"; s.closing(B)
            c = Box(places=[pl for pl in v.places.values() if pl.name[0] == "z"], tested=[]) if what == "release" else next(c for c in v.checks if c.name == what)
            return s.prove(B.kid, B.su, fam, *statement(v, c, s.j, B.sent, B.entries.get(what)))
        if what == "join": return s.prove(B.kid, B.su, fam, *entry_rows(v, Box(name="join", tested=[], g=v.name), s.j, B.entries["join"]))
        if not B.dead or not set(what) <= B.said: raise Refused("claimed")
        return s.prove(B.kid, B.su, fam, [([], sub(w, x)) for w, x in what])

    @step("name")
    def zpoint(s, name):
        B = s.live[name]
        if not B.released: raise Refused("Release")
        s.need(no_point_of_z=not (B.v.fam[0] == "low" and B.v.fam[1]))
        return [s.point(B.su, z) for z in B.v.z]

    @step("kid", "j", "fam", "rows", "ins", "parts", "auth", "certs", "attest")
    def answer(s, kid, j, fam, rows, ins, parts, auth, certs, attest):
        su, lever, sm = s.home(kid, "stored profile in an answer"), s.prof["lever"], H("sm", kid, j, fam, rows, ins, parts)
        if su is None or j not in range(1, s.prof["N"] + 1): raise Refused("kid")
        if not s.n.valid(s.prof["claims"][j - 1], auth, kid, "summary", j, sm):
            if lever != 1 or kid not in s.disk["keys"]: s.need(signature_on_the_summary=False)
            elif s.keeps("tag on the summary") and auth != s.tag(su, kid, j, s.j, sm): return "tag"
        read = {a[1] for a in atoms(rows) if a[0] in ("src", "word", "set")}
        if any(a[0] == "key" and (a[1] != kid or kid not in s.disk["keys"]) or a[0] == "kB" for a in atoms(rows)): raise Refused("form")
        s.need(names_of_the_lever={x[0] for x in read | {fam}} <= {"all", {2: "derived", 5: "low", 6: "batch"}.get(lever)} and fam[0] != "batch")
        if kid not in s.disk["keys"]: s.need(all_seeds_in_key_generation=read | {fam} == {("all",)})
        else:
            other = fam[0] != "derived"
            Q, E = () if other else fam[2], fam[1] if fam[0] == "low" else ()
            s.need(list_in_a_summary=other or fam[1] == kid and rising(Q) and len(Q) > 2 * s.prof["f"] and 1 <= Q[0] and Q[-1] <= s.prof["N"], one_family_in_a_summary=lever != 2 or read <= {fam, ("all",)}, prover_in_the_list=other or j in Q)
            if not other and s.j not in Q or not rising(E) or fam == ("low", ()): raise Refused("form")
            s.need(certificates_in_a_summary=lambda: s.certified(kid, E, certs), family_of_E_in_descriptions=lever != 5 or read <= {fam, ("all",)}, no_certified_prover=j not in E, holder_outside_E=s.j not in E)
        x = s.lie("value", s.point(su, account(fam, j, s.st(kid, j, fam, rows), rows, ins, parts)) + s.S(su).veil(fam, j, sm))
        return (x, s.sign(kid, "value", s.j, sm, s.n.val(x))) if attest else x
