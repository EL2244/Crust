"""Holders and a coordinator of Yedoma with no clock that take messages and make the tests of Tables A to E (proofs/exact-no-clock.md).

A holder reads its own seeds, pair keys, keys of links, store and record, and the messages that its steps get. The algebra is that of _names_noclock.py.
Key generation and full batches are ideal: they run on values, and a name fixes what they give. A small batch runs on points. A message that would wait is refused, and nobody sends it again.
"""
from _inputs_kit import Net, Refused, controls, step
from _inputs_kit import Party as Seat
from _names_noclock import *

PROFILE = dict(form="no clock", nd=None, cos=(1, 2), omega=55)
distinct = lambda xs: len(set(xs)) == len(xs)
same = lambda a, b: digest(a) == digest(b)
link = lambda key, kid, co, a, b, num, body, to: H(key, "link", kid, co, a, b, num, digest(body), to, size=32)
naming = lambda q: [q.get(a) for a in ("op", "chain", "check", "run", "base", "n", "i", "what", "r")]      # an answer repeats the name and round of its request
view = lambda g: Box(g=[g], fact={}, reply={}, at={}, lists=None, ct=None)


class Drop:
    """The rules on how a value is formed. Corrupt holders and the coordinator form what honest holders do."""
    def __init__(s, net, *more): s.net, s.more = net, more
    def __contains__(s, rule): s.net.met.add(rule); return rule in s.net.drop or rule in s.more


class Holder(Seat):
    """One host. j = 0 is the shadow on which the coordinator computes public values."""
    def __init__(s, w, j, corrupt):
        super().__init__(w.net, j, corrupt or not j); k = w.keys
        s.j, s.N, s.f, s.all, s.ideal, s.drop, s.setup, s.lie = j, k.N, k.f, k.all, w.outputs, Drop(w.net), k.kid, lambda name, v, *a: v
        s.keys = Box(N=k.N, f=k.f, sets=k.sets, seeds={j: k.seeds[j] if j else {}}); s.pairs = {x: v for x, v in k.pairs.items() if j in x}; s.links = {c: v for (c, l), v in w.links.items() if l == j}
        s.store, s.approved, s.life, s.disk = {}, set(), {}, {}; s.clear()
    def keeps(s, rule): return super().keeps(rule) or not s.j      # the shadow keeps each rule that is asked here, also a dropped one, so it can erase items and refuse; need() tests nothing for it
    def need(s, **tests): return s.j and super().need(**tests)
    def clear(s): s.last, s.num, s.items, s.ch = {}, {}, {}, {}
    def ev(s, tgt=None, **k): return NEv(s.keys, s.j, tgt, drop=s.drop, **k) if s.j else NEv(s.keys, 0, tgt or 1, pieces=False, drop=s.drop, **k)
    def tag(s, a, v, *x): return H(s.pairs.get((min(a, v), max(a, v)), b""), *((min(a, v), max(a, v)) if "sender and receiver" in s.drop else (a, v)), digest(list(x)), size=32)
    def tags(s, *x): return {v: s.tag(s.j, v, *x) for v in s.all if v != s.j} if s.j else {}
    def other(s, l): return l in s.all and l != s.j or not s.keeps("tags of other holders")
    def valid(s, kind, g, got, own):
        """The own points, and those of other holders that have their form and a valid tag."""
        ok = lambda l, m: s.other(l) and type(m) is tuple and len(m) == 2 and (like(m[0], own) or not s.keeps("form of points")) and (m[1] == s.tag(l, s.j, kind, g, m[0]) or not s.keeps("tags on " + dict(all="values", ends="last points", test="test points")[kind]))
        return {s.j: rings(own)} | {l: rings(m[0]) for l, m in got.items() if ok(l, m)}

    @step("kid", "profile", "key", "pub")
    def take(s, kid, profile, key, pub):
        """From the ideal key generation, or from a deal."""
        p = Box(**profile); s.need(**{"N = 3f + 1": s.N == 3 * s.f + 1}, rank_of_the_code=p.nd > s.f)
        if p.form != "no clock" or kid in s.store: raise Refused("key")
        s.store[kid] = Box(p=p, key=Box(**{a: Box(**v) for a, v in key.items()}), pub=Box(**pub)); s.life[kid] = s.fresh(64); return kid
    @step("dealer", "salt", "profile", "setup", "number", "key", "pub", "kid?", "seeds?")
    def dealt(s, dealer, salt, profile, setup, number, key, pub, kid=None, seeds=None):
        s.need(a_deal_names_the_setup=setup == s.setup, a_deal_names_the_number=number == s.j)
        if seeds is not None:
            s.need(no_seeds_with_a_key=False); s.keys.seeds[s.j] = seeds
        return s.take(kid=H("dealt", dealer, salt, digest(profile), s.setup, pub["pk"]) if kid is None or s.keeps("kid of a deal") else kid, profile=profile, key=key, pub=pub)
    @step("kid", "message")
    def approve(s, kid, message): s.approved.add((kid, message))
    @step()
    def restart(s):
        old = s.disk; s.clear()
        if not s.keeps("a restart drops all"): s.items = copy.deepcopy(old)
        if s.keeps("a fresh life"): s.life = {k: s.fresh(64) for k in s.store}
        return s.life

    @step("kid", "co", "num", "tag", "body")
    def recv(s, kid, co, num, tag, body):
        if kid not in s.store or co not in s.store[kid].p.cos or body.get("op") not in OPS: raise Refused("link")
        s.need(tag_of_the_link=tag == link(s.links[co], kid, co, 0, s.j, num, body, b""), number_on_the_link=num == s.num.get((kid, co), num - 1) + 1)
        s.num[kid, co], s.kid, s.co, s.st = num, kid, co, s.store[kid]; out = getattr(s, body["op"])(**{a: v for a, v in body.items() if a != "op"})
        return dict(body=out, tag=link(s.links[co], kid, co, s.j, 0, 0, [naming(body), out], b"" if "an answer names its request" in s.drop else digest([num, body])))
    def held(s, names):
        its = [s.items.get(x) for x in names]
        if None in its: raise Refused("not held")
        s.need(kid_of_items=all(x.kid == s.kid for x in its), the_listed_coordinator=all(x.co == s.co for x in its)); return its
    def chain(s, name, *kinds):
        c = s.ch.get(name)
        if c is None or c.kind not in kinds: raise Refused("chain")
        s.need(kid_of_items=c.kid == s.kid, the_listed_coordinator=c.co == s.co); return c
    def begin(s, kind, d, prog, **more):
        c = s.ch[d.name] = Box(kind=kind, kid=s.kid, co=s.co, d=d, p=NP(s.ev(), d.k, d.name, d.tr, s.drop), sent={}, shut=False, done=False, **more); c.gen = prog(c.p); s.go(c); return c
    def go(s, c):
        try: c.now = next(c.gen)
        except StopIteration: c.now, c.done = [], True
        except Stop: raise Refused("node")

    @step("serial", "lives")
    def empty(s, serial, lives):
        if not s.keeps("an empty request leaves the serial number"): s.last[s.kid, s.co] = serial
        return dict(life=s.life[s.kid], serial=serial) if lives[s.j - 1] != s.life[s.kid] else {}
    @step("setup", "co", "serial", "lives", "k", "small", "attempts", "binds", "parts", "gates")
    def batch(s, **q):
        d = Box(**q)
        if d.setup != s.setup or len(d.lives) != s.N or len(d.binds) != len(d.attempts) or not all(len(a) == 2 for a in d.attempts): raise Refused("request")
        s.need(number_of_the_link=d.co == s.co, form_of_the_serial_number=type(d.serial) is int and 0 <= d.serial < 2**64, the_serial_number_rises=not d.serial <= s.last.get((s.kid, s.co), -1))
        if s.j and d.lives[s.j - 1] != s.life[s.kid] and s.keeps("own life"): return dict(life=s.life[s.kid], serial=d.serial)
        if not (1 <= d.k <= s.f + 1 and all(0 <= t < d.k for t in [t for _, t in d.parts] + list(d.gates))): raise Refused("slots")
        names = [x for a in d.attempts for x in a]; its = s.held(names); Ks, Fs = its[::2], its[1::2]
        if any(x.kind != "K" for x in Ks) or any(x.kind != "F" for x in Fs): raise Refused("kind")
        s.need(parts_once=distinct(names), F_free=all(x.state == "free" for x in Fs), K_free_or_bound=all(x.state in ("free", "bound") for x in Ks),
               parts_in_one_slot=all(a.slot == b.slot < d.k for a, b in zip(Ks, Fs)), last_binding=all(x.last == b for x, b in zip(Ks, d.binds)))
        d.name = H("name", s.kid, digest(q)); d.tr = view(d.name); s.last[s.kid, s.co] = d.serial % 2**64
        for x in Ks:
            if x.state == "bound" and s.keeps("a batch closes the bound attempt"): s.shed(x.last)
        for x in its: x.state, x.lock = "locked" if s.keeps("a batch locks its parts") else "free", d.name
        if d.small:      # the small batch reads the first K, or a drawn vector
            live = Ks[0] if Ks else Box(y=Box(fam=2, label=("src", d.name), shape=(5 * d.k,), e=np.zeros(5 * d.k, np.int64))); kept = live.y
            d.y = lambda: live.y if "a batch keeps copies" in s.drop else kept
        s.co = d.co; s.begin("batch", d, (lambda p: lines(p, d)) if d.small else lambda p: iter(()), top=-1, passed=False, asked=set(), mine={}); return dict(rid=d.name)
    def list_(s, L):
        if type(L) is not tuple or not set(L) <= set(s.all): raise Refused("list")
        s.need(size_of_a_list=len(L) == s.st.p.nd, distinct_dealers=distinct(L), order_of_a_list=list(L) == sorted(L))
    def spend(s, c):
        """K is read only if it is bound to this attempt, and it is spent in this act."""
        for i in [i for i in c.p.alive if i not in c.read]:
            x = s.items.get(c.d.atts[i].K)
            try: s.need(K_is_bound=x is not None and (x.state, x.last) == ("bound", c.d.names[i]))
            except Refused: s.stop(c); raise
            c.read.add(i)
            if x: x.state = "spent"
    def live(s, c):
        if c.kind == "check": s.need(a_close_ends_checks=c.i is None or c.i not in c.run.closed)
        s.need(the_chain_is_open=not c.shut)
    @step("chain", "r", "kk", "some?", "lst?", "sigma?")
    def ask(s, chain, r, kk, some=None, lst=None, sigma=None):
        c = s.chain(chain, "batch", "run", "check"); s.live(c); s.need(the_round_after_the_last_reply=r == c.p.r + 1)
        if not 1 <= kk <= s.f + 1: raise Refused("slots")
        now = c.now if r == c.p.r + 1 else [x for (a, _), x in c.p.all.items() if a == r]
        if getattr(c.p, "phase", False):
            s.list_(lst); s.need(no_second_difference=lst not in c.p.made)
            if len(c.asked | {lst}) > s.f + 1 and not s.corrupt: raise Refused("cap")
            c.asked.add(lst); now = [c.p.ask(lst)]
        elif lst is not None: raise Refused("fields")
        if c.kind == "run" and r >= 5 and s.keeps("K on sending round 5"): s.spend(c)
        out = {}
        for x in now:
            for b, S in enumerate(bundles(x.k, kk)):
                if some is None or b in some: out[x.name, b] = c.sent[r, x.name, kk, b] = val(x.ring, c.p.form(x, kk, b, S if sigma is None or s.keeps("bundles by the rule") else sigma))
        return out
    @step("chain", "lst")
    def deal(s, chain, lst):
        c = s.chain(chain, "batch"); s.live(c); s.list_(lst)
        if not getattr(c.p, "phase", False) or s.j not in lst or lst not in c.p.made: raise Refused("dealing")
        if len(c.asked | set(c.mine) | {lst}) > s.f + 1 and not s.corrupt: raise Refused("cap")
        if lst not in c.mine or not s.keeps("one message for a list"): c.mine[lst] = c.p.build(s.j, lst, s.lie)
        return c.mine[lst]
    @step("chain", "r", "values", "lst?", "ct?")
    def reply(s, chain, r, values, lst=None, ct=None):
        c = s.chain(chain, "batch", "run", "check"); s.live(c); tr, p = c.d.tr, c.p
        try:
            if r != p.r + 1 or c.done or (lst is not None) != getattr(p, "phase", False): raise Refused("round")
            if lst is not None: s.list_(lst)
            if type(values) is tuple:      # the dealing
                if lst not in p.made or len(values) != len(lst) or s.j in lst and not s.corrupt and not same(values[lst.index(s.j)], c.mine.get(lst)) or not all(map(dealer_form(c.d.k), values)): raise Refused("dealing")
                tr.at[r], tr.lists = ("deal", lst), dict(zip(lst, values))
            else:
                if lst is not None: s.need(no_second_difference=lst not in p.made, a_list_with_a_request=lst in c.asked); tr.at[r] = ("diff", lst); values = {("diff", lst) if a == "diff" else a: v for a, v in values.items()}
                now = [p.ask(lst)] if lst is not None else c.now
                if not {x.name for x in now} <= set(values): raise Refused("places")
                s.need(places_of_a_reply=len(values) == len(now), form_of_a_reply=all(fits(x, values[x.name]) for x in now))
                if c.kind == "run" and r == 5 and s.keeps("K on taking round 5"): s.spend(c)
                tr.reply |= {a: values[a[1]] for a in tr.reply if a[1] in values and a[1] not in {x.name for x in now}} | {(r, x.name): values[x.name] for x in now}
                values = [values[a] for a in sorted(values, key=repr)]
            if ct is not None and "the challenge is formed" in s.drop: tr.ct = ct
            tr.g.append(H("chain", r, tr.g[-1], b"" if "the chain takes the list" in s.drop else lst, digest(values))); s.go(c)
        except Refused: s.stop(c); raise
        for i in [i for i in range(len(c.d.atts)) if i not in p.alive and i not in c.closed] if c.kind == "run" else (): c.ref[i] = tr.g[-1]; s.close(c, i, "mark")
        return s.echo(c) if c.kind == "check" and c.done else {}
    def stop(s, c):
        if c.kind == "run": return s.close(c, None, "stop")
        c.shut = True
        for x in [x for a in c.d.attempts for x in a if x in s.items and s.items[x].lock == c.d.name] if c.kind == "batch" and not c.passed else ():
            if s.keeps("a stop drops the parts"): del s.items[x]
            else: s.items[x].state = "free"
    def first(s, c):
        """The pass of a batch. Outputs come from the ideal part."""
        if c.passed and s.keeps("items move at the first pass only") or c.shut and s.keeps("no pass after a stop"): return
        c.passed, d = True, c.d; g, n = d.tr.g[-1], len(d.attempts)
        for i, (kind, t, x) in enumerate(s.ideal(s.kid, d)):
            x = s.items[g, i] = Box(**(vars(x) | dict(kind=kind, kid=c.kid, co=c.co, k=d.k, slot=t, state="ready" if i < n else "free", last=None, lock=None)))
            if i < n:
                Kp, Fp = (s.items.get(a) for a in d.attempts[i])
                if Kp is None or Fp is None or s.keeps("still locked") and (Kp.lock, Fp.lock) != (d.name, d.name): del s.items[g, i]; continue
                x.K, x.F, x.slot, Kp.state, Kp.last, Fp.state = d.attempts[i][0], copy.copy(Fp), Kp.slot, "bound", (g, i), "spent"
        s.disk |= copy.deepcopy({a: x for a, x in s.items.items() if a[0] == g or any(a in u for u in d.attempts)})
    def shed(s, a):
        """Closes an attempt, and the run that has taken it."""
        x = s.items.get(a)
        if x and x.lock in s.ch: return s.close(s.ch[x.lock], None, "shed")
        if x and x.K in s.items and (s.items[x.K].state, s.items[x.K].last) == ("bound", a): s.items[x.K].state = "free"
        if not s.corrupt: s.items.pop(a, None)

    @step("M", "attempts", "gates", "wires?", "t0?")
    def run(s, M, attempts, gates, wires=None, t0=None):
        mine = [m for k, m in s.approved if k == s.kid or not s.keeps("approvals by kid") and k in s.store and s.store[k].pub.pk == s.st.pub.pk]      # without the rule, by the public key
        s.need(approval=M in mine); its, gs = s.held(attempts), s.held(gates)
        if not its or len(its) > 2 or any(x.kind != "att" for x in its): raise Refused("attempts")
        s.need(attempts_once=distinct(attempts), ready=all(x.state == "ready" for x in its), kind_of_a_gate=all(x.kind == "gate" for x in gs), gates_once=distinct(gates), gates_free=all(x.state == "free" for x in gs),
               slot_of_a_gate={x.slot for x in gs} <= {x.slot for x in its}, a_gate_for_each_slot={x.slot for x in gs} >= {x.slot for x in its})
        s.need(wires_from_the_record=wires is None or list(wires) == [x.K for x in its], t_from_the_store=t0 is None or same(t0, s.st.pub.t0))
        g0 = H("run", s.kid, b"" if "the name of a run reads the message" in s.drop else M, digest([attempts, gates, wires, t0])); named = wires if wires and not s.keeps("wires from the record") else [x.K for x in its]
        atts = [Box(k=x.k, slot=x.slot, w1=x.w1, w=x.w, K=a, Ks=s.items[a].slots, Fs=x.F.slots, F=x.F) for x, a in zip(its, named) if a in s.items]
        if len(atts) < len(its) or g0 in s.ch and not s.corrupt: raise Refused("not held")
        for x in its: x.state, x.lock = "running", g0
        for x in gs if s.keeps("a run locks its gates") else (): x.state, x.lock = "locked", g0
        d = Box(name=g0, tr=view(g0), k=max(x.k for x in its), M=M, pk=s.st.pub.pk, key=s.st.key, atts=atts, names=attempts, gates=gates, t0=t0 if t0 is not None and "t from the store" in s.drop else s.st.pub.t0)
        s.begin("run", d, lambda p: rounds(p, d), read=set(), closed={}, ref={}, top={}, passed=set(), end={}, seen={}, got={}, gs=list(gs), Ks=[s.items[a.K] for a in atts]); return dict(run=g0)
    def close(s, c, i, why):
        """A close acts on items once. It frees K only in the state bound to this attempt, and a gate only at the close of the whole run that holds its lock."""
        for a in range(len(c.d.atts)) if i is None else (i,):
            if a in c.closed and s.keeps("a close acts once"): continue
            c.closed.setdefault(a, why); x = s.items.get(c.d.atts[a].K)
            if x and x.state == "bound" and (x.last == c.d.names[a] or not s.keeps("a close frees its own items")): x.state = "free"
            if not s.corrupt and s.keeps("a close erases"): s.items.pop(c.d.names[a], None); x and x.state == "spent" and s.items.pop(c.d.atts[a].K)
        again, c.shut = c.shut, len(c.closed) == len(c.d.atts)
        for a in c.d.gates if c.shut and (not again or not s.keeps("a close acts once")) or not c.shut and not s.keeps("gates wait for the whole run") else ():
            x = s.items.get(a)
            if x and x.state == "locked" and (x.lock == c.d.name or not s.keeps("a close frees its own items")): x.state = "free"
            elif x and x.state == "spent" and not s.corrupt: del s.items[a]
    def present(s, c, i):
        """The first open attempt in order, and the first gate in its slot that no earlier attempt took. Gives the number of the gate."""
        if i not in range(len(c.d.atts)): raise Refused("attempt")
        s.need(an_open_attempt=i not in c.closed, attempts_in_order=all(a in c.closed for a in range(i)))
        took = set()
        for a in [a for a in range(i) if a in c.p.alive and "a gate serves one attempt" not in s.drop] + [i]:
            n = next((n for n, x in enumerate(c.gs) if (x.slot == c.d.atts[a].slot or "slot at the pick" in s.drop) and c.d.gates[n] not in took), None); took.add(n is not None and c.d.gates[n])
        if n is not None: return n
        if s.keeps("no gate closes the run"): s.close(c, None, "gate"); raise Refused("no gate closes the run")
    def ends(s, c, i, n):
        """The wires of V, m' and y, which stay until the close."""
        if i not in c.end:
            ev, a, h, key = s.ev(), c.d.atts[i], c.p.head[i], c.d.key; y = np.concatenate([ev.wire(c.Ks[i].y, c.Ks[i].slot), ev.wire(a.F.y, a.F.slot)])
            m = np.zeros(1536, np.int64) if n is None else ev.wire(c.gs[n].m if hasattr(c.gs[n], "m") else c.gs[n].y, c.gs[n].slot).ravel(); m = np.resize(m, 1536)
            x = ((Q - 1) // 2 - h.w1 - 16 * intt(mat(s.st.pub.A, ntt(y))).ravel()) % Q
            c.end[i] = Box(y=y.ravel(), m=m, low=(x * pow(16, -1, Q) + times(h.c, ev.wire(key.q2, a.slot), Q).ravel() + m) % Q, z=None, V=None, took=False, doubt=None, open=False, decided=False)
        return c.end[i]

    @step("base", "n", "kind")
    def check(s, base, n, kind):
        run = i = gate = None
        if kind not in ("all", "folds") or base[0] not in ("batch", "run", "audit"): raise Refused("kind")
        if base[0] == "batch":
            b = s.chain(base[1], "batch"); s.live(b); s.need(after_the_last_row=b.done); parts, tops, g = [(b, None)], [(vars(b), "top")], b.d.tr.g[-1]
        elif base[0] == "run":
            run, i = s.chain(base[1], "run"), base[2]; s.need(after_the_last_Mark=run.done); gate = s.present(run, i); parts, tops = [(run, i)], [(run.top, i)]
            g = H("g", *([b""] * 2 if "g names attempt and gate" in s.drop else [run.d.names[i], gate is not None and run.d.gates[gate]]), run.d.tr.g[-1])
        else:
            parts = [(s.chain(a, "run"), u) for a, u in base[1]]; tops = [(c.top, u) for c, u in parts]
            if not parts or not distinct(base[1]): raise Refused("audit")
            s.need(closed_at_a_mark=all(u in c.ref for c, u in parts)); g = H("audit", s.kid, *[H(c.d.names[u], c.ref.get(u, c.d.tr.g[-1])) for c, u in parts])
        s.need(form_of_the_number=type(n) is int and 0 <= n < 2**64, numbers_rise=not any(n <= t.get(a, -1) for t, a in tops))
        for t, a in tops: t[a] = max(t.get(a, -1), n)
        d = Box(name=(base, n), tr=view(H("check", g, n % 2**64, kind)), k=max(c.d.k for c, _ in parts), parts=[(c.d, u, c.d.tr.g.index(c.ref[u]) if base[0] == "audit" and u in c.ref else len(c.d.tr.g)) for c, u in parts])
        left = [r for c, u in parts for r in (c.p.rows if u is None else c.p.by[u])]
        if base[0] == "batch" and "a batch keeps copies" in s.drop: left = pump(lines(p := NP(s.ev(), d.k, b.d.name, b.d.tr, s.drop), b.d), p).rows
        c = s.begin("check", d, (lambda p: folds(p, left)) if kind == "folds" else lambda p: iter(()), how=kind, base=base, parts=parts, tops=tops, run=run, i=i, gate=gate, g=g, echoed=False, sure=False, own=None)
        if kind == "folds": return s.echo(c) if "the echo leaves with the last level" in s.drop else {}
        s.burn(c, "by all"); c.own = named(by_all(c.p, left)); return dict(points=c.own, tags=s.tags("all", d.tr.g[0], c.own))
    def burn(s, c, how):
        if c.gate is not None and s.keeps("the gate is marked " + how): c.run.gs[c.gate].state = "spent"
    def ghat(s, c): return c.d.tr.g[0 if "the echo reads the last digest" in s.drop else -1]
    def echo(s, c): s.burn(c, "at the echo"); c.echoed = True; return dict(echo=s.tags("echo", s.ghat(c)))
    def points(s, c): own = named(c.p.ends); return dict(points=own, tags=s.tags("ends", c.d.tr.g[-1], own))
    def good(s, c):
        s.need(no_pass_in_an_audit=c.base[0] != "audit", no_pass_after_a_close=all(i is None or i not in u.closed for u, i in c.parts))
        for u, i in c.parts: s.first(u) if i is None else u.passed.add(i)
        for u, i in c.parts: vars(u).setdefault("g", {})[i] = c.g
    @step("check", "kind", "got")
    def tagged(s, check, kind, got):
        c = s.chain(check, "check"); f = s.f
        if kind == "echo":
            if not c.done or not c.echoed: raise Refused("echo")
            s.need(**{"echoes of 2f others": sum(s.other(l) and t == s.tag(l, s.j, "echo", s.ghat(c)) for l, t in got.items()) >= 2 * f}); c.sure = True; return s.points(c)
        if kind == "all" and c.own is not None:
            ok = s.valid("all", c.d.tr.g[0], got, c.own); s.need(**{"all N values": len(ok) == s.N}, values_fit=lambda: len(ok) > 2 * f and all(fit(W, {l: m[W] for l, m in ok.items()}, 2 * f - 1) for W in ok[s.j])); s.good(c); return dict(passed=True)
        if kind != "ends" or not c.done or not c.echoed: raise Refused("step")
        ok = s.valid("ends", c.d.tr.g[-1], got, named(c.p.ends)); on = decode(ok, f, s.j) or (list(ok)[:f + 1] if not s.keeps("points of 2f others") and len(ok) > f else None)
        if not on: raise Refused("points of 2f others")
        s.need(the_equation=holds(c.d.k, {l: ok[l] for l in on})); s.good(c); c.sure = True; return s.points(c) | dict(passed=True)
    @step("check")
    def dealers(s, check):
        c = s.chain(check, "check")
        if c.base[0] != "batch" or c.how != "folds" or not hasattr(c.parts[0][0].p, "dealers"): raise Refused("check")
        s.need(rows_of_dealers_after_the_echoes=c.sure); return {a: named(v) for a, v in c.parts[0][0].p.dealers.items()}

    def vector(s, run, i, what, rule):
        c = s.chain(run, "run"); n = s.present(c, i)
        if not hasattr(c.p, "head") or i not in c.p.head: raise Refused("round")
        s.need(**{rule: i in c.passed}); e = s.ends(c, i, n); s.need(the_vector_is_formed=what in ("low", "band"))
        if what != "band": return c, e, getattr(e, what)
        s.need(Band_after_an_accepted_reply=e.took, Band_on_an_undecided_count=e.open)
        if e.doubt is None: raise Refused("no places")
        return c, e, e.m[e.doubt]
    @step("run", "i", "what")
    def opening(s, run, i, what): return s.vector(run, i, what, "Low after the own pass")[2]
    @step("run", "i", "what", "values")
    def opened(s, run, i, what, values):
        c, e, v = s.vector(run, i, what, "test points after the own pass")
        if np.shape(values) != v.shape: raise Refused("count")
        s.need(form_of_an_opening=formed(P, values, len(v)))
        h = H("test", getattr(c, "g", {}).get(i), what, values); chi = globals()["values"](F, len(v), None, "chi", h); c.got[i, h] = Box(what=what, V=values, own={"F": F.total(F.sc(v, chi))}, want=F.total(F.sc(values % Q, chi)))
        if not s.keeps("the count reads accepted values"): s.count(c, i, e, what, values)
        return dict(h=h, points=c.got[i, h].own, tags=s.tags("test", h, c.got[i, h].own))
    @step("run", "i", "h", "got")
    def tested(s, run, i, h, got):
        c = s.chain(run, "run"); t = c.got.get((i, h)); s.present(c, i)
        if t is None: raise Refused("test")
        ok = s.valid("test", h, got, t.own); on = decode(ok, s.f, s.j) or (list(ok)[:s.f + 1] if not s.keeps("test points of 2f others") and len(ok) > s.f else None)
        if not on: raise Refused("test points of 2f others")
        s.need(the_value_of_a_test=(mix(F, {l: ok[l][F] for l in on}, slot(2, c.d.atts[i].slot)) == t.want).all()); c.end[i].took |= t.what == "low"; return dict(end=s.count(c, i, c.end[i], t.what, t.V))
    def places(s, c, i, e, V):
        """The places in doubt on a reply to Low, and whether the count stays undecided. Gives the sure places."""
        h, R = c.p.head[i], (s.f + 1) * (2**BITS - 1); e0 = centre(times(h.c, c.d.t0, Q).ravel()); lo, hi = hints(np.maximum(V - R, 197), e0, h.w1), hints(np.minimum(V, G - 197), e0, h.w1)
        e.doubt, e.open = np.nonzero(lo ^ hi)[0], (lo & hi).sum() <= s.st.p.omega < (lo | hi).sum(); return lo & hi
    def count(s, c, i, e, what, V):
        h, om, R = c.p.head[i], s.st.p.omega, (s.f + 1) * (2**BITS - 1); e0 = centre(times(h.c, c.d.t0, Q).ravel())
        if what == "low":
            e.V, e.sure, bad = V, s.places(c, i, e, V), V.min() < 197 or V.max() > G - 197 + R
            if not bad and e.open: return "band"
            n = e.sure.sum()
        elif e.V is None: raise Refused("count")
        elif ((V < 0) | (V > R)).any() and s.keeps("range at Band"): s.close(c, i, "count"); return "hints"
        else: bad, n = False, e.sure.sum() + hints(e.V[e.doubt] - V, e0[e.doubt], h.w1[e.doubt]).sum()
        if (bad or n > om) and s.keeps("the count"): s.close(c, i, "count"); return "hints"
        e.decided = True; return "sign"
    @step("run", "i")
    def sign(s, run, i):
        c = s.chain(run, "run"); n = s.present(c, i)
        if i not in getattr(c.p, "head", {}): raise Refused("round")
        e = s.ends(c, i, n); s.need(Release_on_a_decided_count=e.decided)
        if e.z is None or "z once" in s.drop: e.y = e.z = (e.y + times(c.p.head[i].c, s.ev().wire(c.d.key.q1, c.d.atts[i].slot), Q).ravel()) % Q      # z in place of y
        z = e.z
        if not s.corrupt: c.Ks[i].y = Box(own={s.j: z[:768].reshape(3, 256)})
        if s.keeps("Release closes the run"): s.close(c, None, "release")
        return z

    def ended(s, check):
        """A check by folds on this name whose last digest the holder has."""
        c = s.chain(check, "check")
        if c.how != "folds" or not c.done: raise Refused("check")
        return c
    def read(s, c, names, ev):
        """The programs under a check, and the test that each element has its label on a chain that ends in the last digest."""
        progs = replay(ev, c.d, s.drop); on = lambda a: len(a) == 5 and a[0] in progs and a[1:3] in progs[a[0]].all and a[3] in range(1, s.f + 2) and a[4] in range(len(bundles(progs[a[0]].all[a[1:3]].k, a[3])))
        s.need(labels_on_the_chain=all(on(a) and (a[0] == "check" or any(a[0] == d.name and a[1] <= n for d, _, n in c.d.parts)) for a in names))
        if not all(on(a) or a[0] == "key" for a in names): raise Refused("names")
        return progs | {"key": ev.wire(s.st.key.q1).ravel()[:1]}
    def summarize(s, j, c, names, msgs, pf):
        """The summary, from the messages of j and public values only."""
        gh = c.d.tr.g[-1]; q = Box(st=H("st", j, digest(c.d.name), gh, digest(names), digest(msgs)), d=pf["d"], x=pf["x"], coin={}, t={}); ev = NEv(s.keys, 0, j, pieces=False, consts=False, drop=s.drop)
        const = delta(j, ev, replay(ev, c.d, s.drop) | {"key": P.zero(1)}, names, q, msgs)
        return dict(j=j, check=c.d.name, gh=gh, names=names, st=q.st, coin=q.coin, x=q.x, t=q.t, c=named(const))
    def seal(s, sm): return digest(sm | dict(names=[a[:4] for a in sm["names"]]) if "the summary names positions" in s.drop else sm)
    @step("check", "names", "msgs?")
    def account(s, check, names, msgs=None):
        c = s.ended(check); progs = s.read(c, names, s.ev()); mine = {(u.d.name,) + a: m for u, _ in c.parts for a, m in u.sent.items()} | {("check",) + a: m for a, m in c.sent.items()}
        if not distinct(names): raise Refused("names")
        s.need(elements_that_it_has_sent=all(a in mine for a in names))
        if msgs is None or s.keeps("values from its memory"):
            if not all(a in mine for a in names): raise Refused("not held")
            msgs = [mine[a] for a in names]
        pf = Box(st=H("st", s.j, digest(c.d.name), c.d.tr.g[-1], digest(names), digest(msgs)), d={}, x={}, coin={}, t={}); D = delta(s.j, s.ev(), progs, names, pf, msgs, True, s.lie("level of an account", False))
        if not s.corrupt and any(v.any() for v in D.values()): raise Refused("false row")
        out = dict(d=pf.d, x=pf.x); sm = s.summarize(s.j, c, names, msgs, out); return out | dict(tags=s.tags("account", s.seal(sm)), sm=sm)
    @step("sm", "tag", "seal?")
    def summary(s, sm, tag, seal=None):
        q = Box(**sm)
        if set(sm) != {"j", "check", "gh", "names", "st", "coin", "x", "t", "c"} or q.j not in s.all: raise Refused("summary")
        s.need(no_answer_on_itself=q.j != s.j); c = s.ended(q.check); s.need(the_last_digest_is_held=q.gh == c.d.tr.g[-1])
        s.need(form_of_a_summary=all(formed(RING[a if type(a) is str else a[0]], v, 1) for u in (q.c, q.x, q.t, q.coin) for a, v in u.items()))
        h = s.seal(sm) if seal is None or s.keeps("the digest of a summary is formed") else seal
        if q.j != s.j and tag != s.tag(q.j, s.j, "account", h) and s.keeps("the tag on a summary"): s.net.refused.append((s.name, "summary", "the tag on a summary")); return dict(report=True)
        ev = s.ev(q.j)
        try: D = delta(q.j, ev, s.read(c, q.names, ev), q.names, q)
        except KeyError: raise Refused("coins")
        if set(named(D)) != set(q.c): raise Refused("rings")
        s.bare = Box(D=D, Y=getattr(q, "Y", {}))
        return dict(points={W.name: W.add(W.add(v, q.c[W.name]), W.zero(1) if "the mask on answers" in s.drop else ev.omega(W, ("van", q.j, b"" if "the mask reads the summary" in s.drop else h))) for W, v in D.items()})
    @step("chain")
    def release(s, chain):
        c = s.chain(chain, "batch", "run", "check")
        if c.kind == "check":
            for t, a in c.tops if not s.keeps("numbers outlive a release") else (): t[a] = -1
        elif c.kind == "run" or not c.passed and s.keeps("a release drops a batch with no pass"): s.stop(c)
        elif not c.passed:
            for x in [s.items[x] for a in c.d.attempts for x in a if x in s.items]: x.state = "free"
        if not s.corrupt and not (c.kind == "run" and c.ref): del s.ch[chain]
        for a in [a for a, x in s.ch.items() if x.kind == "check" and a[0][1] == chain and not s.corrupt]: del s.ch[a]
        return {}
    @step("items")
    def discard(s, items):
        for a, x in zip(items, s.held(items)):
            if s.keeps("a drop closes the run"): s.shed(a if x.kind == "att" else x.last) if x.kind != "gate" else x.lock in s.ch and s.close(s.ch[x.lock], None, "drop")
            if not s.corrupt: s.items.pop(a, None)
        return {}
OPS = {"empty", "batch", "ask", "deal", "reply", "run", "check", "tagged", "dealers", "opening", "opened", "tested", "sign", "account", "summary", "release", "discard"}
FORMS = {}
def dealer_form(k):
    """The test of form on the message of a dealer: the fields, counts and rings of an honest one, with bits in {0, 1} and residues under q."""
    def good(m):
        if type(m) is not dict or {a: (np.shape(v), getattr(v, "dtype", None)) for a, v in m.items() if a != "lam"} != FORMS.setdefault(k, {a: (np.shape(v), v.dtype) for a, v in m.items() if a != "lam"}): return False
        return all(m[a].max() < 2 for a in "VNk") and all(0 <= m[a].min() and m[a].max() < Q for a in ("e", ("g0", "F")))
    return good


class Base(Names):
    """A key with a stock of true parts, which all worlds share."""
    def __init__(g, N, f, seed, keys=None):
        super().__init__(N, f, seed); g.mine, g.stock_, g.ws, g.ends = g.keys.mem[1]["key"], {"K": [], "F": [], "gate": []}, {}, {}
        g.keys.kid, g.kid = g.keys.kid, H("keyname", seed); g.plainkey = {a: vars(x) for a, x in vars(g.mine).items()}; g.plainpub = vars(g.pub)
    def part(g, kind, i):
        while len(g.stock_[kind]) <= i:
            if kind == "gate": g.stock_[kind].append(g.rng.integers(0, 2**BITS, (g.f + 1, 1536)).sum(0)); continue
            n = SLOTS[kind][0]; y, near, pay = (x.reshape(24, n) for x in g.nonce(n * 24)); g.stock_[kind] += [Box(y=a.reshape(-1, 256), slots=S) for a, S in zip(y, g.slots(kind, near, pay))]
        return g.stock_[kind][i]
    def low(g, pairs):
        new = [a for a in dict.fromkeys(pairs) if a not in g.ws]
        if new and all(a == b for a, b in new): new = [(a, a) for a in range(max(new)[0] // 24 * 24 + 24) if (a, a) not in g.ws]
        if new:
            y = np.array([np.concatenate([g.part("K", a).y, g.part("F", b).y]) for a, b in new]); x = ((Q - 1) // 2 - 16 * g.mv(y)).ravel() % Q
            c, T = g.line(x, Q, plus=g.f == 1); w1, near, pay = (number(c, t if isinstance(t, list) else [t], len(x)).reshape(len(new), 1536) for t in X.rounding(c, T, g.f == 1))
            for a, u, v, S in zip(new, y, w1, g.slots("w", near, pay)): g.ws[a] = g.true[a] = Box(y=u, w1=v, w=S)
        return [g.ws[a] for a in pairs]
BASES = {}
def base(N, f, seed=0): return BASES.get((N, f, seed)) or BASES.setdefault((N, f, seed), Base(N, f, 41 + N + seed))


class World:
    """Holders, the ideal parts, and the wires to the holders. Corrupt holders and coordinators are played by the code that calls it."""
    def __init__(w, net, N=4, f=1, bad=(1,), seed=0, start=0, skip=(), **profile):
        w.net, w.g = net, base(N, f, seed); w.keys, w.N, w.f, w.all, w.kid, w.bad = w.g.keys, N, f, w.g.keys.all, w.g.kid, tuple(bad)
        w.links = {(c, j): net.rng.bytes(32) for c in (1, 2) for j in (0,) + w.all}; w.p = PROFILE | dict(nd=f + 1) | profile; w.reg, w.next, w.made, w.sent, w.serial, w.groups = {}, Counter(dict.fromkeys(("K", "F", "gate"), start)), {}, Counter(), Counter(), {w.kid: w.g}
        w.h = {j: Holder(w, j, j in bad) for j in (0,) + w.all}; w.good = tuple(j for j in w.all if j not in bad); w.clear = NEv(w.keys, 0)
        w.taken = all([w.h[j].take(kid=w.kid, profile=w.p, key=w.g.plainkey, pub=w.g.plainpub) for j in w.h if j not in skip])
    def wire(w, ring, x, *label): return Box(fam=ring.fam, label=label, shape=x.shape, e=ring.sub((x if ring is B else x % ring.mod).astype(ring.dtype), w.clear.draw(ring, label, x.size).reshape(x.shape)))
    def share(w, S, *label): return Box(**{a: w.wire(B if a in ("lam", "A", "B") else N_, getattr(S, a), *label, a) for a in ("a", "b", "zeta", "lam", "A", "B")})
    def outputs(w, kid, d):
        """The ideal part of a batch. A name fixes its new values, and its wires are masks from the seeds under this name plus public values."""
        g, last = w.groups[kid], d.tr.g[-1]
        if (d.name, last) not in w.made:
            out, n = [], len(d.attempts); pairs = [(w.reg[a], w.reg[b]) for a, b in d.attempts]
            for i, (a, t) in enumerate(zip(pairs, g.low(pairs))): w.reg[last, i] = a; out.append(("att", 0, Box(w1=w.wire(B, bits(t.w1, 4).ravel(), d.name, a, i, "w1"), w=w.share(t.w, d.name, a, i))))
            for i, (kind, t) in enumerate(list(d.parts) + [("gate", t) for t in d.gates], n):
                if (d.name, "new", i) not in w.reg: w.reg[d.name, "new", i] = w.next[kind]; w.next[kind] += 1
                a = w.reg[last, i] = w.reg[d.name, "new", i]; x = g.part(kind, a)
                out.append((kind, t, Box(m=w.wire(P, x, d.name, i)) if kind == "gate" else Box(y=w.wire(P, x.y, d.name, i), slots=w.share(x.slots, d.name, i))))
            w.made[d.name, last] = out
        return w.made[d.name, last]
    def true(w, a, kid=None): return w.groups[kid or w.kid].ws[w.reg[a]]
    def stock(w, a, m, omega=None):
        k = (w.reg[a], m, omega or w.p["omega"])
        if k not in w.g.ends: w.g.ends[k] = w.g.stock(*k)
        return w.g.ends[k]
    def find(w, a, why, start=0): return next((m for m in (b"m%d" % i for i in range(start, start + 40)) if w.stock(a, m).why == why), None)
    def pack(w, j, co, kid, body): w.sent[kid, co, j] += 1; n, a = w.sent[kid, co, j], w.h[j].j; return dict(kid=kid, co=co, num=n, tag=link(w.links[co, a], kid, co, 0, a, n, body, b""), body=body)
    def twin(w, j, name):
        """A second process of a corrupt holder, with a copy of its items."""
        x = w.h[name] = Holder(w, j, True); x.store, x.life, x.items = w.h[j].store, w.h[j].life, copy.deepcopy(w.h[j].items); return name
    def ask(w, j, q, via=None, kid=None): out = w.h[j].recv(**w.pack(j, via or q["co"], kid or w.kid, dict(op="batch", **q))); return out and out["body"]
    def say(w, j, op, co=1, kid=None, **q):
        """A message of a coordinator whose keys the caller holds. Gives the body of the answer."""
        out = w.h[j].recv(**w.pack(j, co, kid or w.kid, dict(op=op, **q))); return out and out["body"]
    def tell(w, who, op, **q): return {j: w.say(j, op, **q) for j in who}
    def request(w, attempts=(), parts=(), gates=(), k=1, small=False, co=1, kid=None, **more):
        kid = kid or w.kid; w.serial[kid, co] += 1; rec = w.h[0].items
        return dict(setup=w.keys.kid, co=co, serial=w.serial[kid, co], lives=tuple(w.h[j].life.get(kid, bytes(64)) for j in w.all), k=k, small=small, attempts=tuple(attempts), binds=tuple(rec[a].last for a, _ in attempts), parts=tuple(parts), gates=tuple(gates)) | more
    def start(w, q, who=None, via=None, kid=None):
        """Sends the request of a batch. Gives its name and the holders that have started it."""
        got = {j: w.ask(j, q, via, kid) for j in (0,) + tuple(who or w.all)}
        return got[0]["rid"], [j for j in got if j and got[j] and "rid" in got[j]]
    def ideal(w, q, who=None, to=None, via=None, kid=None):
        """A full batch. It goes on once a quorum has started it, and then the holders in 'to' pass. Gives the names of its outputs."""
        rid, on = w.start(q, who, via, kid)
        if len([j for j in on if j not in w.bad]) < 2 * w.f + 1 - len(w.bad): return None
        for j in [0] + [j for j in on if to is None or j in to or j in w.bad]: w.h[j].kid = kid or w.kid; w.h[j].first(w.h[j].ch[rid])
        return [(rid, i) for i in range(len(q["attempts"]) + len(q["parts"]) + len(q["gates"]))]
    def fill(w, n, gates, k=1, co=1, kid=None, carry=(), at=None):
        """A cold start: parts, and then attempts on them. Gives attempts and gates."""
        sl = [w.h[0].items[a].slot for a in carry] + [i % k if at is None else at for i in range(n - len(carry))]; a = w.ideal(w.request(parts=[("K", t) for t in sl[len(carry):]] + [("F", t) for t in sl], k=k, co=co, kid=kid), kid=kid)
        b = a and w.ideal(w.request(attempts=list(zip(list(carry) + a[:n - len(carry)], a[n - len(carry):])), gates=[i % k if at is None else at for i in range(gates)], k=k, co=co, kid=kid), kid=kid)
        return b and (b[:n], b[n:])
    def fit(w, *want, gates=0, k=1, n=None, **more):
        """Attempts that end as asked on one message ("sign", "low", "z", "hints" or None), then gates and the message."""
        for i in range(600):
            if i % 100 == 0: atts, gs = w.fill(n or 4 * len(want) + 2, gates, k, **more)
            left, out, m = list(atts), [], b"m%d" % (i % 100)
            for x in want:
                a = next((a for a in left if x is None or (x(a, m) if callable(x) else w.stock(a, m).why == x)), None)
                if a is None: break
                left.remove(a); out.append(a)
            else: w.spare = left; return (*out, *gs, m)
        raise ValueError("no fit")


class Co(Seat):
    """The honest coordinator, with its network. Nothing here reads a clock: a timer fires when a party that is asked is slow. cheat maps a corrupt holder to its lies."""
    def __init__(g, w, co=1, slow=0.0, seed=1, silent=(), cheat={}, how={}):
        super().__init__(w.net, "coordinator"); g.w, g.co, g.me, g.N, g.f, g.all, g.rate, g.rng, g.silent, g.cheat, g.how = w, co, w.h[0], w.N, w.f, w.all, slow, np.random.default_rng(seed), set(silent), cheat, how
        g.named, g.owe, g.stat, g.wait, g.behind, g.held, g.n, g.log, g.at, g.used, g.tap = set(), set(), Counter(), [], set(), set(), 0, {}, Counter(), {}, None
        for j, c in cheat.items(): w.h[j].lie = c
    def talk(g, j, op, **q):
        w = g.w; m = w.pack(j, g.co, w.kid, dict(op=op, **q)); out = w.h[j].recv(**m)
        if g.tap: out = g.tap(j, m, out)
        if out is None or j and j not in w.bad and out["tag"] != link(w.links[g.co, j], w.kid, g.co, j, 0, 0, [naming(m["body"]), out["body"]], b"" if "an answer names its request" in g.net.drop else digest([m["num"], m["body"]])): return None
        return out["body"]
    def free(g): return [j for j in g.all if j not in g.named and j not in g.owe]
    def quick(g, who, need):
        """Those that answer before the timer, and the first 'need' answers of all. Honest parties answer at last."""
        who = [j for j in who if j not in g.silent]; g.rng.shuffle(who); who.sort(key=lambda j: j not in g.cheat); fast = [int(j) for j in who if j in g.cheat or g.rng.random() >= g.rate]
        return fast, (fast + [int(j) for j in who if j not in fast])[:need]
    def say(g, j, name, m): return g.cheat[j](name, m) if j in g.cheat else m
    def sift(g, got, good):
        """It names the sender of a message of another form. A refusal is silence."""
        got = {j: m for j, m in got.items() if m is not None}
        if not g.keeps("it names another form"): return got
        g.named |= {j for j, m in got.items() if not good(m)}; return {j: m for j, m in got.items() if good(m)}
    def post(g, on, op, **q):
        """A message on a chain, which each holder takes in order when it is next asked."""
        g.log.setdefault(on, []).append((op, q)); return g.talk(0, op, **q)
    def catch(g, chain, j):
        out, todo = None, g.log[chain][g.at[chain, j]:]; g.stat["late"] += len(todo) > 1; g.at[chain, j] = len(g.log[chain])
        for op, q in todo: out = g.talk(j, op, **q)
        return out
    def settle(g, chain): return {j: g.catch(chain, j) for j in g.all if j not in g.silent and j not in g.named}
    def round(g, chain, now, lst=None):
        c, f, more = g.me.ch[chain], g.f, {} if lst is None else dict(lst=lst); r, k = c.p.r + 1, max(x.k for x in now)
        free = g.free(); wide = min(k, max(len([j for j in free if j not in g.behind]) - 2 * f, 1)); fails = 0
        while True:
            fast, first = g.quick(free, 2 * f + wide); g.behind = set(free) - set(fast); got = {}; g.stat["slots %d" % wide] += 1
            for j in fast if wide > 1 else first if not fails else g.quick(free, g.N)[1]:
                g.catch(chain, j); m = g.talk(j, "ask", chain=chain, r=r, kk=wide, **more); got[j] = m and {a: g.say(j, a[0], v) for a, v in m.items()}
            got = g.sift(got, lambda ms: all(formed(x.ring, ms.get((x.name, b)), x.n) for x in now for b in range(len(bundles(x.k, wide))))); free = [j for j in free if j not in g.named]
            if len(got) >= 2 * f + wide: break
            fails += wide == 1
            if len(free) <= 2 * f or fails > 1: raise Stop("too few")
            g.stat["timers"] += 1; wide = 1
        reply = {}
        for x in now:
            cols = []
            for b, S in enumerate(bundles(x.k, wide)):
                use = list(got)[:2 * f + len(S)]; cols += [mix(x.ring, {j: got[j][x.name, b] for j in use}, slot(x.ring.fam, t)) for t in S]
                for j in use: g.used.setdefault(chain, {}).setdefault(j, {})[r, x.name, wide, b] = got[j][x.name, b]
            reply[x.name] = np.stack(cols, 1)
        if lst is not None: g.post(chain, "ask", chain=chain, r=r, kk=1, lst=lst, some=())
        return g.post(chain, "reply", chain=chain, r=r, values=reply, **more)
    def drive(g, chain):
        c, lists = g.me.ch[chain], {}
        while not c.done:
            if not getattr(c.p, "phase", False): g.round(chain, c.now); continue
            can = [j for j in g.free() if j not in g.held]; g.rng.shuffle(can); L = tuple(sorted(int(j) for j in can[:g.w.p["nd"]])); g.round(chain, [c.p.ask(L)], L); lists[L] = {}; g.held |= set(L); g.stat["most lists"] = max(g.stat["most lists"], len(lists))
            while True:      # lists stay open, a party that owes a list joins no new one, and the first whole list counts
                for j in g.quick(sorted(g.held), 0)[0]:
                    g.catch(chain, j); g.held.discard(j)
                    for u, got in lists.items():
                        if j in u and j not in got: got |= g.sift({j: g.talk(j, "deal", chain=chain, lst=u)}, dealer_form(c.d.k))
                whole = [u for u, got in lists.items() if len(got) == len(u)]
                if whole or len([j for j in g.free() if j not in g.held]) > 2 * g.f and len(lists) <= g.f: break
            if whole: g.stat["older list"] += whole[0] != L; g.held = set(); g.post(chain, "reply", chain=chain, r=c.p.r + 1, values=tuple(lists[whole[0]][j] for j in whole[0]), lst=whole[0])
    def number(g): g.n += 1; return g.n
    def signed(g, m, own): return type(m) is dict and type(m.get("tags")) is dict and like(m.get("points"), own)
    def toward(g, j, got): return {l: (m["points"], m["tags"].get(j)) for l, m in got.items() if l != j}
    def check(g, base):
        """True on a pass. On a failure the senders of used points give accounts."""
        audit, f = base[0] == "audit", g.f; chains = list(dict.fromkeys(a for a, _ in base[1])) if audit else [base[1]]
        for a in chains: g.settle(a)
        if not g.named and not g.owe and len(g.quick(g.all, 0)[0]) == g.N:
            n = g.number(); own = g.talk(0, "check", base=base, n=n, kind="all")["points"]; g.stat["by all"] += 1
            got = g.sift({j: g.say(j, ("all",), g.talk(j, "check", base=base, n=n, kind="all")) for j in g.all}, lambda m: g.signed(m, own))
            if len(got) == g.N and all(fit(RING[W], {j: m["points"][W] for j, m in got.items()}, 2 * f - 1) for W in own):
                if audit: return True
                if all([g.say(j, ("passed",), bool(g.talk(j, "tagged", check=(base, n), kind="all", got=g.toward(j, got)))) for j in g.all]): g.me.good(g.me.ch[base, n]); return True
        n = g.number(); me = (base, n); g.stat["by folds"] += 1; g.post(me, "check", base=base, n=n, kind="folds"); echo = {}
        c = g.me.ch[me]
        while not c.done: g.round(me, c.now)
        for j, m in g.settle(me).items(): echo[j] = g.say(j, ("echo",), m and m.get("echo")) or {}
        own = named(c.p.ends); ends = {j: g.say(j, ("ends",), g.talk(j, "tagged", check=me, kind="echo", got={l: t.get(j) for l, t in echo.items() if l != j and type(t) is dict})) for j in g.quick(list(echo), g.N)[1]}
        ends = g.sift(ends, lambda m: g.signed(m, own)); on = g.decode({j: rings(m["points"]) for j, m in ends.items()})
        if holds(c.d.k, {j: rings(ends[j]["points"]) for j in on}):
            for j in echo if not audit else (): g.stat["left behind"] += not g.talk(j, "tagged", check=me, kind="ends", got=g.toward(j, ends)) and j not in g.cheat
            if not audit: g.me.good(c)
            return True
        g.stat["failed"] += 1
        if base[0] == "batch":      # parties that hold the echoes send their points of each dealer's row
            mine = g.talk(0, "dealers", check=me); got = {j: g.talk(j, "dealers", check=me) for j in ends}
            for a in mine:
                pts = g.sift({j: m and g.say(j, ("row", a), m[a]) for j, m in got.items()}, lambda m: like(m, mine[a])); on = g.decode({j: rings(m) for j, m in pts.items()})
                if any(mix(RING[W], {j: pts[j][W] for j in on}, 0).any() for W in mine[a]): g.named.add(a)
        some = {u for _, u in base[1]} if audit else {base[-1]}; mine = lambda a, x: base[0] == "batch" or a == me or any((a, x[1][-1]) == u for u in (base[1] if audit else [base[1:]]))
        for j in g.free():
            used = {("check" if a == me else a,) + x: m for a in chains + [me] for x, m in g.used.get(a, {}).get(j, {}).items() if mine(a, x)}
            if used: g.owe.add(j); g.trial(j, c, list(used), list(used.values()))
        for a in chains if not audit else (): g.post(a, "release", chain=a); g.settle(a)
        return False
    def decode(g, pts, must=None):
        on = decode(pts, g.f, must) if g.keeps("2f + 1 points fit") else list(pts)[:g.f + 1] + [a for a in list(pts)[g.f + 1:] if fit_all(pts, list(pts)[:g.f + 1], a)]
        if on is None: raise Stop("no fit")
        g.named |= set(pts) - set(on); return on
    def trial(g, j, c, names, msgs):
        """An account. 2f + 1 points that fit, with 0 for the prover, clear it. It is named at f + 1 reports, or once reports and points that fit with another value come from 2f + 1 parties."""
        how = g.how.get(j) if j in g.cheat else None
        if how == "silent" or j in g.silent: return
        if how: g.w.h[j].lie = lambda name, v, *a: how == "level" if name == "level of an account" else v
        pf = g.talk(j, "account", check=c.d.name, names=names, **(dict(msgs=msgs) if how else {}))
        if how: g.w.h[j].lie = g.cheat[j]
        if pf is None: return
        sm = g.me.summarize(j, c, names, msgs, pf) if g.keeps("the summary is formed from the messages") else pf["sm"]; zero = {W: RING[W].zero(1) for W in sm["c"]}; pts, bad = {}, set()
        for n, l in enumerate(l for l in g.all if l not in g.silent and l not in g.named):
            if l == j: continue
            m = g.talk(l, "summary", sm=sm, tag=b"" if how == "tags" and n % 2 or how == "no tags" else pf["tags"].get(l))
            if l in g.cheat: m = dict(points=zero) if j in g.cheat else dict(report=True) if g.how.get(l) == "tags" else m
            for x in g.say(l, ("answers",), [m]):      # a cheater may send several, and the first of each kind counts
                if x and "report" in x: bad.add(l)
                elif x and l not in pts: pts[l] = g.say(l, ("answer",), x["points"])
        pts = {l: rings(m) for l, m in g.sift(pts, lambda m: like(m, zero)).items()}; on = decode(pts | {j: rings(zero)}, g.f, j)
        told = bad if g.keeps("reports and points count together") else set(); both = lambda fit: len(told | fit) if g.keeps("answers of distinct parties") else len(told) + len(fit)
        other = lambda b: any(mix(W, {a: pts[a][W] for a in b}, j).any() for W in rings(zero)) and both({a for a in pts if fit_all(pts, b, a)}) > 2 * g.f
        if len(bad) > g.f or not on and any(map(other, combinations(pts, g.f + 1))): g.named.add(j); g.owe.discard(j)
        elif on: g.owe.discard(j); g.named |= set(pts) - set(on)
    def opening(g, run, i, what, at):
        """Bare points from f + 1 parties, the reply, and then tagged points of one hashed sum. Gives the value that parties accept, and what their count gives."""
        while True:
            own = g.talk(0, "opening", run=run, i=i, what=what); got = {}
            for j in g.quick(g.free(), g.N)[1]:
                if len(got) <= g.f: got |= g.sift({j: g.say(j, (what,), g.talk(j, "opening", run=run, i=i, what=what))}, lambda v: formed(P, v, len(own)))
            V = mix(P, got, at); mine = g.talk(0, "opened", run=run, i=i, what=what, values=V); h, want = mine["h"], g.me.ch[run].got[i, mine["h"]].want; chi = values(F, len(V), None, "chi", h)
            pts = g.sift({j: g.say(j, ("test",), g.talk(j, "opened", run=run, i=i, what=what, values=V)) for j in g.quick([j for j in g.all if j not in g.named], g.N)[1]}, lambda m: g.signed(m, mine["points"]))
            true = {j: pts[j]["points"]["F"] for j in g.decode({j: rings(m["points"]) for j, m in pts.items()})}
            if (mix(F, true, at) == want).all(): break
            g.named |= {j for j in got if (mix(F, true, j) != F.total(F.sc(got[j], chi))).any()}; g.stat["openings again"] += 1
        for j in pts: g.stat["left behind"] += not g.talk(j, "tested", run=run, i=i, h=h, got=g.toward(j, pts)) and j not in g.cheat
        return V, g.me.count(g.me.ch[run], i, g.me.ch[run].end[i], what, V)
    def serve(g, atts, gates, msg):
        """One run. Gives the end of each attempt that was reached and a signature."""
        w = g.w; [w.h[j].approve(kid=w.kid, message=msg) for j in g.all]; q = dict(M=msg, attempts=tuple(atts), gates=tuple(gates)); run = g.talk(0, "run", **q)["run"]; g.log[run] = [("run", q)]; c = g.me.ch[run]; g.last = run
        g.drive(run); ends, out = {i: "low" if len(c.p.by[i]) < c.d.atts[i].k + 4 else "z" for i in c.ref}, None; g.wait += [(run, i) for i in c.ref]
        for i in [i for i in range(len(atts)) if i not in c.closed]:
            if not g.check(("run", run, i)): return ends | {i: "failed"}, None
            at = slot(2, c.d.atts[i].slot); V, end = g.opening(run, i, "low", at)
            if end == "band": g.stat["band"] += 1; end = g.opening(run, i, "band", at)[1]
            ends[i] = end
            if end == "hints": continue
            h, order = c.p.head[i], g.quick(g.free(), g.N)[1]; ask = lambda who: g.sift({j: g.say(j, ("z",), g.talk(j, "sign", run=run, i=i)) for j in who}, lambda v: formed(P, v, 1280)); got = ask(order[:g.f + 1])
            if len(got) <= g.f: got |= ask(order[g.f + 1:])
            sig = lambda pts: w.g.signature(Box(z=centre(mix(P, pts, at).reshape(5, 256)), ct=h.ct, c=h.c, w1=h.w1.reshape(6, 256))); out = sig(got)
            if w.p["omega"] == 55 and not w.g.verify(out, msg) and g.keeps("Verify"): got |= ask([j for j in order if j not in got]); out = sig({j: got[j] for j in g.decode({j: {P: v} for j, v in got.items()})})
            break
        g.settle(run); g.post(run, "release", chain=run); g.me.close(c, None, "release"); g.settle(run)
        return ends, out
    def audit(g, size=1):
        """Refused attempts, in lists of this size. check() picks the kind. Gives False if a check failed."""
        good = True
        while len(g.wait) >= size and g.wait: some, g.wait = tuple(g.wait[:size]), g.wait[size:]; good &= g.check(("audit", some))
        return good
    def small(g, k, attempts=()):
        """A small batch on points. Gives its name and whether it passed."""
        q = g.w.request(attempts=attempts, gates=(0,), k=k, small=True, co=g.co); rid = g.talk(0, "batch", **q)["rid"]; g.log[rid] = [("batch", q)]; g.drive(rid); return rid, g.check(("batch", rid))
def fit_all(pts, on, a): return all((mix(W, {b: pts[b][W] for b in on}, a) == v).all() for W, v in pts[a].items())
