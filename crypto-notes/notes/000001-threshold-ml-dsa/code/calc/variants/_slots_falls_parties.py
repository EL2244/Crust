"""Holders and world for slots_falls_inputs.py. Values are linear forms modulo a prime, and a net plays the real run or a game of the proof."""
from itertools import combinations

from _inputs_kit import *

p, SIX, n_ = PRIME, ("rho", "t", "top", "low", "band", "z"), 4      # n_ places in each step
def through(zeros, at, x):
    """The polynomial with these zeros and the value 1 at the point at, read at x."""
    out = 1
    for z in zeros: out = out * (x - z) * pow(at - z, -1, p) % p
    return out
def rank(A):
    A, r = A % p, 0
    for c in range(A.shape[1]):
        k = np.nonzero(A[r:, c])[0]
        if not len(k): continue
        A[[r, r + k[0]]] = A[[r + k[0], r]]; A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
        x = A[:, c].copy(); x[r] = 0; A = (A - x[:, None] * A[r]) % p; r += 1
        if r == len(A): break
    return r


class World(Net):
    """mode is real, B (members of B carry the shifts) or E (the first honest sender does, and at a bundle the first kappa holders). Keys, fresh runs, batches, marks and checks are ideal.
    With wide, kappa members of B carry at each bundle, also beside masked fill."""
    def start(n, prof, mode="real", B=(), corrupt=(), bare=False, wide=False):
        n.prof, n.mode, n.B, n.C, n.wide, N, f, k = prof, mode, tuple(B), set(), wide, prof["N"], prof["f"], prof["kappa"]
        n.all, n.slots = tuple(range(1, N + 1)), [-s % p for s in range(k)]
        n.seeds = {U: n.rng.bytes(32) for U in combinations(n.all, f)}; n.pairs = {x: n.rng.bytes(32) for x in combinations(n.all, 2)}
        g = (N - f - 1) // max(k - 1, 1); first = n.all[:f + g * (k - 1) + 1]
        anchors = [a for i in range(g) for a in combinations(first[i::g], k)] * (not bare)
        n.covers = {b: n.rng.bytes(32) for b in sorted({tuple(sorted(a + (j,))) for a in anchors for j in n.all if j not in a})}
        n.marked = set()      # attempts with a mark, from an ideal test
        n.view, n.flags, n.tokens, n.labels, n.rows, n.shift, n.first = [], [], {}, {}, {}, {}, {}
        n.key = {x: n.secret(n_) for x in ("s1", "s2")}
        n.told = {x: n.see([v - n.value(("key", x), i) for i, v in enumerate(s)]) for x, s in n.key.items()}
        mine = lambda d, j, out: {U: x for U, x in d.items() if (j in U) != out}
        n.at = {j: Holder(n, j, mine(n.seeds, j, True), mine(n.pairs, j, False), mine(n.covers, j, False)) for j in n.all}
        for j in corrupt: n.at[j].corrupt = True; n.fall(j)
        return all([x.profile(**prof) for x in n.at.values()])
    def see(n, x):
        k = len(n.forms); n.show(x); n.view += n.forms[k:]
        return x
    def on(n, atts): return [a for a in atts if a not in n.marked][:1]      # the first attempt with no mark goes on
    def token(n, x): return n.tokens.setdefault(x, len(n.tokens))      # the hash reads a form through its ordinal, so both games name their streams alike
    def value(n, name, i, slot=0): return sum(n.stream(k, i + 1, name)[i] for k in n.seeds.values())
    def fall(n, j):
        x = n.at[j]; n.C.add(j); n.flags.append(("fall", j))
        n.tell(*x.seeds.values(), *x.pairs.values(), *x.covers.values(), *[k for d in list(x.chains.values()) + [c for r in x.runs.values() for c in r["keys"].values()] for k in d.values()])
    def chains(n, *names):      # a fresh run gives first keys, in memory
        for a in names if n.prof["result"] == "erased" else ():
            for (j, l), k in {x: n.rng.bytes(32) for x in n.pairs}.items():
                for u, v in ((j, l), (l, j)):
                    n.at[u].chains.setdefault(a, {})[v] = k
                    if u in n.C: n.tell(k)
    def named(n, r, t):
        """The value that the view must show at a place: the true one, or in a game that of the system V."""
        if n.mode == "real" or t["step"] not in SIX or t["fill"]: return t["form"](n.value)
        own = r["g0"] if n.mode == "E" or n.prof["senders"]["top"] in ("bundle", "all") else None
        return n.stream(b"V", 1, t["step"], t["att"], t["i"], None if t["step"] in ("rho", "t") else own)[0]
    def carry(n, j, r, places, senders, label):
        """What the game adds to the message of j. A bundle has no senders and one place or None for each slot."""
        n.labels.setdefault(label, (r, places, senders, set()))[3].add(j)
        d = [Lin() if t is None else n.named(r, t) - t["form"](n.value) for t in places]
        for t, x in zip(places, d):
            if t: n.shift[r["g0"], t["step"], t["att"], t["i"]] = x
        if senders:
            h = n.first.setdefault(label, j) if n.mode == "E" and j not in n.C else next((l for l in n.B if l in senders), None)
            return d[0] if h == j else Lin()
        few = n.prof["few"] if label[1] in ("top", "low", "z") and not n.wide else None      # fewer carriers serve in runs only
        B = (n.all if n.mode == "E" else n.B)[:few or len(n.slots)]; a = n.slots[:len(B)]
        return sum(x * through([l for l in n.all if l not in B] + [b for b in a if b != u], u, j) for x, u in zip(d, a)) if j in B else Lin()
    def enter(n, g, j, rows): n.rows.setdefault(g, {})[j] = rows
    def passes(n, g, O):
        """The ideal check: all of O have entered on one view, and each row holds, where the value of V counts as the true reply."""
        got = n.rows.get(g, {})
        ok = set(O) <= set(got) and all(sum(got[j][i][1] * through([l for l in O if l != j], j, n.slots[s]) for j in O) + n.shift.get(name, Lin()) == Lin() for i, (s, _, name) in enumerate(got[O[0]]))
        n.flags.append(("check", ok))
        return ok
    def end(n):
        for r, places, senders, sent in n.labels.values():
            if set(senders) - n.C <= sent if senders else len(sent - n.C) > len(n.all) - len(n.C) - len(n.slots):
                n.see([n.named(r, t) for t in places if t and t["step"] in SIX and not t["fill"]])
        return n
    def split(n, forms):
        known, name = n.close(), {v: k for k, v in n.var.items()}
        hid = sorted({v for x in forms for v in x.c if v and (v not in name or name[v][0] not in known)})
        return np.array([[x.c.get(v, 0) for v in hid] for x in forms], np.int64).reshape(len(forms), -1), [{name.get(v, 0): c for v, c in x.c.items() if v not in hid} for x in forms]
    def shows(n, form):
        A = n.split(n.view + [form])[0]
        return rank(A) == rank(A[:-1])


def same(a, b):
    """True if the two views have one distribution, given all that known keys give. Key, nonces and the values of V are uniform here, so this test does not see sums on the key, which fixes() counts."""
    if a.flags != b.flags or len(a.view) != len(b.view): return False
    (A, u), (B, v) = a.split(a.view), b.split(b.view); cols = sorted({k for d in u + v for k in d}, key=repr)
    D = np.array([[x.get(k, 0) - y.get(k, 0) for k in cols] for x, y in zip(u, v)], np.int64).reshape(len(u), -1)
    return rank(A) == rank(B) == rank(np.concatenate([A, B, D], 1))


class Holder(Party):
    def __init__(s, net, j, seeds, pairs, covers):
        super().__init__(net, j); s.j, s.seeds, s.pairs, s.covers = j, seeds, pairs, covers
        s.prof, s.stored, s.ready, s.gates, s.approved, s.runs, s.chains = None, False, set(), set(), set(), {}, {}
    def keeps(s, rule):      # corrupt holders follow the code, so they form values as all others do
        s.net.met.add(rule)
        return rule not in s.net.drop
    def base(s, ok):      # a test of a base file
        if not ok and not s.corrupt: raise Refused("base")
    def point(s, name, i, slot): return sum(s.net.stream(k, i + 1, name)[i] * through(U, s.net.slots[slot], s.j) for U, k in s.seeds.items())

    @step("result", "lift", "N", "f", "T", "kappa", "few", "streams", "servers", "senders", "panels", "pattern", "cap")
    def profile(s, **P):
        N, f, T, k, few, by, res = (P[x] for x in ("N", "f", "T", "kappa", "few", "senders", "result"))
        packed = {x for x in SIX if by[x] == "bundle"}
        s.base(res in (4, "erased") and not (res == "erased" and P["lift"]) and N <= 31 and P["streams"] in ("F", "pages") and not P["servers"])
        s.base(2 * f < T <= N and k <= min(N - 2 * f, f + 1) and (T == N or 2 * T - N > f) and "band" not in packed and (T == N or packed <= {"rho", "t"}))
        s.base(all(by[x] in ("bundle", "all", "panel") or (x, by[x]) == ("top", "S") for x in SIX) and all(max(x) < T for x in P["panels"]) and max(P["pattern"]) < k)
        s.base(by["top"] in ("all", "bundle") or T == N and res != "erased")
        s.need(panel_size=all(len(set(x)) == len(x) > f for x in P["panels"]))
        if few is not None:
            s.base(res == 4 and 1 <= few <= k)
            s.need(three_packed={"top", "low", "z"} <= packed, first_slots=max(P["pattern"]) < few, key_under_pads=not packed & {"rho", "t"},
                   room_for_bundles=P["cap"] * max(map(P["pattern"].count, range(k))) <= 2 * n_)
        if res == "erased": s.need(erased_Top="top" not in packed, erased_Low_and_Release=not packed & {"low", "z"}, erased_key=not packed & {"rho", "t"})
        s.prof = P
        return True

    def place(s, step, att, i, form, slot, kept=False, fill=False): return dict(step=step, att=att, i=i, form=form, slot=slot, kept=kept, fill=fill)
    def program(s, r, step):
        pat, k, c, told, out = s.prof["pattern"], s.prof["kappa"], r.get("c"), s.net.told, []
        key = lambda get, x, i, t: get(("key", x), i, t) + told[x][i]
        for a in s.net.on(r["atts"]) if step in ("low", "band", "z") else r["atts"]:
            for i in range(1 if step == "band" else n_):
                t = i % k if step in ("rho", "t", "fetch", "shift") else pat[i]
                form = dict(rho=lambda g, i=i, t=t: g("rho", i, t), t=lambda g, i=i, t=t: 5 * key(g, "s1", i, t) + key(g, "s2", i, t),
                            top=lambda g, a=a, i=i, t=t: g((a, "w1"), i, t),
                            fetch=lambda g, a=a, i=i, t=t: c[a] * key(g, "s2", i, t) - g(("runmask", a), i, t),
                            shift=lambda g, a=a, i=i, t=t: g((a, "zeta"), i, t) + g(("runmask", a), i, t) + r["e"]["fetch", a, i],
                            low=lambda g, a=a, i=i, t=t: g((a, "x"), i, t) + c[a] * key(g, "s2", i, t) + g((r["gate"], "m"), i, t),
                            band=lambda g, i=i, t=t: g((r["gate"], "m"), i, t), z=lambda g, a=a, i=i, t=t: g((a, "y"), i, t) + c[a] * key(g, "s1", i, t))[step]
                out.append(s.place(step, a, i, form, t, step == "fetch"))
        return out
    def fill(s, r, step, att, b, slot):
        if not s.keeps("a mask at fill"): return None
        at = ("top", "low", "z").index(step) * s.keeps("step in the position"), b * s.keeps("bundle in the position"), (slot - s.prof["few"]) * s.keeps("slot in the position")
        pos = n_ * s.keeps("fill apart") + (at[0] * 2 * n_ + at[1]) * (s.prof["kappa"] - s.prof["few"]) + at[2]      # masks of Fetch take 0 to n_ - 1, and a step has room for 2 n_ bundles
        name = ("runmask", att if s.keeps("attempt in the label") else (att[0], "fill", r["atts"].index(att)))
        return s.place(step, att, ("fill", b, slot), lambda g: -g(name, pos, slot), slot, True, True)
    def send(s, r):
        """The message of the next round: points of bundles, and terms under pads."""
        net, P, O, steps = s.net, s.prof, r["O"], r["steps"].pop(0); r["r"] += 1
        out, r["sent"] = dict(bundles={}, terms={}), []
        for step in steps:
            how, places = P["senders"].get(step) or ("bundle" if step == "fetch" and P["T"] == P["N"] else "all"), s.program(r, step)
            r["sent"] += places
            if how == "bundle" and not s.covers: how = "panel"      # the unpacked form
            if how == "bundle":
                rows = [[t for t in places if t["slot"] == u] for u in range(P["kappa"])]
                for b in range(max(map(len, rows))):
                    here = [x[b] if b < len(x) else None for x in rows]; first = min((t["att"] for t in here if t), key=r["atts"].index)
                    if P["few"] is not None and step in ("top", "low", "z"): here = [t or (s.fill(r, step, first, b, u) if u >= P["few"] else None) for u, t in enumerate(here)]
                    r["sent"] += [t for t in here if t and t["fill"]]
                    m = sum(t["form"](s.point) * through([x for x in net.slots if x != net.slots[u]], net.slots[u], s.j) for u, t in enumerate(here) if t)
                    lab = ("cover", r["r"], r["g"], step)
                    m += sum(net.stream(k, b + 1, lab, "set-up", B)[b] * through(net.slots + [l for l in net.all if l not in B], B[0], s.j) for B, k in s.covers.items())
                    out["bundles"][step, b] = m + net.carry(s.j, r, here, None, (r["g"], step, b))
                continue
            for t in places:
                by = O if how == "all" else r["S"] if how == "S" else r["panel"] or tuple(sorted(O)[x] for x in P["panels"][t["i"] % len(P["panels"])])
                if s.j not in by: continue
                keys = r["keys"].get(t["att"]) or {l: s.pairs[min(l, s.j), max(l, s.j)] for l in by if l != s.j}
                m = t["form"](s.point) * through([l for l in by if l != s.j], s.j, net.slots[t["slot"]])
                m += sum(net.stream(keys[l], 1, "pad", r["r"], r["g"], step, t["att"], t["i"])[0] * (1 if l > s.j else -1) for l in by if l != s.j)
                out["terms"][step, t["att"], t["i"]] = m + net.carry(s.j, r, [t], by, (r["g"], step, t["att"], t["i"]))
        if r["keys"] and (steps != ("fetch",) or not out["bundles"] or s.keeps("chains step at bundles")):
            r["keys"] = {a: {l: net.F(k, "next") for l, k in d.items()} for a, d in r["keys"].items()}
        return out
    def run(s, g0, O, S, atts, steps, panel, **more):
        keys = {a: (dict(s.chains[a]) if s.corrupt else s.chains.pop(a)) for a in atts if a in s.chains}
        s.base(s.prof["result"] != "erased" or len(keys) == len(atts))
        s.runs[g0] = dict(g0=g0, g=g0, O=O, S=S, atts=atts, steps=steps, panel=panel, keys=keys, r=0, e={}, rows=[], **more)
        return s.runs[g0]

    @step("panel?")
    def keygen(s, panel=None):
        s.base(s.prof and not s.stored and not s.runs); s.need(senders_from_the_profile=panel is None)
        s.need(anchors_for_a_packed_key=bool(s.covers) or "bundle" not in (s.prof["senders"]["rho"], s.prof["senders"]["t"]))
        return s.send(s.run(H("keygen", panel), s.net.all, (), ("key",), [("rho",), ("t",), "check", "store"], panel))
    @step("attempts", "gates")
    def passed(s, attempts, gates): s.ready |= set(attempts); s.gates |= set(gates)      # from the ideal batch
    @step("message")
    def approve(s, message): s.approved.add(message)
    def mac(s, g0, a, v): return s.net.F(s.pairs[min(a, v), max(a, v)], "approve", g0, a, v)
    @step("O", "S", "message", "attempts", "gate", "panel?")
    def request(s, O, S, message, attempts, gate, panel=None):
        P = s.prof
        s.base(s.stored and len(set(O)) == len(O) == P["T"] and s.j in O and set(S) <= set(O) and len(set(S)) == len(S) > P["f"] and len(set(attempts)) == len(attempts) <= P["cap"])
        s.base(set(attempts) <= s.ready and gate in s.gates and (s.j not in S or message in s.approved))
        s.base(s.covers or P["T"] < P["N"]); s.need(senders_from_the_profile=panel is None)
        s.ready -= set(attempts); s.gates -= {gate}; g0 = H("run", O, S, message, attempts, gate, panel)
        s.run(g0, O, S, attempts, ["approval", ("top",), ("fetch",), ("shift",), "check", ("low",), "check", ("band",), "check", ("z",)], panel, gate=gate,
              c={a: 2 + int.from_bytes(H("c", a, message)[:1], "big") for a in attempts})
        return dict(run=g0, macs={v: s.mac(g0, s.j, v) for v in O if v != s.j and s.j in S})
    def open(s, run, what):
        r = s.runs.get(run); s.base(r and r["steps"] and (r["steps"][0] == what if what else not isinstance(r["steps"][0], str) or r["steps"][0] == "check" and "in" not in r))
        return r
    def shut(s, r, ok):
        if not ok and not s.corrupt: r["steps"].clear(); r["keys"].clear(); raise Refused("base")
    @step("run", "total")
    def approval(s, run, total):
        r, want = s.open(run, "approval"), bytes(32)
        for a in r["S"]: want = xor(want, s.mac(run, a, s.j)) if a != s.j else want
        s.shut(r, total == want); r["steps"].pop(0)
        return s.send(r)
    @step("run", "values")
    def reply(s, run, values):
        r = s.open(run, None); want = {(t["step"], t["att"], t["i"]) for t in r["sent"] if not t["fill"]}; more = {(t["step"], t["att"], t["i"]) for t in r["sent"] if t["fill"]}
        s.shut(r, want <= set(values) <= want | more)
        if set(values) > want and s.keeps("no reply at fill"): r["steps"].clear(); r["keys"].clear(); raise Refused("no reply at fill")
        r["e"] |= values; r["g"] = H("chain", r["r"], r["g"], [(k, s.net.token(values[k])) for k in sorted(values, key=repr)])
        for t in r["sent"]:
            name = (t["step"], t["att"], t["i"])
            if not t["fill"] or not s.keeps("no row at fill"): r["rows"].append((t["slot"], t["form"](s.point) - values.get(name, Lin()), (run,) + name))
        if r["steps"][0] != "check": return s.send(r)
        s.net.enter(r["g"], s.j, r["rows"]); r["rows"], r["in"] = [], True
        return "check"
    @step("run")
    def verdict(s, run):
        r = s.open(run, "check"); s.base(r.pop("in", False)); s.shut(r, s.net.passes(r["g"], r["O"])); r["steps"].pop(0)
        if r["steps"][0] != "store": return s.send(r)
        s.stored = True; s.runs.pop(run)
        return "stored"
