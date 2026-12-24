"""Steps after the message, a dealer and the coordinator for coverings_inputs.py (Tables B to D in proofs/seed-engine-coverings.md).

The signer is a model with one coefficient: a top W, a low part core - c s with a public window, a number gam c + r with a public test, and a response y + c s.
"""
from _coverings_holder import *

window, passes = lambda x: x % 4 != 0, lambda D: D % 2 == 0


class Signer(Holder):
    def at(s, att, was, now):
        a = held(s.att, att)
        if a["state"] != was and not s.corrupt:
            a["state"] = "closed"
            raise Refused("order")
        a["state"] = now
        return a

    def key(s, a, x, move=None):
        """The point of s or gam that steps after the message read."""
        key = s.keys[a["kid"]]
        return held(s.moves, move if move and not s.keeps("move from the record") else a["move"])[x] if a["p"].low and not key.get("dealt") else key["w"][x]

    def term(s, a, who, x, *label): return x * weight(s.me, who) + s.pad(a, who, *label, a["d"]) if s.me in who else None
    def fresh_value(s, a, *name, **k): return s.source(a | dict(name=a["d"]), "release", *name, low=a["p"].low, mine=True, **k)

    def mac(s, a, frm, to, *x): return H(s.runs[s.setups[a["setups"][0]]["run"]]["keys"][frm + to - s.me], a["d"], frm, to, *x)

    def shares(s, a, i, wire):
        """Terms for the tags of the others. Its own term stays in memory."""
        a["m", i] = {v: wire(v) * weight(s.me, a["S"]) + s.pad(a, a["S"], "tag", i, v, a["d"]) for v in a["S"]}
        return {v: x for v, x in a["m", i].items() if v != s.me}

    def tagged(s, a, i, total, x): return s.net.value(a["m", i][s.me] + total + a["got"]["tag", i, s.me] - (s.keys[a["kid"]].get("val", {}) | a["val"])["K", i] * x) == 0

    @step("att", "msg")
    def top(s, att, msg):
        if msg not in s.ok and not s.corrupt:
            raise Refused("approval")
        a = s.at(att, "ready", "top")
        a["d"], a["msg"] = H("d1", a["g"], msg), msg
        if a["p"].form == "packed":
            return [s.term(a, a["S"] if s.net.on("all send Top") else a["r"]["openers"], a["W"], "top"), s.shares(a, 1, lambda v: a["w"]["tag", 1, v])]
        return [s.term(a, a["r"]["openers"], a["W"], "top")]

    @step("att", "W", "tag", "move?")
    def low(s, att, W, tag, move=None):
        a = s.at(att, "top", "closed")
        s.need(tag_before_Low=lambda: a["p"].form != "packed" or s.tagged(a, 1, tag, W))
        a["state"], it = "low", held(s.items, a["core"])
        if it["state"] != ("bound", att) and not s.corrupt:
            raise Refused("base")
        it["state"], a["told"], a["c"], a["d"] = "spent", W, number("c", a["msg"], W), H(a["d"], W, move if a["p"].reading == "the digest reads the move" else None)
        a["psi"] = it["core"] - s.key(a, "s", move) * a["c"]
        if a["p"].form == "packed":
            return [a["w"]["corep"] - a["w"]["sp"] * a["c"] if s.me in a["r"]["bare"] else None]
        a["rest"] = [a["w"]["x", i] - s.key(a, "s") * number("c", a["msg"], W, i) for i in range(a["p"].more)]
        return [s.term(a, arc(a["S"], len(a["r"]["openers"]), a["p"].block(i)), x, "low", i) for i, x in enumerate([a["psi"]] + a["rest"])]

    @step("att", "psi", "rest", "kit", "move?")
    def mask(s, att, psi, rest, kit, move=None):
        a = s.at(att, "low", "closed")
        p, w, S = a["p"], a["w"], a["S"]
        if len(rest) != p.more:
            raise Refused("form")
        if not window(psi) and not s.corrupt:      # the window is a model, on the first place
            raise Refused("window")
        a.update(got_psi=psi, got_rest=rest, d=H(a["d"], psi, rest, kit))
        if p.tags or p.points:
            a["state"] = "mask"
        if p.tags:
            return [s.shares(a, 0, lambda v: w["tag", 0, v] - w["sig", v] * a["c"])] + ([] if p.form == "packed" else [s.shares(a, 1, lambda v: w["tag", 1, v])])
        if p.points:
            return {v: s.mac(a, s.me, v, "digest") for v in S if v != s.me}
        k = held(s.items, kit)
        s.need(kit_setups=k["setups"] == a["setups"])
        if k["state"] != "free" or (k["kid"], k["S"]) != (a["kid"], S):
            raise Refused("base")
        k["state"], a["state"], a["T"] = "spent", "mask", s.key(a, "gam", move) * a["c"] + k["r"]
        return [s.term(a, S, a["T"], "mask")]

    @step("att", "macs")
    def points(s, att, macs):
        a = s.at(att, "mask" if held(s.att, att)["p"].points else None, "closed")
        s.need(MACs_before_points=macs == {v: s.mac(a, v, s.me, "digest") for v in a["S"] if v != s.me})
        a["state"], a["point"] = "points", sum(((x - y) * number("chi", a["d"], i) for i, (x, y) in enumerate(zip([a["W"], a["psi"]] + a.get("rest", []), [a["told"], a["got_psi"]] + a["got_rest"]))), Lin())
        return [a["point"], {v: s.mac(a, s.me, v, "point", s.net.value(a["point"])) for v in a["S"] if v != s.me}]

    @step("att", "reply")
    def release(s, att, reply):
        a = s.at(att, "points" if held(s.att, att)["p"].points else "mask", "closed")
        p, S, v, out = a["p"], a["S"], s.net.value, {}
        if p.tags:
            good = all(s.tagged(a, i, reply[i], x) for i, x in enumerate((a["got_psi"], a["told"])[:2 - (p.form == "packed")]))
        elif p.points:
            s.need(MAC_on_a_point=lambda: set(reply) == set(S) - {s.me} and all(m == s.mac(a, j, s.me, "point", x) for j, (x, m) in reply.items()))
            pts, few = {j: x for j, (x, _) in reply.items()} | {s.me: v(a["point"])}, S[:(p.f if p.low else p.d) + 1]
            good = all(sum(pts[j] * weight(j, few, x) for j in few) % PRIME == y for x, y in [(0, 0)] + [(l + 1, pts[l]) for l in S])
        else:
            good, a["d"] = passes(reply), H(a["d"], reply)
        if not good and not s.corrupt:
            raise Refused("test")
        z = s.term(a, S, a["y"] + s.keys[a["kid"]]["w"]["s"] * a["c"], "z")
        for i in a["r"]["keepers"] if p.form in ("second", "low") and not p.points else ():
            keys = []
            for n, wire in enumerate((a["W"] - a["told"], a["psi"] - a["got_psi"], a["T"] - reply)):
                key, x = s.fresh_value(a, "key", i, n, owner=i)
                out[i, n] = s.term(a, S, key + times(s.fresh_value(a, "blind", i, n)[0], wire), "keys", i, n)
                keys.append(x)
            z = z + s.net.lock(keys, a["d"], i) if i == s.me else z
        return out | {"z": z}

    @step("att")
    def close(s, att):
        a = s.att.pop(att, None)
        if a and s.items[a["core"]]["state"] == ("bound", att):
            s.items[a["core"]]["state"] = "free"

    @step("att", "msg", "O", "S", "senders", "panel?")
    def run(s, att, msg, O, S, senders, panel=None):
        a = held(s.att, att)
        p = a["p"]
        s.need(size_of_O=len(set(O)) == len(O) == p.T, O_of_the_batch=not p.fixed or set(O) == set(a["S"]), all_of_a_free_O=p.fixed or set(O) in (set(senders), set(a["pre"])),
               senders_of_Top=len(set(senders)) == len(senders) > p.d and set(senders) <= set(O), senders_hold_S=set(S) <= set(senders))
        if not (len(set(S)) == len(S) > p.f and {s.me, *S} <= set(O) <= set(a["pre"])) or s.me in S and msg not in s.ok and not s.corrupt:
            raise Refused("base")
        a = s.at(att, "ready", "top")
        a.update(d=H("run", att, msg, O, S, senders), O=O, msg=msg, panel=panel if panel and not s.keeps("panels of a run") else arc(O, p.d + 1))
        return [s.term(a, senders, a["W"], "top")]

    def blinds(s, a, wire, n):
        a["m"] = {v: times(s.source(a | dict(name=a["g"]), "runblind", v, n)[0], wire) * weight(s.me, a["O"]) + s.pad(a, a["O"], "check", v, a["d"]) for v in a["O"]}
        return {v: x for v, x in a["m"].items() if v != s.me}

    @step("att", "n", "reply")
    def run_on(s, att, n, reply):
        a = s.at(att, ("top", 1, 2, 3)[n] if n in range(4) else None, n + 1)
        w, key = a["w"], s.keys[a["kid"]]["w"]["s"]
        if n in (1, 3) and (s.net.value(a["m"][s.me]) + reply) % PRIME and not s.corrupt:
            a["state"] = "closed"
            raise Refused("check")
        a["d"] = H(a["d"], reply if n in (0, 2) else 0)
        if n == 0:
            a["c"] = number("c", a["msg"], reply)
            return s.blinds(a, a["W"] - reply, 0)
        if n == 2:
            return s.blinds(a, w["core"] + key * a["c"] + w["m"] - reply, 1)
        return [s.term(a, a["panel"], w["core"] + key * a["c"] + w["m"] if n == 1 else a["y"] + key * a["c"], "open", n)]


class Dealer(Party):
    def setup(s, p, role, S, run):
        t, salt = terms_of(p, role, S, run, p.family(role, S)), s.fresh()
        seeds = {U: s.fresh() for U, _ in t["family"]}
        return {j: dict(link=s.name, terms=t, salt=salt, seeds={U: k for U, k in seeds.items() if j not in U}) for j in p.all}

    def key(s, p, setup):
        k, serac = s.fresh(), p.form in ("second", "low", "first")
        d = p.d if not serac and s.keeps("degree d") else p.f
        poly = lambda x, n, *name: {j: sum((s.net.draw(k, name, i) * pow(j + 1, i, PRIME) for i in range(1, n + 1)), x) for j in p.all}
        s.s, s.s2, zero = s.net.draw(k, "s"), s.net.draw(k, "s2"), lambda j: prod(j + 1 - a for a in LANES)
        gam = s.net.draw(k, "gam")
        s.net.val[next(iter(gam.c))] = s.net.value(s.s) ** 2 % PRIME
        w = {"s": poly(s.s, d, "s"), "gam": poly(gam, d, "gam")}
        top = p.d + 1 if s.keeps("packed degree") else p.d
        w["sp"] = {j: spread(j, [s.s, s.s2]) + sum((s.net.draw(k, "sp", i) * (zero(j) * pow(j + 1, i, PRIME)) for i in range(top - 1)), Lin()) for j in p.all}
        K = {(i, v): s.net.draw(k, "K", i, v) for i in range(2) for v in p.all if p.tags}
        w.update({("K", i, v): poly(x, d, "K", i, v) for (i, v), x in K.items()})
        w.update({("sig", v): poly(times(K[0, v], s.s), d, "sig", v) for v in p.all if p.tags})
        salt = s.fresh()
        return {j: dict(link=s.name, copy=p.hash, salt=salt, points={x: y[j] for x, y in w.items()}, val={("K", i): K[i, j] for i in range(2) if p.tags}, setup=setup) for j in p.all}


class Lead:
    """The coordinator and the callers. It sees all messages. Hooks change requests and replies."""

    def __init__(L, net, C=(0, 1), **fields):
        L.net, L.C, L.p = net, C, Prof(**fields)
        L.h = [Signer(net, j, j in C) for j in L.p.all]
        net.tell(bytes(32), *[L.h[j].own for j in C])
        L.good = [x for x in L.h if not x.corrupt]
        L.up = L.profile(L.p)
        L.run = L.pairs()

    def ask(L, who, call, **msg):
        out = {j: L.net.show(getattr(L.h[j], call)(**{k: v(j) if callable(v) else v for k, v in msg.items()})) for j in who}
        return None if any(x is None for x in out.values()) else out

    def profile(L, p): return all([x.take_profile(fields=p.fields) for x in L.h])

    def pairs(L, origin="run", stranger=None):
        """An ideal run of pair keys. A dealer as origin knows all keys, and a stranger those of its place."""
        name, k = L.net.rng.bytes(16), {ab: L.net.rng.bytes(32) for ab in combinations(L.p.all, 2)}
        L.net.tell(*[x for ab, x in k.items() if origin != "run" or set(ab) & {*L.C, stranger}])
        for x in L.h:
            x.runs[name] = dict(origin=origin, list=tuple("other" if j == stranger else y for j, y in enumerate(L.p.keys)), keys={l: k[min(l, x.me), max(l, x.me)] for l in L.p.all if l != x.me})
        return name

    def setup(L, role="U", S=None, p=None, run=None, first=None, early=lambda: None, fill=0, **more):
        who = L.p.all
        a = L.ask(who, "setup_salt", prof=(p or L.p).hash, role=role, S=S, run=run or L.run, first=first, **more)
        b = a and L.ask(who, "setup_send", salts=a)
        c = b and L.ask(who, "setup_echo", sent=lambda v: {j: b[j][v] + [bytes(32)] * fill for j in who})
        early()
        d = c and L.ask(who, "setup_store", macs=lambda v: {j: c[j][v] for j in who if j != v})
        return d and d[who[-1]]

    def admit(L, kid, name, p=None): return name and L.ask(L.p.all, "admit", kid=kid, prof=(p or L.p).hash, name=name) and name

    def dealt(L, dealer, role, S=None, p=None, at=None):
        m = dealer.setup(p or L.p, role, S, L.run)
        out = {j: L.h[j].take_setup(prof=(at or L.p).hash, role=role, S=S, run=L.run, **m[j]) for j in L.p.all}
        return all(out.values()) and out[8]

    def deal(L, dealer, U, p=None):
        m = dealer.key(p or L.p, U)
        out = {j: L.h[j].take_key(prof=L.p.hash, **m[j]) for j in L.p.all}
        L.net.show([m[j] for j in L.C])
        return all(out.values()) and out[8]

    def batch(L, kind, kid, setups, S=(), lie=lambda n, v, r: r, pre=None, salted=None, each={}, only=None, drawn=None, cheat=True, **q):
        pre, v = pre or L.p.all, L.net.value
        salts = drawn or L.ask(pre, "draw_salt", kid=kid, setups=salted or setups)
        q = dict(kind=kind, kid=kid, setups=setups, salts=salts, pre=pre, S=S, turn=0, core=None, move=None) | q
        a = salts and {j: L.net.show(L.h[j].request(**q | each.get(j, {}))) if cheat or j in S and j not in L.C else None for j in pre}
        if not a or None in a.values():
            return None
        m = L.ask(pre, "join", macs=lambda t: {j: a[j][t] for j in pre if j != t})
        b = L.h[pre[0]].b
        for n, row in enumerate(b["rounds"] if m else (), 1):
            e = {x[0]: v(sum((m[j][x[0]] for j in x[2] if j in pre), Lin())) for x in row}
            Z, part, out = b["r"]["Z"].get(n, []), parts(b["r"], n, row), {}
            for t in pre:
                told = lie(n, t, dict(e))
                cut = [{k: told[k] for k in part if part[k] == i} for i in range(len(Z))]
                cut = [H("part", n, L.h[t].b["g"], i, x) if t in Z[i] or told.get("hash") == i else x for i, x in enumerate(cut)]
                out[t] = dict(public={x[0]: told[x[0]] for x in row if x[1] != "loose" and x[0] not in part}, cut=cut, private={x[0]: told[x[0]] for x in row if x[1] == "loose" and x[0][2] == t})
            m = {t: L.net.show(L.h[t].round(**out[t])) for t in pre}
            if None in m.values():
                return None
        if not m:
            return None
        done = {t: L.h[t].finish(total=v(sum((m[j][t] for j in pre if j != t), Lin()))) for t in only or pre}
        return None if any(done[x.me] is None for x in L.good if x.me in done) else done[max(done)]

    def true(L, get, d=None, slot=0, who=None):
        """The value behind the points of the holders. Only the judge of a play reads it."""
        who = (who or L.p.all)[:(L.p.d if d is None else d) + 1]
        return sum((get(L.h[j]) * weight(j, who, slot) for j in who), Lin())

    def add(L, m, i=0): return L.net.value(sum((x[i] for x in m.values() if x[i] is not None), Lin()))
    def toward(L, m, t, i): return L.net.value(sum((x[i][t] for j, x in m.items() if j != t), Lin()))

    def sign(L, att, S, msg, kit=None, lie=lambda at, x: x, more={}, stop=None):
        """Gives the values that showed. 'z' is the form of the response, and 'fair' says that all true values passed."""
        p, v, out = L.p, L.net.value, {}
        for j in S:
            L.h[j].ok.add(msg)
        a = L.ask(S, "top", att=att, msg=msg)
        if not a or stop == "top":
            return out
        W = lie("W", L.add(a))
        b = L.ask(S, "low", att=att, W=W, tag=lambda t: L.toward(a, t, 1) if p.form == "packed" else None, **more)
        if not b:
            return out
        c, key = number("c", msg, W), L.true(lambda x: x.keys[L.kid]["w"]["s"])
        bare = [j for j in S if b[j][0] is not None]
        psi = lie("psi", v(sum((b[j][0] * weight(j, bare) for j in bare), Lin())) if p.form == "packed" else L.add(b))
        out.update(z=L.true(lambda x: x.att[att]["y"], who=S) + key * c, fair=False, psi=psi)
        rest = [L.add(b, i + 1) for i in range(p.more)]
        fair = W == L.W and psi == (L.core - v(key) * c) % PRIME and all(x == v(L.true(lambda y: y.att[att]["w"]["x", i], who=S) - key * number("c", msg, W, i)) for i, x in enumerate(rest))
        m = L.ask(S, "mask", att=att, psi=psi, rest=rest, kit=kit, **more)
        if not m:
            return out
        if p.tags:
            reply = lambda t: [L.toward(m, t, i) for i in range(len(m[t]))]
        elif p.points:
            m = L.ask(S, "points", att=att, macs=lambda t: {j: m[j][t] for j in S if j != t})
            if not m:
                return out
            reply = lambda t: lie(("points", t, v(m[t][0])), {j: (v(m[j][0]), m[j][1][t]) for j in S if j != t})
        else:
            D = lie("D", L.add(m))
            fair = fair and D == (v(key) ** 2 * c + L.r) % PRIME
            reply = lambda t: D
        old = len(L.net.locks)
        z = L.ask(S, "release", att=att, reply=reply)
        sums = {k: v(sum((z[j][k] for j in S), Lin())) for k in z[S[0]]} if z else {}
        shut = [k for keys, k in L.net.locks[old:] if all(v(x) in sums.values() for x in keys)]
        return out | dict(fair=fair, sent=bool(z), read=bool(z) and (sums["z"] - sum(number(k, ("lock",)) for k in shut) - v(out["z"])) % PRIME == 0)
