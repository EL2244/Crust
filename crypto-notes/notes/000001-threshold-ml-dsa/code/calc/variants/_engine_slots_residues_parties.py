"""Parties for engine_slots_residues.py: the packed rounding on dealt residues, as messages. Values are linear forms in hidden streams."""
import random

from _engine_slots_residues_top import Supply, Top, fitted, handed, plain as summed, window
from _inputs_kit import *

CODES = dict(five=(((1, 1, 1, 0, 0), (0, 0, 1, 1, 1)), (0, 1, 2, 3, 4)),      # two rows, and the place of the dealer of each column
             sets=(((1, 1, 0, 0), (0, 0, 1, 1)), (0, 1, 2, 3)),                # rows of f ones, with a summand of a set
             three=(((1, 1, 1, 0, 0, 0), (0, 0, 0, 1, 1, 1)), (0, 1, 2, 0, 1, 2)))
GROUPS = 2                                  # sets of k attempts in a batch
num = lambda b: int.from_bytes(b, "little") % PRIME
total = lambda xs: sum(xs, Lin())


def weights(x, nodes):
    out = []
    for n in nodes:
        top = low = 1
        for m in nodes:
            if m != n:
                top, low = top * (x - m) % PRIME, low * (n - m) % PRIME
        out.append(top * pow(low, -1, PRIME) % PRIME)
    return out


def read(x, nodes, vals): return total(v * w for v, w in zip(map(lin, vals), weights(x, nodes)))
def lin(v): return v if isinstance(v, Lin) else Lin(v)
def times(a, b): return lin(b) * lin(a).c.get(0, 0)      # the left factor is a number


def profile(N=7, M=7, f=2, k=2, T=3, **more):
    return dict(N=N, M=M, f=f, k=k, T=T, points=list(range(1, N + 1)), slots=[-s % PRIME for s in range(k)], unpacked=True, tags=True, low="shares", mask="single", top="hand", topmask="single", openers=T, code="five", equal=False) | more


def roles(p, q):
    """The dealer of column u in slot t. A request names a turn for each slot."""
    return {(u, t): q["who"][(d + q["turn"][t]) % len(q["who"])] for u, d in enumerate(CODES[p["code"]][1]) for t in range(p["k"])}


def sources(p, q):
    """Name, owner (None if drawn), degree, and whether all slots are equal."""
    f, D = p["f"], p["f"] + p["k"] - 1
    if q["kind"] == "key":
        out = [(("s", i), None, f, False) for i in range(2)]
        for v in q["who"]:
            for form in ("packed", "unpacked") if p["unpacked"] else ("packed",):
                out += [(("K", form, v, i), v, D if form == "packed" else f, form == "packed") for i in range(2)]
                out += [(("mu", form, v, i), None, f, False) for i in range(2)]
        return out
    packed = q["form"] == "packed"
    out = [(("nu", J), J, f, False) for J in sorted(set(roles(p, q).values()))]
    out += [(("R", g, i, s), None, D if packed else f, packed and p["equal"]) for g in range(GROUPS) for i in range(2) for s in range(1 if packed else p["k"])]
    wide = packed and p["mask"] == "packed"
    return out + [(("z", g, v, s), None, D if wide else f, False) for g in range(GROUPS) for v in q["S"] for s in range(1 if wide else p["k"])]


class Scene(Net, Supply):
    """Pair keys, and the ideal parts: the test of form, the check of rows and the proof of the link."""

    def start(n, p, C):
        n.p, n.C, n.numbers, n.apart, n.key, n.wires, n.mark = p, set(C), {}, [], None, {}, n.rng.bytes(8)
        key = {(a, b): n.rng.bytes(32) for a in range(p["N"]) for b in range(a + 1, p["N"])}
        n.tell(*(k for (a, b), k in key.items() if {a, b} & n.C))
        n.who = [Holder(n, j, {a + b - j: k for (a, b), k in key.items() if j in (a, b)}) for j in range(p["N"])]
        return all(h.take_profile(profile=p) for h in n.who)

    def judge(n, handed):
        """handed maps each party to its digest, its sources with degrees and points, and its rows. A row sums terms (factor, slot, point, point or None)."""
        H = [j for j in handed if j not in n.C]
        if any(handed[j] is None for j in H) or len({handed[j]["g"] for j in H}) > 1:
            return False
        x = [n.p["points"][j] for j in H]
        for name, (d, _) in handed[H[0]]["fit"].items():
            pts = [handed[j]["fit"][name][1] for j in H]
            if any(read(x[i], x[:d + 1], pts[:d + 1]) != pts[i] for i in range(d + 1, len(H))):
                return False
        at = lambda r, t, c, s: read(n.p["slots"][s], x, [handed[j]["rows"][r][t][c] for j in H])
        for r, row in enumerate(handed[H[0]]["rows"] if n.asks("C17 sum", handed[H[0]]) else ()):
            if total((at(r, t, 2, s) if b is None else times(at(r, t, 2, s), at(r, t, 3, s))) * w for t, (w, s, _, b) in enumerate(row)) != Lin():
                return False
        return all(e == total(n.numbers[handed[H[0]]["rid"], J][u] * w for u, w in ws.items()) - n.numbers[handed[H[0]]["rid"], J]["nu"] for J, e, ws in handed[H[0]]["notes"]) and n.lists(handed, H)

    def asks(n, rule, handed):
        """A clause of C17. An unpacked batch runs the check of the dealt file (C3, C15), where no play drops a test."""
        n.met.add(rule)
        return handed.get("unpacked") or rule not in n.drop

    def lists(n, handed, H):
        """What the last lists add to the equation on the slots: the degrees of both lists on honest points, and a sum of traces that reads no hidden part of y_0.
        The equation and the test on y_0 stand for one clause of C17, the sum of traces."""
        M, p, rows = list(handed), n.p, handed[H[0]]["rows"]
        k, D = p["k"], p["f"] + p["k"] - 1
        if not rows or len(H) < D + k:      # among fewer honest parties, cheaters bend the first list
            return True
        rnd, x = random.Random(repr(handed[H[0]]["g"])), lambda who: [p["points"][j] for j in who]
        I, L = {j: weights(p["points"][j], p["slots"]) for j in H}, {s: dict(zip(M, weights(p["slots"][s], x(M)))) for s in range(k)}
        (hat, bar, Y), one = ({j: Lin() for j in H} for _ in range(3)), rnd.randrange(1, PRIME)
        for r, row in enumerate(rows):
            om = rnd.randrange(1, PRIME)
            for t, (w, s, _, b) in enumerate(row):
                co = one if b is None else rnd.randrange(1, PRIME)
                for j in H:
                    a = lin(handed[j]["rows"][r][t][2]) * (om * w * co)
                    hat[j], bar[j] = hat[j] + a * I[j][s], bar[j] + a * L[s][j]
                    Y[j] += Lin() if b is None else lin(handed[j]["rows"][r][t][3]) * co
        fits = lambda v, d: all(read(x(H)[i], x(H)[:d + 1], [v[j] for j in H[:d + 1]]) == v[H[i]] for i in range(d + 1, len(H)))
        if handed[H[0]].get("unpacked"):      # all terms are linear and join one entry, whose list has degree f
            return fits({j: total(lin(a) * w for row in handed[j]["rows"] for w, _, a, _ in row) for j in H}, p["f"])
        C, top = [j for j in M if j in n.C], H[:D + k]
        hid = lambda e, t: t ** e * functools.reduce(lambda u, c: u * (t - p["points"][c]), C, 1) % PRIME
        gap = lambda e: total(read(a, x(top), [hat[j] for j in top]) * hid(e, a) for a in p["slots"]) - total(bar[j] * hid(e, p["points"][j]) for j in H)
        degrees = not n.asks("C17 degrees", {}) or fits(hat, D + k - 1) and fits(Y, D)
        return degrees and (not n.asks("C17 sum", {}) or all(gap(e) == Lin() for e in range(D + 1 - len(C))))

    def part(n, message, owner):
        """Shows a message. Parts that read the tag key of an honest owner are kept apart, since the adversary lacks these numbers."""
        for name, form in (message or {}).items():
            (n.forms if owner(name) in n.C else n.apart).append(form)

    def shown(n, targets, wide):
        """The number of independent sums of the targets that the view fixes. The wide view also holds the parts that were kept apart."""
        known = n.close()
        hid = {v for (k, _, _), v in n.var.items() if k not in known}

        def grow(piv, forms):
            got = 0
            for form in forms:
                r = {k: v for k, v in form.c.items() if k in hid}
                while r:
                    lead = max(r)
                    if lead not in piv:
                        inv = pow(r[lead], -1, PRIME)
                        piv[lead] = {k: v * inv % PRIME for k, v in r.items()}
                        got += 1
                        break
                    t, p = r[lead], piv[lead]
                    r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
            return got
        piv = {}
        grow(piv, n.forms + n.apart * wide)
        return len(targets) - grow(piv, targets)


class Holder(Party, Top):
    def __init__(s, net, j, pair):
        super().__init__(net, j, j in net.C)
        s.j, s.pair, s.lie, s.store, s.run, s.mem, s.salt = j, pair, {}, None, None, {}, None

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def pick(s, rule, own, told, named=False):
        """A copy in a message. Cheaters form a value that the name hashes as honest parties do."""
        return own if told is None or (s.forms if named else s.keeps)(rule) else told

    def flow(s, l, *label): return s.net.stream(s.pair[l], 1, *label)[0]
    def pad(s, who, *label): return total(s.flow(l, *label) * (1 if s.j < l else -1) for l in who if l != s.j)
    def x(s, who): return [s.p["points"][l] for l in who]
    def L(s, who, slot): return weights(s.p["slots"][slot], s.x(who))[who.index(s.j)]

    @step("profile")
    def take_profile(s, profile):
        p = profile
        s.need(A2_bounds=p["M"] <= p["N"] and 2 <= p["k"] <= min(p["M"] - 2 * p["f"], p["f"] + 1) and p["M"] >= 2 * (p["f"] + p["k"]) - 1,
               A3_apart=len(set(p["points"] + p["slots"])) == p["N"] + p["k"], D1_tags=p["tags"], D1_all_open=p["openers"] == p["T"], D1_no_packed_Low=p["low"] == "shares", D1_equal_slots=not p["equal"])
        s.p = p
        return True

    @step()
    def draw_salt(s):
        s.salt = s.fresh(64)
        return s.salt

    @step("kind", "who", "salts", "form?", "S?", "turn?", "window?", "panel?", "keyform?", "tagslot?")
    def join(s, **q):
        """Name and Deal. The message holds the value for Join, all lists and the told points."""
        p, who, key = s.p, q["who"], q["kind"] == "key"
        if s.salt is None or q["salts"][who.index(s.j)] != s.salt or not rising(who) or (s.store is None) != key:
            raise Refused("base")
        s.salt, D = None, p["f"] + p["k"] - 1
        if not key:
            s.need(C2_preparers=len(who) == p["M"], C3_form=q["form"] == "packed" or p["unpacked"], D3_signers=len(q["S"]) == p["T"] and rising(q["S"]) and set(q["S"]) <= set(who))
            s.need(D2_roles=q["form"] != "packed" or len(set(q["turn"])) == 1)
            have = q["form"] if ("K", q["form"], who[0], 0) in s.store else "packed"
            q["keyform"], q["topform"] = s.pick("C4 shape", have, q.get("keyform"), True), have
            s.need(C4_shape=q["keyform"] == q["topform"] == q["form"])
            own = who if q["form"] == "packed" else who[:2 * p["f"] + 1]
            q["window"], q["panel"] = s.pick("D9 all send", own, q.get("window"), True), s.pick("D11 panel", who[:D + 1], q.get("panel"), True)
            distinct = all(len(a) == len(set(a) & set(who)) for a in (q["window"], q["panel"]))
            s.need(C6_panels=distinct and len(q["window"]) > (2 * D if q["form"] == "packed" else 2 * p["f"]) and len(window(p, q)) > (2 * D if handed(p, q["form"])[0] else 2 * p["f"]) and len(q["panel"]) > D)
        elif len(who) != p["N"]:
            raise Refused("base")
        rid = H("name", q)
        r = s.run = dict(q=q, rid=rid, g=rid, stage="slices", src=sources(p, q), own={}, told={}, mine={}, words={}, role={} if key else roles(p, q), E=CODES[p["code"]][0])
        lists, others = {}, [l for l in who if l != s.j]
        for name, owner, d, equal in r["src"]:
            if owner in (None, s.j):
                draft = {l: s.draft(l, name, s.j) for l in others}
                base, U = others[:d + 1], others[d + 1:]
                poly = lambda t: read(t, s.x(base), [draft[l] for l in base])
                off = [poly(a) - poly(p["slots"][0]) if equal and "unequal" not in s.lie else Lin() for a in p["slots"]]
                lists[name] = dict(D={l: draft[l] - poly(p["points"][l]) for l in U}, off=off if equal else None)
                if name in s.lie:      # a cheater moves the points of its own source
                    lists[name]["D"] = {l: lists[name]["D"].get(l, Lin()) - s.lie[name](p["points"][l]) for l in others}
                r["own"][name] = poly(p["points"][s.j]) - read(p["points"][s.j], p["slots"], off)
                r["mine"][name] = poly(p["slots"][0])
                if owner == s.j:
                    r["words"][name] = {l: lists[name]["D"].get(l, Lin()) + read(p["points"][l], p["slots"], off) for l in others}
        told = {}
        if s.j in r["role"].values():
            seed = s.fresh()
            v = r["v"] = {(u, g, t): s.net.stream(seed, 1, "number", u, g, t)[0] for (u, t), J in r["role"].items() if J == s.j for g in range(GROUPS)}
            s.net.numbers[rid, s.j] = v | {"nu": r["mine"]["nu", s.j]}
            for u, g in sorted({a[:2] for a in v}) if q["form"] == "packed" else ():
                named = s.named(s.j)
                free = [l for l in who if l not in named]
                poly = lambda t: read(t, p["slots"] + s.x(free), [v.get((u, g, t), Lin()) for t in range(p["k"])] + [s.spread(l, s.j, u, g) for l in free])
                r["told"][s.j, u, g] = poly(p["points"][s.j])
                told |= {(l, u, g): poly(p["points"][l]) + s.spread(l, s.j, u, g, True) for l in named if l != s.j}
        return dict(macs={l: s.net.F(s.pair[l], "join", rid, s.j, l) for l in others}, lists=lists, told=told)

    def draft(s, l, name, dealer):
        label = ("deal", s.run["rid"], dealer, name)
        return Lin(num(s.net.F(s.pair[l], *label))) if name[0] == "K" else s.flow(l, *label)

    def named(s, J):
        who = s.run["q"]["who"]
        return [who[(who.index(J) + i) % len(who)] for i in range(s.p["k"])]

    def spread(s, l, J, u, g, pad=False):
        if not pad and not s.forms("D5 points from streams"):
            return Lin()
        return s.flow(l, "spread", s.run["rid"], J, s.j + l - J, u if s.forms("D5 position by column") else 0, g if s.forms("D5 position by wire") else 0)

    def stage(s, now, then):
        if not s.run or s.run["stage"] != now:
            raise Refused("base")
        s.run["stage"] = "stopped"
        return then

    @step("mac", "slices", "told")
    def take(s, mac, slices, told):
        """The private reply to Deal: the sum of Join, one merged value for each source, and told points."""
        r, nxt = s.run, s.stage("slices", "echo")
        q, want = r["q"], bytes(32)
        for l in q["who"]:
            want = xor(want, s.net.F(s.pair[l], "join", r["rid"], l, s.j)) if l != s.j else want
        if mac != want or set(slices) != {n for n, o, _, _ in r["src"] if o != s.j}:
            raise Refused("base")
        r["pt"] = {n: r["own"][n] if o == s.j else total(s.draft(l, n, l) for l in q["who"] if l != s.j and o in (None, l)) + r["own"].get(n, 0) - slices[n] for n, o, _, _ in r["src"]}
        for J, u in sorted({(J, u) for (u, _), J in r["role"].items() if J != s.j}) if q.get("form") == "packed" else ():
            for g in range(GROUPS):
                r["told"][J, u, g] = told[J, u, g] - s.spread(J, J, u, g, True) if s.j in s.named(J) else s.spread(J, J, u, g)
        r["took"], r["stage"] = slices, nxt
        return {l: s.echo(l, s.j, l, {n: w[l] for n, w in r["words"].items()}) for l in q["who"] if l != s.j}

    def echo(s, l, a, b, words):
        """The words hold the slices of owned sources, as in the dealt file, and by C10 the merged value of each one with a domain."""
        merged = () if s.forms("C10 words") else {n for n, _, _, equal in s.run["src"] if equal}
        return s.net.F(s.pair[l], "echo", s.run["rid"], a, b, {n: w for n, w in words.items() if n not in merged})

    @step("mac")
    def echoed(s, mac):
        """The first echo. Then the party hands its points to the ideal test of form."""
        r, nxt, want = s.run, s.stage("echo", "sum"), bytes(32)
        for l in r["q"]["who"]:
            want = xor(want, s.echo(l, l, s.j, {n: r["took"][n] for n, o, _, _ in r["src"] if o == l})) if l != s.j else want
        if mac != want:
            raise Refused("C10 words")
        r["stage"] = nxt
        return dict(g=r["g"], rid=r["rid"], fit={n: (d, r["pt"][n]) for n, _, d, _ in r["src"]}, rows=[], notes=[])

    def kept(s):
        """The places of key generation: form, owner, element and panel."""
        q, f, D = s.run["q"], s.p["f"], s.p["f"] + s.p["k"] - 1
        return [(n[1:], q["who"][:(D if n[1] == "packed" else f) + f + 1]) for n, _, _, _ in s.run["src"] if n[0] == "mu"]

    @step()
    def send_sum(s):
        """Key generation keeps each sigma. A batch sends its packed sum, or its exact sums."""
        r, nxt = s.run, s.stage("sum", "sums")
        q, pt, who = r["q"], r["pt"], r["q"]["who"]
        if q["kind"] == "key":
            out = {n: (times(pt["K", *n], pt["s", n[2]]) - pt["mu", *n]) * s.L(P, 0) + s.pad(P, "pad", 2, r["g"], n) for n, P in s.kept() if s.j in P}
        else:
            s.need(D7_waits=(r["rid"], "form") in s.net.verdicts or not s.forms("C11 form"))      # with the test dropped the wait holds nothing back
            R = r["R"] = lambda g, i, t: pt[("R", g, i, t) if s.forms("D7 own R") else ("R", 0, 0, t)]
            if q["form"] == "packed":
                out = {(g, i): total(w * r["E"][i][u] for (_, u, h), w in r["told"].items() if h == g) - R(g, i, 0) for g in range(GROUPS) for i in range(2)}
            else:
                out = {(g, i, t): r["v"][U[s.j], g, t] - R(g, i, t) * s.L(P, 0) + s.pad(P, "pad", 5, r["g"], g, i, t)
                       for g in range(GROUPS) for i in range(2) for t in range(s.p["k"]) for U in [{J: u for (u, a), J in r["role"].items() if a == t and r["E"][i][u]}] for P in [sorted(U)] if s.j in P}
        r["stage"] = nxt
        return out

    @step("reply")
    def take_sums(s, reply):
        """It forms the new wires. In a batch it sends notes of the link and terms of tags."""
        r, nxt = s.run, s.stage("sums", "notes")
        q, pt, p, k = r["q"], r["pt"], s.p, s.p["k"]
        r["g"] = H("chain", r["g"], reply)
        if q["kind"] == "key":
            if set(reply) != {n for n, _ in s.kept()}:
                raise Refused("base")
            r["sigma"] = {n: pt["mu", *n] + e for n, e in reply.items()}
            rows = [[(1, 0, pt["K", *n], pt["s", n[2]]), (-1, 0, w, None)] for n, w in r["sigma"].items()]
            rows += [[(1, t, pt["K", *n], None), (-1, 0, pt["K", *n], None)] for n in r["sigma"] if n[0] == "packed" and s.forms("D18 equal slots") for t in range(1, k)]
            r["stage"] = "verdict"
            return dict(g=r["g"], rid=r["rid"], fit={}, rows=rows, notes=[])
        packed, places = q["form"] == "packed", [(g, i, t) for g in range(GROUPS) for i in range(2) for t in range(k)]
        if set(reply) != set(places):
            raise Refused("base")
        r["x"] = {(g, i, t): r["R"](g, i, 0) + read(p["points"][s.j], p["slots"], [reply[g, i, u] for u in range(k)]) if packed else r["R"](g, i, t) + reply[g, i, t] for g, i, t in places}
        part = {a: s.of_set(*a[:2]) for a in places}
        r["x"] = {a: w + part[a] for a, w in r["x"].items()}
        r["side"] = {a: w - (part[a] if s.forms("D8 no wire of a set") else part[a] * 2) for a, w in r["x"].items()}
        r["lam"] = {(g, i, t): num(flow(8, "coin", r["g"], g, i, t if s.forms("D8 weights") else 0)) * s.forms("D8 ties") for g, i, t in places}
        r["ws"] = {J: {(u, g, t): sum(r["lam"][g, i, t] * r["E"][i][u] for i in range(2)) for (u, t), l in r["role"].items() if l == J for g in range(GROUPS)} for J in set(r["role"].values())}
        note = total(r["v"][a] * w for a, w in r["ws"][s.j].items()) - r["mine"]["nu", s.j] if s.j in r["ws"] else None
        W, tags = q["window"], {}
        for g, v, t in [(g, v, t) for g in range(GROUPS) for v in q["S"] for t in range(k)] if s.j in W else ():
            at = s.pick("D9 slot", t, (q.get("tagslot") or {}).get(t))
            z, zs = s.mask(g, v, t)
            tags[g, v, t] = total(times(s.store["K", q["keyform"], v, i], r["x"][g, i, at]) for i in range(2)) * s.L(W, at * packed) - z * s.L(W, zs) + s.pad(W, "pad", 6, r["g"], g, v, t)
        r["note"], r["stage"] = note, nxt
        return dict(note=note, tags=tags, tops=s.top_tags([(g, t) for g in range(GROUPS) for t in range(k)]))

    def of_set(s, g, i):
        """The point of the last summand of a row of f ones. The seed of the set is ideal: all outside the set hold it."""
        r, n, k = s.run, s.net, s.p["k"]
        U = sorted({J for (u, _), J in r["role"].items() if r["E"][i][u]})
        if len(U) != s.p["f"]:
            return Lin()
        seed = n.numbers.setdefault(("seed", r["rid"], i), n.rng.bytes(32))
        if n.C - set(U):
            n.tell(seed)
        X = n.numbers["set", r["rid"], g, i] = [n.stream(seed, 1, "set", g, t)[0] for t in range(k)]
        return read(s.p["points"][s.j], s.p["slots"] + s.x(U), X + [0] * len(U))

    def mask(s, g, v, t):
        """The point of the mask of a tag, and its slot."""
        g = g if s.forms("D9 own mask") else 0
        return (s.run["pt"]["z", g, v, t], 0) if ("z", g, v, 1) in s.run["pt"] else (s.run["pt"]["z", g, v, 0], t)

    @step("notes", "tau", "taut")
    def take_notes(s, notes, tau, taut):
        r, nxt = s.run, s.stage("notes", "verdict")
        q, packed = r["q"], r["q"]["form"] == "packed"
        if set(notes) != set(r["ws"]) or notes.get(s.j) != r["note"] or not set(tau) == set(taut) == {(g, t) for g in range(GROUPS) for t in range(s.p["k"]) if s.j in q["S"]}:
            raise Refused("base")
        r["g"], r["tau"], r["taut"], r["stage"] = H("chain", r["g"], notes), tau, taut, nxt
        row = [(1, 0, r["pt"]["nu", J] + e, None) for J, e in notes.items()] + [(-w, t * packed, r["side"][g, i, t], None) for (g, i, t), w in r["lam"].items()]
        return dict(g=r["g"], rid=r["rid"], fit={}, rows=[row], notes=[(J, e, r["ws"][J]) for J, e in notes.items()], unpacked=not packed)

    @step("S?")
    def passes(s, S=None):
        """The pass. A key is stored, or outputs are kept and handed off in this act."""
        r = s.run
        if r and r["stage"] == "done" and r["q"]["kind"] != "key" and not s.keeps("D11 once"):
            r["stage"] = "verdict"
        s.stage("verdict", None)
        q, p, k = r["q"], s.p, s.p["k"]
        if (r["rid"], r["g"]) not in s.net.verdicts:
            raise Refused("base")
        s.need(C11_form=(r["rid"], "form") in s.net.verdicts)
        if q["kind"] == "key":
            keep = lambda form: form == "packed" or s.forms("A10 keys of degree f")
            s.store = {n: w for n, w in r["pt"].items() if n[0] == "s" or n[0] == "K" and keep(n[1])}
            s.store |= {("sigma", *n): w if s.forms("A10 sigma of its own") else r["sigma"]["packed", *n[1:]] for n, w in r["sigma"].items() if keep(n[0])}
            s.store |= {("key", *n[1:]): w for n, w in r["mine"].items() if n[0] == "K" and keep(n[1])}
            s.store |= s.top_keys(r["rid"], q["who"], [form for form in ("packed", "unpacked")[:1 + p["unpacked"]] if keep(form)])
            s.run = None
            return True
        r["stage"], P, to = "done", q["panel"], s.pick("D11 S", q["S"], S)
        wires = {("x", g, i): r["x"][g, i, 0] for g in range(GROUPS) for i in range(2)} if q["form"] == "packed" else {}
        wires |= {("z", g, v): s.mask(g, v, 0)[0] for g in range(GROUPS) for v in q["S"] if wires and p["mask"] == "packed"}
        own = s.fresh() if s.forms("D12 fresh bytes") else None
        place = lambda n: n if s.forms("D11 position") else (n[0], 0, n[2])
        run = lambda j, i, n: s.flow(i + j - s.j, "hand", r["rid"], j, i, place(n)) if i != j else s.net.stream(own, 1, "own", place(n))[0] if own else Lin()
        delta = {n: w - total(run(s.j, i, n) for i in to) for n, w in wires.items()} if s.j in P else {}
        more, top = s.top_hand(to, own)
        if s.j in q["S"] and r["rid"] not in s.mem:
            share = {(*n, t): total(run(j, s.j, n) * w for j, w in zip(P, weights(p["slots"][t], s.x(P)))) for n in wires for t in range(k)}
            share |= {("x", g, i, t): w * s.L(q["S"], 0) for (g, i, t), w in r["x"].items() if not wires}
            share |= {("z", g, v, t): s.mask(g, v, t)[0] * s.L(q["S"], 0) for g in range(GROUPS) for v in q["S"] for t in range(k) if ("z", g, v) not in wires}
            s.mem[r["rid"]] = dict(S=q["S"], form=q["keyform"], share=share, tau=r["tau"], top=top, points=dict(r["x"]), state={(g, t): "ready" for g in range(GROUPS) for t in range(k)})
        return delta | more

    def restart(s):
        back = {} if s.keeps("A16 nothing comes back") else {n: m | dict(state=dict.fromkeys(m["state"], "ready")) for n, m in s.mem.items()}
        s.salt, s.run, s.mem = None, s.run if s.corrupt else None, back

    @step("rid", "attempt", "slot?", "maskslot?", "sigform?")
    def low(s, rid, attempt, slot=None, maskslot=None, sigform=None):
        """Shares of psi = x - c s, and terms toward each tag. Nothing leaves before the tag on the top has passed."""
        m = s.mem.get(rid)
        if not m or m["state"].get(attempt) != "told":
            raise Refused("base")
        label = (rid, attempt, m["message", attempt], m["told", attempt])
        (g, t), S, c = attempt, m["S"], challenge(*label)
        m["state"][attempt] = "open"
        a, b, form = s.pick("D14 slot of the value", t, slot), s.pick("D14 slot of the mask", t, maskslot), s.pick("D16 form", m["form"], sigform)
        O = S[:s.p["openers"]]
        if s.p["low"] == "points":
            psi = [m["points"][g, i, t] - s.store["s", i] * c[i] for i in range(2)]
        else:
            psi = [m["share"]["x", g, i, a] - s.store["s", i] * c[i] * s.L(O, 0) + s.pad(O, "low", label, i) for i in range(2)] if s.j in O else None
        to = {v: m["share"]["z", g, v, b] - total(s.store["sigma", form, v, i] * c[i] for i in range(2)) * s.L(S, 0) + s.pad(S, "tag", label, s.pad_name(v)) for v in S}
        m["mine", attempt] = to.pop(s.j)
        if psi and not s.forms("D15 one message"):      # the terms on the lasting wire go as a sum of their own
            term = [s.store["s", i] * -c[i] * s.L(O, 0) + s.pad(O, "term", label, i) for i in range(2)]
            psi = [a - b for a, b in zip(psi, term)] + term
        return dict(psi=psi, to=to)

    def pad_name(s, v): return v if s.forms("D16 pads name v") else 0

    @step("rid", "attempt", "psi", "sum")
    def test(s, rid, attempt, psi, sum):
        m = s.mem.get(rid)
        if not m or m["state"].get(attempt) != "open" or len(psi) != 2:
            raise Refused("base")
        del s.mem[rid]      # a failed tag ends the batch
        if s.p["tags"]:
            s.need(D16_equation=m["tau"][attempt] + sum + m["mine", attempt] == total(times(s.store["key", m["form"], s.j, i], psi[i]) for i in range(2)))
        m["state"][attempt], s.mem[rid] = "closed", m
        return psi


def challenge(*label): return [1 + num(flow(8, "c", label, i)) % (PRIME - 1) for i in range(2)]
