"""The calls and rules of the vector files for seed_engine.py, with section 6 of the engine and the lift of Serac,
and the order of the steps of a draw, a batch and a run."""
import hashlib, re
from types import SimpleNamespace as Obj
import numpy as np
from seed_engine_rings import *
from seed_engine_keys import draw_salt
from seed_engine_program import *
from seed_engine_check import check_of_batch, check_of_run
from seed_engine_batch import Reader, Round, Verdict, join

def word(w, n=64, j=None): return hashlib.shake_256((w if j is None else f"{w}/{j}").encode()).digest(n)
def letters(w): return b"" if w == "-" else w.encode()
def short(x): return hashlib.shake_256(x).hexdigest(4)
def sized(x): return f"{len(x)}:{short(x)}" if x else "0"
def each(xs): return " ".join(map(sized, xs))
def ints(w): return [] if w == "-" else [int(x) for x in w.split(",")]
def traffic(sent, replies): return f"sent {each(sent)} replies {sized(b''.join(replies))}"
def show(xs): return short(b"".join(np.ascontiguousarray(x, U).tobytes() for x in xs))

# ---------- section 6, and the lift ----------
def square_root(y, m):  # the root r <= (m - 1)/2, by Cipolla's rule
    need(pow(y, m // 2, m) == 1, "Test", "no square")
    a = next(a for a in range(1, m) if pow(a * a - y, m // 2, m) == m - 1)
    (u, v), d = (1, 0), a * a - y
    for bit in bin((m + 1) // 2)[2:]:
        u, v = (u * u + v * v * d) % m, 2 * u * v % m
        if bit == "1": u, v = (u * a + v * d) % m, (u + v * a) % m
    return min(u, m - u)
@functools.lru_cache(None)
def digits(opened):  # the lane that each digit reads
    y = [int(x) for x in opened.get()]
    spares = iter(i for i in range(len(y) - 8, len(y)) if y[i])
    at = [i if y[i] else next(spares, None) for i in range(len(y) - 8)]
    need(None not in at, "Test", "the spares run out")
    COUNT["spare of section 6"] += sum(i >= len(at) for i in at)
    COUNT["zero spare of section 6"] += sum(not y[i] for i in range(len(at), max(at) + 1))
    return at, [y[i] for i in at]
@functools.lru_cache(None)
def bit_factors(R, opened): at, y = digits(opened); return at, [pow(2 * square_root(x, R.m), -1, R.m) for x in y]
def bits(R, j, a, squares):
    at, c = bit_factors(R, squares)
    return R.add(R.times(c, a.pts(j)[at]), (R.m + 1) // 2)
def trits(R, j, a, squares, cubes):
    (at, y), (e, c) = digits(cubes), {Zq: (1862315, 1898495), ZS: (80552121248427, 16231567131392)}[R]
    s = [pow(x, e, R.m) for x in y]
    need(all(pow(r, 3, R.m) == x for r, x in zip(s, y)), "Test", "no cube")
    return R.sub(R.times([pow(r * c, -1, R.m) for r in s], a.pts(j)[at]), R.times([pow(r * r * c, -1, R.m) for r in s], squares.pts(j)[at]))
def lift(R, j, rho, theta, e=None):
    m, t = 2**R.held, theta.get().astype(object)
    need(not (t % 2).any(), "Test", "an odd reply")
    root, e = 0 * t, e.get().astype(object) if e else 0 * t
    for _ in range(R.held): root = (t - root * root) % m
    c = [(1 - 2 * b) * pow(-1 - 2 * r, -1, m) for b, r in zip(e, root)]
    return R.add(R.const(R.of_ints(e)), R.times(c, R.sub(rho.pts(j), R.const(R.of_ints(root)))))

class Engine(Program):
    def __init__(s, case, keys, earlier):
        a, N = case.arg, range(keys.N)
        s.case, s.earlier, s.names_of, every = case, earlier, {}, lambda w: list(N) if w == "all" else ints(w)
        if case.kind == "draw": super().__init__(keys, "draw", list(N), list(N), None, None, False, [word(a["name"])])
        elif "prepare" in a:
            prep, out, rid = every(a["prepare"]), every(a["outside"]), None
            if case.kind == "batch":
                body = letters(a["body"])
                s.request = word(a["kid"]) + keys.name + le(4, number(prep)) + le(4, number(out)) + le(4, len(body)) + body + b"".join(case.salts)
                rid = digest("name", le(4, len(s.request)) + s.request + letters(a["held"]))
            super().__init__(keys, "batch", prep, sorted(prep + out), every(a["wide"]), every(a["narrow"]), a["folds"] == "yes", [rid])
            s.g = [rid]
        else:
            attempts = [w.split("/") for w in a["attempts"].split(",")] if case.kind == "run" else []
            items = [digest("item", earlier[b].names[0] + le(2, int(x))) for b, x in attempts] or [None, None]
            order(len(set(items)) == len(attempts) or not attempts, "a name twice")
            super().__init__(keys, "run", every(a["online"]), every(a["online"]), None, None, a["folds"] == "yes", items, a["fixed"] == "yes")
            s.g = [digest("run", letters(a.get("request", "-")))]
    @staticmethod
    def salts(a, keys):
        every = lambda w: list(range(keys.N)) if w == "all" else ints(w)
        targets = sorted(every(a["prepare"]) + every(a["outside"]))
        return [draw_salt(keys, j, word(a["kid"]), word(a["salts"], 64, j), word(a.get("share", ""), 64, j)) for j in targets]

    # ---------- rules ----------
    def set(s, w): return {"all": list(range(s.keys.N)), "preparers": s.prep, "wide": s.wide, "narrow": s.narrow}.get(w) or ints(w)
    def whole_numbers(s, rule, n, j=None, own=False, t=None):  # lane by lane, from left to right
        def read(w):
            if w[0] == "#": return np.frombuffer(word(w[1:], 8 * n, j if own else None), U).astype(object)
            if w.isdigit(): return np.array([int(w)] * n, object)
            get = lambda x: x.known(j) if isinstance(x, Wire) else x.get() if isinstance(x, Public) else x.weights()[t]
            return np.concatenate([get(s.names_of[x]).astype(object) for x in w.split(",")])[:n]
        words = rule.split()
        x = read(words[0])
        for step, w in zip(words[1::2], words[2::2]):
            y = read(w)
            x = np.roll(x, -y[0]) if step == "turn" else {"+": np.add, "*": np.multiply, "%": np.mod, ">>": np.right_shift}[step](x, y)
        return list(x)
    def terms(s, rule, R, n):  # a function of a holder and of the way to read a wire
        def one(x, j, get):
            call = re.fullmatch(r"(\w+)\((.*)\)", x)
            if call:
                args = [s.names_of[w] for w in call[2].split(",")]
                if call[1] != "pack": return {"bits": bits, "trits": trits, "lift": lift}[call[1]](R, j, *args)
                S = args[0].ring
                return S.sums(fill(S, args[0].pts(j), -(-args[0].n // R.g) * R.g).reshape(-1, R.g), R.basis)
            if "." in x: return s.earlier[x.split(".")[0]].names_of[x.split(".")[1]].pts(j)
            w = s.names_of.get(x)
            return get(w, j) if isinstance(w, Wire) else R.const(R.of_ints([int(v) for v in w.get()] if w else [int(x)] * n))
        def term(x, j, get):
            c, _, x = x.rpartition("*")
            y = one(x, j, get)[:n]
            return R.times([int(v) for v in s.names_of[c].get()[:n]] if c in s.names_of else [int(c or 1)], y)
        return lambda j, get: total(R, [term(x, j, get) for x in rule.split("+")])
    def linear(s, R, n, after, f, knows):  # a wire that reads points and known values by one rule
        return Wire(R, n, s.slot_of(R), after, lambda j: f(j, lambda w, j: w.pts(j)), lambda j: f(j, lambda w, j: w.val(j)), knows)
    def form(s, text, n=None):
        products, linear, star = [], [], None
        for x in text.split("+"):
            if x.startswith("star("): star = [s.names_of[w] for w in x[5:-1].split(",")]
            elif "*" in x: products.append([s.names_of[w] for w in x.split("*")])
            else: linear.append(s.names_of[x])
        return Form(n or min(w.n for w in sum(products, linear)), products, linear, star)

    # ---------- calls ----------
    def call(s, names, text):
        text, _, rule = text.partition(" : ")
        w, N = text.split(), s.names_of
        opt = lambda key, none=None: w[w.index(key) + 1] if key in w else none
        after, n = int(opt("after", 0)), next((int(x) for x in w[1:] if x.isdigit()), 0)
        by = s.set(opt("by")) if w[0] in ("keep", "open", "loose", "sum", "cut") else None
        R, verb = s.ring(w[1]) if w[0] in ("source", "input", "given", "loose") and w[1] != "public" else None, w[0]
        if verb in ("keep", "open") and w[1] not in ("dot", "parts"): form = s.form(w[1])
        elif w[1:2] == ["dot"]: form = Form(N[w[2]].n, linear=[N[opt("plus")]] if "plus" in w else [], dot=N[w[2]])
        out = []
        if verb in ("note", "sum", "cut", "paired", "in", "on"): s.only(True, verb)
        if verb in ("given", "picks"): s.given(after)
        if verb in ("zeros", "pick", "picks"): s.uses.add("picks" if verb == "picks" else "ten")
        if verb == "source" and w[-1] == "second": out = s.second(R, n)
        elif verb == "source":
            within = number(ints(opt("within", "-")))
            family = ("all",) if w[3] == "all" else ("one", number(ints(w[4]))) if w[3] == "one" else ("known", int(w[4]), within)
            order(w[3] == "all" or not (isinstance(R, Power) or R is ZF), "this ring takes all sets")
            out = [s.source(R, n, s.family(family))]
        elif verb == "small": out = s.small_source(n)
        elif verb == "paired": out = map(s.source(Zq, n, slot=0, apart=object(), slots=[0, s.slot]).get, [0, s.slot])
        elif text.startswith("in all slots"): out = s.source(s.K, n, slot=0, apart=object(), slots=range(s.keys.slots)).values()
        elif verb == "of":
            V, n = s.family(("one", number(ints(w[1]))))[1], int(w[2])
            value, slot = lambda j: s.bits.of_ints(s.whole_numbers(rule, n, j)), s.slot
            out = [Wire(s.bits, n, slot, after, lambda j: s.bits.scale(phi(s.E, V, slot, j), value(j)), value, set(range(s.keys.N)) - set(members(V)))]
        elif verb == "input":
            order(R in (s.bits, Zq), "the ring of an input")
            out = [s.input(R, n, int(opt("from")), int(opt("round")), lambda j: R.of_ints(s.whole_numbers(rule, n, j)))]
        elif verb == "note":
            out = [s.place("note", Zq, n, int(opt("round")), [int(opt("from"))], lambda j: Zq.of_ints(s.whole_numbers(rule, n, j))).public]
        elif verb in ("sum", "cut"):
            def x(j):
                d = Zq.of_ints(s.whole_numbers(rule, n, j, True))
                if "point" in w: d = Zq.add(d, Zq.scale(L(Zq, by, N[opt("point")].slot, j), N[opt("point")].pts(j)[:n]))
                if "but" in w and int(opt("but")) == j: d[int(w[-2])] = int(w[-1])
                return d
            pl = s.place(verb, Zq, n, int(opt("round")), by, x)
            out = [pl.public]
            if verb == "cut":
                pl.cut = c = Obj(**{k: int(opt(k)) for k in ("group", "cell", "reply", "offset")})
                order(0 < c.reply <= c.cell <= 13 and c.offset < 2**13 and n % c.group == 0, "a cut place")
                out.append(Public(s.bits, len(by) * n // pl.cut.group, pl.round, lambda: pl.void))
        elif verb == "given" and not R: out = [Public(s.bits, n, after, lambda: s.bits.of_ints(s.whole_numbers(rule, n)))]
        elif verb == "given":
            if "known" in w: s.only(False, "known values"), order(R is s.bits, "known values are bits")
            out = [s.linear(R, n, after, s.terms(rule, R, n), ints(opt("known", "-")))]
        elif verb == "picks": out = [Public(Zq, n, after, lambda: np.array(s.whole_numbers(rule, n), object), False)]
        elif verb == "add":
            read = [N[x] for x in re.split(r"[+*]", w[1]) if x in N]
            wires = [x for x in read if isinstance(x, Wire)]
            s.reads(wires)
            n, knows = wires[0].n, set.intersection(*(x.knows for x in wires))
            out = [s.linear(s.bits, n, max(x.after for x in read), s.terms(w[1], s.bits, n), knows)]
        elif verb == "join":
            runs = [(N[a], int(b), int(c)) for a, b, c in (x.split("/") for x in w[1].split(","))]
            s.reads([a for a, *_ in runs])
            joined = lambda j, get: np.concatenate([get(a, j)[b:b + c] for a, b, c in runs])
            out = [s.linear(s.bits, sum(c for *_, c in runs), max(a.after for a, *_ in runs), joined, set.intersection(*(a.knows for a, *_ in runs)))]
        elif verb == "zeros": out = [s.linear(s.bits, n, 0, lambda j, get: s.bits.zero(n), range(s.keys.N))]
        elif verb == "pick":
            wires, picks = [N[x] for x in w[1].split(",")], N[opt("by")]
            lanes = sum(x.n for x in wires)
            s.reads(wires)
            out = [s.linear(s.bits, picks.n, max(x.after for x in wires + [picks]), lambda j, get: np.concatenate(
                [get(x, j) for x in wires] + [s.bits.zero(1)])[[min(i, lanes) for i in picks.get()]], ())]
        elif verb == "low": out = [s.low(N[w[1]])]
        elif verb == "dot":
            side = lambda key: (N[opt(key)], *map(int, w[w.index(key) + 2:][:3]))
            out = [Dot(side("left"), side("right"), tuple(map(int, w[-4:])))]
        elif verb == "keep": out = s.keep(form, by, after, s.low(N[opt("under")], True) if "under" in w else None, ints(opt("also", "-")))
        elif verb == "open" and w[1] == "parts":
            parts = [N[x] for x in w[2].split(",")]
            out = [s.open(Form(parts[0].n, linear=parts), by, after, True).public]
        elif verb == "open": out = [s.open(form, by, after).public]
        elif verb == "loose":
            mask, mask.private = s.loose(R, n, lambda j: s.form(rule, n).at(j), int(opt("to")), by, int(opt("round")))
            out = [mask]
        elif verb == "claim": s.claim(s.form(w[1]))
        elif verb == "tie": out = [s.tie([N[x] for x in w[-1].split(",")], w[1] == "parts")]
        elif verb == "factors": out = [Obj(n=n, after=after, ring=Zq, get=lambda: [Zq.of_ints(s.whole_numbers(rule, n, t=t)) for t in range(9)])]
        elif verb == "numbers":
            t = N[opt("in") or opt("by")]
            factors = t.get if "by" in w else lambda: [t.ring.times([int(opt("times"))], x) for x in t.weights()]
            wires = [(N[a], int(b)) for a, b in (x.split("/") for x in w[1].split(","))]
            s.number(wires, int(opt("from")), t, getattr(t, "after", 0), factors, int(opt("times", 0)))
        elif verb == "early":
            pl = s.early((N[w[2]], *map(int, w[3:6])), N[opt("dot")], N[opt("plus")], int(opt("round")))
            out = [pl, pl.public]
        elif verb == "late": out = [s.late(N[w[1]], after)]
        elif text.startswith("check ring"): s.bits_W = n
        elif verb == "check": check_of_run(s, after)
        elif verb == "turn":
            order(n < s.keys.slots, "no such slot")
            s.slot = n
        elif verb == "follow": s.follow = True
        elif verb == "pack": s.packing = w[1] == "on"
        elif verb == "seal":
            order(s.guards, "seals with no guards")
            s.sealing = w[1] == "on"
        elif verb == "guards":
            s.guards, s.lean = s.set(w[1]), "lean" in w
            s.panel(s.guards, 1), order(not s.places and (not s.run or s.guards == s.prep), "late guards, or others than O")
        elif verb == "named":
            s.attempt, s.position = int(w[1]), int(w[2])
            order(s.run and s.attempt < len(s.names) and s.position < 2**16, "named")
        elif verb == "output": s.outputs.add(N[w[1]])
        elif text == "in parts": s.in_parts = True
        elif text == "on a covering": s.covering = True
        else: raise ValueError("no such call: " + text)
        N.update(zip(names, out, strict=verb != "keep"))

    # ---------- the steps, with the lines that show them ----------
    def grow(s):  # takes the calls up to the next point of growth, and gives its round
        while s.calls and not s.calls[0][1].startswith("grow"): s.call(*s.calls.pop(0))
        if s.kind == "batch": check_of_batch(s)
        s.close()
        if s.calls: return int(s.calls.pop(0)[1].split()[-1])
    @staticmethod
    def starts(case, keys, program):  # builds a program and plays no round
        try:
            s = Engine(case, keys, None)
            s.calls = [(names.split(), text) for names, _, text in (call.rpartition(" = ") for call in program.split(" ; "))]
            while s.calls: s.sent = s.grow()
        except Stop as stop: return str(stop).split(":")[0]
        return "starts"
    def standing(s, r):
        items, known = s.names_of.items(), ("K", "F", "PS") if s.kind == "draw" else ("bits", "q", "p", "K", "F")
        wires = [(k, x) for k, x in items if isinstance(x, Wire) and x.after == r and not (s.kind == "draw" and x.ring is Zq)]
        groups = {"points": [(k, map(x.pts, s.targets)) for k, x in wires],
                  "known": [(k, map(x.val, sorted(x.knows & set(s.targets)))) for k, x in wires if x.source and x.knows and x.ring.name in known],
                  "opened": [(k, [x.get()]) for k, x in items if isinstance(x, Public) and x.after == r and x.shown],
                  "private": [(k, [x.private.reply]) for k, x in items if hasattr(x, "private") and x.private.round == r]}
        shown = [(name, group) for name, group in groups.items() if group or s.kind == "draw" and name == "known"]
        return " ".join(name + "".join(f" {k}:{show(x)}" for k, x in group) for name, group in shown)
    def lines_out(s):
        s.calls = list(s.case.calls)
        grow, g0 = s.grow(), s.names[0] if s.kind == "draw" else s.g[0]
        if s.kind == "draw":
            yield "drawn", s.standing(0)
            return
        if s.run: yield "names", g0[:16].hex() + " items " + " ".join(x[:8].hex() for x in s.names)
        else: yield from (("request", f"{sized(s.request)} rid {g0[:16].hex()}"), ("join", traffic(*join(s, g0))))
        r = 0
        while True:
            for step in s.at_level.pop(r, []): step(s.coins)  # the coins serve first the levels of this round and then weights
            while grow == r: s.sent = r; grow = s.grow()
            for step in s.at_weights.pop(r, []): step(s.coins)
            if s.standing(r): yield f"after {r}", s.standing(r)
            if r == (s.last or max([grow or 0] + [x.round for x in s.places + s.checks])): break
            r += 1
            sent, replies = Round(s, r).run()
            yield f"round {r}", f"g {s.g[r][:8].hex()} {traffic(sent, replies)}"
        if s.run:
            yield "last", f"{s.g[r][:16].hex()} verdicts {','.join(str(c.round) for c in s.checks)}"
            return
        v = Verdict(s, s.checks[0], s.g[r])
        sent = {j: v.send(j) for j in s.targets}
        sums = v.sums({j: Reader(x) for j, x in sent.items()})
        yield "verdict", traffic(sent.values(), sums.values()) + " ends " + " ".join("pass" if v.test(j, Reader(sums[j])) else "Test" for j in s.targets)
        yield "last", f"{s.g[r][:16].hex()} key {digest('keyname', s.g[r])[:8].hex()}"
