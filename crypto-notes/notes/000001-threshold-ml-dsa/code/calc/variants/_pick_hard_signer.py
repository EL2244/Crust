"""A process of a signer, second part: steps 6 to 15 on one nonce, in the chain form, with or without the round for the verdict."""
from _pick_hard_core import CELLS, CUT, MOD, Q, uniform
from _pick_hard_pool import *

DIGITS = (8, 7, 7, 7, 7, 7, 5)


class Signer(Pool):
    def state(s, n, *at):
        s.must(n in s.p.get("nonce", ()), lambda: at[0] == "fresh" or s.p["nonce"][n]["at"] in at)
        s.need(fresh_nonce=s.p["nonce"][n]["at"] in at)
        return s.p["nonce"][n]

    def end(s, n):
        st = s.p["nonce"][n]; st["at"] = "ended"
        if s.keeps("front wiped"):
            s.wipe("front", n)
        for kind in ("search", "spare"):
            s.p[kind] = ["free" if x == ("held", n) else x for x in s.p[kind]]
        return dict(values=None)

    def wipe(s, *part): s.p["wiped"] = s.p.get("wiped", frozenset()) | {part}
    def stored(s, *part): return s.corrupt or part not in s.p.get("wiped", ())

    def veil(s, n):
        return sum((1 if s.i < j else -1) * uniform(s.c.k * s.c.n, Q, "veil", s.pair(j), s.named(n)) for j in s.others())

    named = lambda s, n: (s.p["sid"] if s.keeps("veils name pool") else 0, n if s.keeps("veils name nonce") else 0)

    @step("n")
    def commit(s, n):
        st, c, p = s.state(n, "fresh"), s.c, s.p
        s.must(s.stored("g", n))
        coins = s.coins("commit coins", p["trunk"] if s.keeps("trunk in coins") else 0, n if s.keeps("nonce in coins") else 0)
        coins = flow(64, "commit", (p["sid"], s.i, n) if s.keeps("names in commit") else s.i, s.hedge(coins))
        late, seed = s.rec["form"] == "late" and s.keeps("veils"), H("seed", coins)
        for turn in range(99):
            y = c.nonce(s.store["x"], p["gam"], p["g"][n][:-1], "nonce", coins, turn)
            bare = ((c.image(y[:c.l]) + y[c.l:]).reshape(-1)) % Q
            w = (bare + s.veil(n)) % Q if late and s.keeps("veils before cut") else bare
            if (w != Q - 1).all():
                break
        if s.keeps("fresh nonce"):      # row 47 holds the test on the state and this wipe
            s.wipe("g", n)
        cells = w // CUT if w is not bare or not late else (bare // CUT + s.veil(n)) % CELLS
        st.clear(); st.update(at="committed", y=y[:c.l], name=H(y), seed=seed, cm=H("pad-commit", p["sid"], s.i, n, seed), bare=bare // CUT, cells=cells)
        s.w.judge.cells.append((s.i, (p["sid"], n), seed, H(cells), H(bare // CUT) if s.rec["form"] == "late" else None, (s.S, s.named(n)) if late else None))
        return dict(cm=st["cm"], cells=(cells + uniform(len(w), CELLS, "cell-pad", p["sid"], s.i, n, seed)) % CELLS)

    @step("n", "msg", "cms", "sum", "search", "spare", "drop")
    def reveal(s, n, msg, cms, sum, search, spare, drop):
        st, p = s.state(n, "committed"), s.p
        s.need(approval=msg in s.approved, own_commitment=cms[s.i] == st["cm"])
        s.must(drop != n, drop is None or drop in p["nonce"], 0 <= search < len(p["search"]), 0 <= spare < len(p["spare"]), set(cms) == set(s.S))
        if drop is not None:
            s.end(drop)
        s.need(marks=lambda: p["search"][search] == p["spare"][spare] == "free")
        for kind, at in (("search", search), ("spare", spare)):
            p[kind] = [("held", n) if m == at else "spent" if m < at and x == "free" else x for m, x in enumerate(p[kind])]
        mu = s.c.mu(msg)
        content = H("content", (p["sid"], p["last"]) if s.keeps("pool in content") else 0, p["trunk"] if s.keeps("trunk in content") else 0, n if s.keeps("nonce in content") else 0, s.S, mu if s.keeps("message in content") else 0,
                    cms if s.keeps("list in content") else 0, sum if s.keeps("sum in content") else 0, (search, spare) if s.keeps("numbers in content") else 0)
        st.update(at="bound", msg=msg, content=content, mu=mu, cms=cms, sum=sum, search=search, spare=spare, view=content, round=2, errors=[], out=[])
        label = ("reveal", (p["sid"], n) if s.keeps("names in reveal pad") else 0, content if s.keeps("content in pad") else 0) if s.keeps("padded seeds") else ("clear", content, s.i)
        j = s.w.judge; j.stepped[content].add(s.i); j.contents[p["sid"], n].add(content); j.seeds[label, s.S].append((s.i, (st["seed"], content)))
        j.lists[content] = s.S, [h for h in s.S if cms[h] not in [H("pad-commit", p["sid"], h, n, x[2]) for x in j.cells if x[0] == h]]
        out = {h: st["seed"] if h == s.i else bytes(32) for h in s.S}
        for o in s.others() if label[0] != "clear" else ():
            pad = flow(32 * len(s.S), "reveal", s.pair(o), label); out = {h: xor(out[h], pad[32 * m:32 * m + 32]) for m, h in enumerate(s.S)}
        return dict(vector=out)

    def false(s, st): return s.w.judge.forms and any(s.w.judge.number(a) != o for a, o in st["errors"])
    label = lambda s, n, st: ("pad", s.p["sid"] if s.keeps("pads name pool") else 0, n if s.keeps("pads name nonce") else 0, st["round"] if s.keeps("pads name round") else 0, st["view"] if s.keeps("view in pads") else 0)

    def opens(s, n, st, at, macs, values=None):
        st.update(at=at, out=macs, round=st["round"] + 1); s.w.judge.sent[s.p["kid"], n, st["round"], s.S][st["view"]].add(s.i)
        return dict(values=s.send(values or macs, s.label(n, st), s.false(st)))

    @step("n", "round", "seeds", "sum?")
    def scores(s, n, round, seeds, sum=None):
        st, p, c, j = s.state(n, "bound"), s.p, s.c, s.w.judge
        s.must(round == st["round"], set(seeds) == set(s.S), s.stored("front", n))
        sent = None if s.keeps("sum from content") else sum; sum = st["sum"] if sent is None else sent
        try:
            s.need(own_seed=seeds[s.i] == st["seed"], seeds_open=all(H("pad-commit", p["sid"], h, n, seeds[h]) == st["cms"][h] for h in s.S))
            j.above += not s.corrupt and not any(j.complete(x, s.S) for x in j.contents[p["sid"], n])
            cells = sum
            for h in s.S:
                cells = (cells - uniform(len(sum), CELLS, "cell-pad", p["sid"], h, n, seeds[h])) % CELLS
            st["view"], picked = H("view", st["view"], n, round, sent, seeds), c.rule(st["mu"], cells)
            if picked is None:
                raise Refused("void")
        except Refused:
            s.end(n)
            raise
        k, zero = p["kit"], s.const(0)
        st["c"] = [x[2] for x in picked[1]]; st["u"] = [x[3] for x in picked[1]]
        st["x"] = [total(zip(-ch, k["u", n]), zero) for ch in st["c"]]
        st["v"] = [total(((2 * a, g) for a, g in zip(u, k["gam"])), s.const(c.V0)) for u in st["u"]]
        return s.opens(n, st, "squares", [x - k["f", n, "r", m] for m, x in enumerate(st["x"])])

    @step("n", "round", "sums")
    def later(s, n, round, sums):
        st = s.state(n, "squares", "line", "first", "check", "second", "verdict", "exp", "exact", "digit", "bit", "answer")
        s.must(round == st["round"], len(sums) == st.get("count", len(st["out"])), all(0 <= x < P for x in sums))
        st["view"] = H("view", st["view"], n, round, sums); st["errors"] = st["errors"] + list(zip(st["out"], sums)); st.pop("count", None)
        try:
            return getattr(s, "r_" + st["at"])(n, st, sums, s.p["kit"])
        except Refused:
            s.end(n)
            raise

    squared = lambda s, d, r, r2: total([(2 * d, r)], r2 + s.const(d * d))

    def r_squares(s, n, st, sums, k):
        st["x2"] = [s.squared(d, k["f", n, "r", m], k["f", n, "r2", m]) for m, d in enumerate(sums)]
        return s.opens(n, st, "line", [total([(8, x2), (-3, v), (s.c.A, x), (-1, k["f", n, "q", m])], s.const(0)) for m, (x, x2, v) in enumerate(zip(st["x"], st["x2"], st["v"]))])

    def r_line(s, n, st, sums, k):
        c, ends = s.c, [s.const((s.c.T + 2) * UNIT)]
        for m, d in enumerate(sums):
            u, L2 = st["u"][m], s.squared(d, k["f", n, "q", m], k["f", n, "q2", m])
            v2 = total([(2 * c.V0, st["v"][m])] + [(4 * u[a] * u[b] * (1 + (a != b)), g) for (a, b), g in k["gg"].items()], s.const(-c.V0 ** 2))
            ends.append(total([(1, ends[-1]), (c.A1, st["x"][m]), (8 * c.A2 - c.A4 * c.A ** 2, st["x2"][m]), (-c.A2, st["v"][m]), (c.A4, L2), (-6 * c.A4, v2)], s.const(c.A0)))
        st.update(ends=ends, low=1, high=c.K, done=0, hat={})
        return s.masked(n, st, c.K, ("f", n, "step"), k)

    def masked(s, n, st, i, kit, k):
        point, guard = k["f", n, "point"], kit[2] == "step 0"
        if kit[0] != "f":
            kind = "search" if kit[0] == "s" else "spare"; s.p[kind] = ["spent" if m == kit[1] else x for m, x in enumerate(s.p[kind])]
        st.update(edge=i, kit=kit, guard=guard)
        return s.opens(n, st, "first", [(point - st["ends"][i]) * 2 + k[kit + ("rho",)]] + [point - st["ends"][-1] - s.const(3 * (P - 1) // 16) + k[kit[:2] + ("guard",)]] * guard if guard else [(point - st["ends"][i]) * 2 + k[kit + ("rho",)]])

    def form(s, k, t, row, carry=None):
        """A multiplier times a form. carry is the last test and the name of the product with its secret bit."""
        w, ws = row; terms = [(x, k[t + (m,)]) for m, x in enumerate(ws) if t + (m,) in k and (carry is None or t + (m,) != carry[1])]
        return total(terms + ([] if carry is None else [(1, k[t]), (-1, k[carry[1]])] if square(carry[0]) else [(1, k[carry[1]])]), k[t] * w)

    def r_first(s, n, st, sums, k):
        s.need(not_last=P - 1 not in sums)
        st.update(h=sums[0] // U, hg=sums[-1] // GUARD)
        return s.opens(n, st, "check", [s.form(k, st["kit"] + ("t1",), eight(st["h"] % 256))])

    def checks(s, n, st, at, *which):
        values = [x for phi, label, more in which for x in s.check(st["errors"] + more, phi, label, st["view"])]
        out = s.opens(n, st, at, [], values); st["count"] = len(values)
        return out

    def r_check(s, n, st, sums, k):
        s.need(not_zero=0 not in sums); st["y1"] = sums[0]
        return s.checks(n, st, "second", (st["kit"], "weights", []))

    def r_second(s, n, st, o, k):
        kit = st["kit"]; macs = [s.form(k, kit + ("t2",), seven(st["h"] >> 8 & 127), (st["y1"], kit + ("t2", 7)))]
        macs += [s.form(k, kit[:2] + ("tg",), seven(st["hg"] % 64))] if st["guard"] else []
        return s.opens(n, st, "verdict", macs, [y + s.cover(kit, v, o) for v, y in enumerate(macs)])

    def r_verdict(s, n, st, sums, k):
        s.need(not_zero=0 not in sums)
        i, above, at = st["edge"], (st["h"] >> 15 == 1) == square(sums[0]), ("s", st["search"])
        st["hat"] = dict(st["hat"]); st["hat"][i] = total([(-1, k[st["kit"] + ("hi",)]), (2 ** 16 * (1 - (st["h"] >> 15)), k[st["kit"] + ("top",)])], s.const(st["h"]))
        if st["kit"][0] == "f" and above or st["guard"] and (st["hg"] >> 6 == 1) == square(sums[1]) or i == 0 and not above:
            return s.end(n)
        if st["kit"][0] == "s":
            st.update(dict(low=i + 1) if above else dict(high=i), done=st["done"] + 1)
        if st["low"] < st["high"]:
            return s.masked(n, st, (st["low"] + st["high"]) // 2, at + ("step %d" % st["done"],), k)
        if st["low"] == 1 and i != 0:
            return s.masked(n, st, 0, ("p", st["spare"], "step"), k)
        return s.checks(n, st, "exp", (at + ("exp",), "weights", []))

    def r_exp(s, n, st, o, k):
        m, at = st["low"] - 1, ("s", st["search"])
        y = total([(CX, st["x"][m]), (-CV, st["v"][m]), (1, k["z", n]), (1, k[at + ("m",)])], s.const(s.c.C0))
        return s.opens(n, st, "exact", [y], [y + s.cover(at + ("exp",), 0, o)])

    def r_exact(s, n, st, sums, k):
        (y1, M), at = s.c.power(sums[0]), ("s", st["search"]); M = M * s.rec["keep"] // 100 * pow(2, y1, P)
        st["digit"] = 0
        return s.opens(n, st, "digit", [total([(2 * M, k[at + ("Z",)]), (2 * M * (2 ** 64 - 1) * (y1 < 32), k[at + ("Zb",)]), (-U, st["hat"][st["low"] - 1]), (-1, k[at + ("fraction",)]), (1, k[at + ("exact",)])], s.const(-((P - 1) >> 50)))])

    def r_digit(s, n, st, sums, k):
        d, at = st["digit"], ("s", st["search"])
        if d == 0:
            s.need(not_last=sums[0] != P - 1); st["h"] = sums[0] // CELL
        else:
            s.need(not_zero=sums[0] != 0)
        if d < 7:
            t, tau = at + ("digit %d" % d,), st["h"] >> sum(DIGITS[:d]) & 2 ** DIGITS[d] - 1; st["digit"] = d + 1
            return s.opens(n, st, "digit", [s.form(k, t, seven(tau), (sums[0], t + (DIGITS[d],))) if d else s.form(k, t, eight(tau))])
        st["b"] = s.const(1) - k[at + ("beta",)] if (st["h"] >> 48 == 1) == square(sums[0]) else k[at + ("beta",)]
        last = (at + ("release",), "release-weights", [(st["b"], 1)] if s.keeps("bit in last check") else [])
        return s.checks(n, st, "answer", last) if s.rec["lever"] else s.checks(n, st, "bit", (at + ("verdict",), "weights", []), last)

    def r_bit(s, n, st, o, k):
        st["kept"] = o[4:]
        out = s.opens(n, st, "answer", [], [st["b"] + s.cover(("s", st["search"], "verdict"), 0, o[:4])]); st["count"] = 1
        return out

    def r_answer(s, n, st, sums, k):
        if not s.rec["lever"]:
            s.need(verdict=sums == [1])
        o, at, c, size = sums if s.rec["lever"] else st["kept"], ("s", st["search"]), s.c, 3 + s.rec["wide"]
        coins = s.coins("answer coins", (s.p["trunk"], n) if s.keeps("names in answer coins") else 0, st["view"] if s.keeps("view in coins") else 0)
        coins = flow(64, "seed", s.p["sid"], s.i, n, s.hedge(coins))
        seed = [x if s.keeps("long seeds") else x % 8 for x in draw(size, "seed", coins)]
        mine, ch = s.own(("seed", n), seed, "seed"), st["c"][st["low"] - 1]
        sigma = {(a, m): k[at + ("prod", a, m)] + k[at + ("key", a, m)] * sum(x * a ** j for j, x in enumerate(o)) for a in range(1, s.w.ideal.points + 1) for m in range(3)}
        zero, values = Sh(0, {} if s.w.judge.forms else None), []
        for e in range(size * c.T):
            fold = total(((inv(64 + e // 3 - a), sigma[a, e % 3]) for a in range(1, s.w.ideal.points + 1)), zero)
            values.append(fold + mine[e % size] if s.S[e // size] == s.i else fold)
        label = "mask", st["view"] if s.keeps("view in masks") else 0
        z = st["y"] + c.times(ch, s.store["x"][:c.l]) + lock(s.p["sid"], s.i, n, seed, c)
        for j in s.others():
            z = z + (1 if s.i < j else -1) * uniform(c.l * c.n, MOD, s.pair(j), label).reshape(c.l, c.n)
        if s.w.judge.forms:
            refused = s.false(st) or s.w.judge.number(st["b"]) != 1
            s.w.judge.answers[label, s.S].add((s.i, st["content"], st["msg"])); s.w.judge.replies[label, s.S].append((s.i, (st["name"], ch.tobytes(), tuple(next(iter(x.f))[1] for x in mine), refused)))
        out = s.opens(n, st, "ended", [], values); s.end(n)
        return dict(values=out["values"], z=z % MOD)

    @step("msg")
    def withdraw(s, msg):
        s.approved.discard(msg)
        for n, st in s.p.get("nonce", {}).items():
            if st.get("msg") == msg and st["at"] != "ended" and s.keeps("withdrawal"):
                s.end(n)

    @step("n")
    def drop(s, n):
        s.must(n in s.p.get("nonce", ()))
        return s.end(n)


def lock(sid, i, n, seed, c): return uniform(c.l * c.n, MOD, "lock", sid, i, n, seed).reshape(c.l, c.n)
