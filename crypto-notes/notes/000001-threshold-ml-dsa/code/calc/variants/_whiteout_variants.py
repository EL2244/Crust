"""Parties of helped Whiteout and its variants. Tests of the base are made by base(), and tests of the variants by name."""
from math import ceil

from _whiteout_variants_values import ROWS, weights
from _inputs_kit import H, Party, Refused, rising, step

STOP, FINE = 2**64 - 1, 2**16
EMPTY = lambda w: ((0,) * (2 * w.ar.roots), frozenset())


class Base(Party):
    def base(s, ok, why="base"):
        if not ok and not s.corrupt:
            raise Refused(why)

    def must(s, rule, ok): s.need(**{rule.replace(" ", "_"): ok})

    def seed(s):
        x = bytes(32) if s.net.source == "repeats" and not s.corrupt else s.fresh()
        s.net.source == "known" and s.net.tell(x)
        return x

    def valid(s, h):
        """The tests on a head."""
        T, N, f = h["T"], h["N"], h["f"]
        s.base(2 <= T <= N and 0 <= f < T and h["row"] in ROWS)
        if h["form"] != "white":
            sizes, merged = [m for m, _ in h["sizes"]], [m for m, r in h["sizes"] if r == "merge"]
            s.base(all(T <= m <= N for m in sizes) and rising(sizes) and {r for _, r in h["sizes"]} <= {"merge", "split"})
            s.need(joins=h["form"] == "plain" or len(sizes) == 1 and (h["form"] == "cands" or merged))
            s.need(weights_for_sizes=len(sizes) == 1 or h["ledger"] == "weights", sums_for_candidates=h["form"] != "cands" or h["ledger"] == "sums", sums_for_half=h["form"] != "half" or h["ledger"] == "sums")
            s.need(split_has_void=h["void"] or len(merged) == len(sizes))
            s.need(least_size=not merged or 2 * min(merged) > N + f, shares=sum(h["shares"].values()) <= 1, no_share_below_zero=min(h["shares"].values()) >= 0)
            view = Sizes()
            view.h, view.net, view.keeps = h, s.net, s.keeps
            s.need(limit_under_stop=all(max(view.limit(*x)) < 2**63 for x in h["sizes"]))


class Host:
    """What lasts at one place: the disk with all states that were written, the names that its host has held, and the count of offers. Places of one host share held."""

    def __init__(h): h.disk, h.past, h.held, h.count = {}, {}, set(), {}

    def first(h, party, kid, fixed, state):
        at = (kid, fixed["i"]) if party.keeps("w " * (fixed["rec"]["head"]["form"] == "white") + "held by number") else kid
        party.base(at not in h.held, "held")
        h.held.add(at)
        h.disk[kid], h.past[kid] = (fixed, state), [state]


class Door(Base):
    """The step at which a host takes the message of a dealer that its application names."""

    def __init__(s, net, host):
        super().__init__(net, "host")
        s.host = host

    @step("kid", "fixed", "state")
    def take(s, kid, fixed, state):
        h = fixed["rec"]["head"]
        s.must("w " * (h["form"] == "white") + "name at door", kid == H("key", h, fixed["rec"]["rho"], fixed["rec"]["t"]))
        s.must("w " * (h["form"] == "white") + "no deal on made", h["origin"] == "dealer")
        s.host.first(s, kid, fixed, state)
        return True


class Operator(Base):
    """It restores disks. g is formed from the head, and turns are counted on an ideal board of all operators."""

    def __init__(s, net, host, kid, board):
        super().__init__(net, "operator")
        s.host, s.kid, s.board = host, kid, board

    @step("n")
    def restore(s, n):
        fixed = s.host.disk[s.kid][0]
        h = fixed["rec"]["head"]
        s.need(no_restore=all(r == "merge" for _, r in h["sizes"]))
        merged = [m for m, r in h["sizes"] if r == "merge"]
        if merged:
            m = min(merged) if s.keeps("g from least") else max(merged)
            s.base(len(s.board | {fixed["i"]}) <= 2 * m - h["N"] - h["f"] - 1, "turn")
            s.board.add(fixed["i"])
        s.host.disk[s.kid] = (fixed, s.host.past[s.kid][n])
        return True


class Sizes:
    """Widths, weights and limits, formed from a head."""

    def rows(s, name=None): return ROWS[name or s.h["row"]]
    def ring(s, name, m=1): return s.net.ar.ring(name, s.rows(), m)

    def piece(s, m):
        v = s.net.ar.spread(s.rows())[0]
        return v[0] / (s.h["T"] if s.h["form"] == "half" else m), v[1] / m - s.net.ar.cut(s.rows(), m)

    def weight(s, m, rule):
        if s.h["ledger"] == "sums":
            return [1, 1]
        return [1 / ((m - s.h["f"]) ** (2 if rule == "split" else 1) * (v - s.net.ar.slack)) for v in s.piece(m)]

    def limit(s, m, rule, name=None):
        h, (_, key, left), P = s.h, s.net.ar.spread(s.rows(name)), s.rows()["P"]
        n, among, whole = m - h["f"], h["N"] - h["f"] if rule == "split" and s.keeps("split limit") else 1, [1 / a - 1 / k for a, k in zip(left, key)]
        if h["ledger"] == "weights":
            return [int(h["shares"][rule] * x / among * h["unit"]) for x in whole]
        first = (h["T"] - h["f"]) / n if h["form"] == "half" and s.keeps("half weight") else 1
        B, spare = min(x * (v - s.net.ar.slack * (9 / 4 if h["form"] == "cands" else 1)) * k for x, v, k in zip(whole, s.piece(m), (first, 1))), h["form"] == "cands" and s.keeps("reserve")
        return [int((n * B - spare * 9 * P if rule == "merge" else n * n * (B - spare * 13.5 * P * h["N"] / m) / among) * h["unit"])] * 2

    def charge(s, spec, m, rule): return [ceil(x / FINE * y * s.h["unit"]) for y in s.weight(m, rule) for x in spec]

    def challenge(s, mu, w):
        r, many = s.rows(), s.h["form"] in ("cands", "white")
        ch = s.net.ar.steer(s.rec, r, mu, w, 256 if many else 1, r["P"] if many and (s.h["form"] == "white" or s.net.shapes("filter")) else 1e9)
        return ch if ch and (many or max(ch["spec"]) <= r["P"]) else None

    def opened(s, rid, k, S, m, F, total, ops):
        """The sum less the pads, or None at a false opening."""
        if len(ops) != len(S) or any(H("com", rid, k, j, o) != c for j, o, c in zip(S, ops, F)):
            return None
        ar, R = s.net.ar, s.ring("w", m)
        return ar.dec(ar.add(R, (1, total), *[(-1, ar.flat(o, ("com", rid, k, j), R)) for j, o in zip(S, ops)]), s.rows(), m)


class Proc(Base, Sizes):
    """One process. It reads the disk once."""

    def __init__(s, net, host, kid, corrupt=False):
        fixed, s.last = host.disk[kid]
        super().__init__(net, fixed["i"], corrupt)
        s.host, s.kid, s.i, s.rec, s.h, s.share, s.K = host, kid, fixed["i"], fixed["rec"], fixed["rec"]["head"], fixed["share"], fixed["K"]
        s.ctr, s.nonce, s.held, s.approved, s.up, s.board, s.spare, s.by = 0, None, {}, set(), True, set(), None, None
        try:
            s.valid(s.h)
        except Refused as e:
            s.up = False
            net.refused.append((s.i, "start", e.args[0]))

    def write(s, **book):
        new = dict(s.last[1], **book)
        if s.host.disk[s.kid][1] != s.last:
            s.up, s.nonce, s.held = False, None, {}
            raise Refused("write")
        s.last = (H("link", s.last[0], new), new)
        s.host.disk[s.kid] = (s.host.disk[s.kid][0], s.last)
        s.host.past[s.kid].append(s.last)

    def tag(s, label, rid, a, b, *x): return s.net.F(s.K[a if b == s.i else b], label, rid, *x, a, b)

    def hand(s, helper, signer, rid, k):
        """A pad between a helper and a signer."""
        key = s.K[helper if signer == s.i else signer]
        if s.h["form"] != "half":
            return s.net.ar.flat(key, ("hand", rid, k, helper, signer), s.ring("p"))
        keep = s.net.shapes
        return s.net.ar.flat(key, ("hand", keep("pad batch") and rid, keep("pad place") and k, keep("pad ends") and (helper, signer)), s.ring("q"))

    @step("by")
    def hello(s, by):
        """by is the requester, as its link names it."""
        s.base(s.up)
        s.by = by
        s.nonce, s.ctr = s.net.F(s.K[s.i], "hello", s.seed(), s.kid, s.i, s.last[0], s.ctr), s.ctr + 1
        return dict(n=s.nonce, ledger=s.last[1]["merge"], own=s.last[1]["split"] if s.keeps("hello shows both") else None)

    @step("by", "kid", "M", "S", "K", "n", "ledger?", "m?", "rule?", "row?")
    def deal(s, by, **q):
        h, ar, M, S, K = s.h, s.net.ar, q["M"], q["S"], q["K"]
        s.base(s.up and q["kid"] == s.kid and rising(M) and rising(S) and 1 <= M[0] and M[-1] <= h["N"] and len(S) >= h["T"] and set(S) <= set(M) and s.i in M
               and 1 <= K <= h["Kmax"] and len(q["n"]) == len(M) and s.nonce and q["n"][M.index(s.i)] == s.nonce)
        s.need(deal_requester=by == s.by, size_from_set="m" not in q, rule_from_size="rule" not in q, row_from_head="row" not in q)
        m = q.get("m", len(M))
        s.need(size_listed=m in dict(h["sizes"]))
        rule = q.get("rule", dict(h["sizes"]).get(m, "merge"))
        U, O = own = s.last[1][rule]
        if rule == "merge":
            U, O = q.get("ledger", (None, None))
            s.base(U and len(U) == len(own[0]) and all(a >= b for a, b in zip(U, own[0])) and O >= own[1] and all(1 <= t[2] <= h["Kmax"] for t in O))
            s.need(triple_size=all((t[3], rule) in h["sizes"] for t in O))
        else:
            s.need(own_ledger="ledger" not in q)
            U, O = q.get("ledger", own)
        rid, R = H("request", q), ar.roots
        if rule == "merge" or not s.keeps("room first"):
            s.nonce = None
        O = O | {(rid, tuple(S), K, m)}
        room = [sum(x) for x in zip(U, *[s.charge([t[2] * s.rows()["P"] * FINE] * R, t[3], rule) for t in O])]
        top = s.limit(m, rule, q.get("row"))
        s.base(max(room[R:]) <= top[1] and (max(room[:R]) <= top[0] or not s.keeps("both parts")), "room")
        s.nonce = None
        s.write(**{rule: (U, O)})
        J, out, tokens = [j for j in M if j not in S], [], {}
        for k in range(K):
            if s.i in J:
                y = ar.draw(s.net.F(s.K[s.i], "piece", rid, k), "y", s.piece(m))
                less = [(-1, s.hand(s.i, l, rid, k)) for l in S]
                out.append(dict(v=ar.enc(ar.add(s.ring("q"), (1, y[1]), *less), s.rows(), m)) if h["form"] == "half" else
                           dict(v=ar.enc(ar.image(s.rec["rho"], *y), s.rows(), m), d=ar.add(s.ring("p"), (1, y[0]), *less)))
            else:
                key = s.net.F(s.K[s.i], "token", s.seed(), rid, k)
                y, op = ar.draw(key, "y", s.piece(m)), s.net.F(key, "op")
                v = ar.add(s.ring("q"), (1, ar.image(s.rec["rho"], *y)), *[(1, s.hand(j, s.i, rid, k)) for j in J if h["form"] == "half"])
                tokens[k] = dict(y=y[0], op=op, cm=H("com", rid, k, s.i, op))
                out.append(dict(cm=tokens[k]["cm"], v=ar.add(s.ring("w", m), (1, ar.enc(v, s.rows(), m)), (1, ar.flat(op, ("com", rid, k, s.i), s.ring("w", m))))))
        s.held[rid] = dict(M=M, S=S, J=J, m=m, by=by, ready=False, tokens=tokens, report=[0] * R)
        return dict(places=out, tags={j: s.tag("dealt", rid, s.i, j) for j in M if j != s.i})

    @step("rid", "tags")
    def admit(s, rid, tags):
        x = s.held.get(rid)
        s.base(x and s.i in x["S"])
        ok = all(tags.get(j) == s.tag("dealt", rid, j, s.i) for j in x["J"])
        s.must("helper tags", ok) if s.h["form"] == "half" else s.base(ok)
        x["ready"] = True
        return True

    @step("rid", "tags")
    def confirm(s, rid, tags):
        x = s.held.get(rid)
        s.base(x and all(tags.get(j) == s.tag("dealt", rid, j, s.i) for j in x["M"] if j != s.i))
        s.board.discard(s.i)
        return True

    @step("rid", "k", "F", "total", "msg")
    def reveal(s, rid, k, F, total, msg):
        x = s.held.get(rid)
        t = x and x["tokens"].get(k)
        s.base(t and x["ready"] and "rq" not in t and len(F) == len(x["S"]) and F[x["S"].index(s.i)] == t["cm"] and s.net.ar.fits(total, s.ring("w", x["m"])) and msg in s.approved)
        t["rq"] = (s.net.ar.mu(s.rec["pk"], msg), F, total)
        return t["op"]

    @step("rid", "k", "ops")
    def answer(s, rid, k, ops):
        x, ar, R = s.held.get(rid), s.net.ar, s.ring("p")
        s.base(x and "rq" in x["tokens"].get(k, ()))
        t = x["tokens"].pop(k)
        mu, F, total = t["rq"]
        w = s.opened(rid, k, x["S"], x["m"], F, total, ops)
        if w is None:
            x["report"] = [a + ceil(s.rows()["P"] * FINE) for a in x["report"]]
            raise Refused("opening")
        ch = s.challenge(mu, w)
        if ch is None:
            raise Refused("peak")
        x["report"] = [a + ceil(b * FINE) for a, b in zip(x["report"], ch["spec"])]
        masks = [(1 if l > s.i else -1, ar.flat(s.K[l], ("mask", rid, k, t["rq"], ch["ct"], min(l, s.i), max(l, s.i)), R)) for l in x["S"] if l != s.i]
        lam = weights(x["S"], 0)[x["S"].index(s.i)]
        return ar.add(R, (1, t["y"]), (1, ar.times(ch["c"], lam, s.share, R)), *masks, *[(1, s.hand(j, s.i, rid, k)) for j in x["J"] if s.h["form"] != "half"])

    def report(s, rid, rep): return dict(rep=rep, tags={j: s.tag("report", rid, s.i, j, rep) for j in s.K})

    @step("by", "rid")
    def close(s, by, rid):
        s.base(rid in s.held and s.i in s.held[rid]["S"] and by == s.held[rid]["by"])
        x = s.held.pop(rid)
        return s.report(rid, [a + ceil(s.rows()["P"] * FINE) * sum("rq" in t for t in x["tokens"].values()) for a in x["report"]])

    @step("triple", "R")
    def settle(s, triple, R):
        width = 4 if s.keeps("triple with size") else 3
        found = [(rule, t) for rule, (_, O) in s.last[1].items() for t in O if t[:width] == triple[:width]]
        if not (s.up and found):
            raise Refused("base")
        rule, t = found[0]
        rid, S, K, m = t if s.keeps("stored size") else (*t[:3], triple[3])
        cap = ceil(K * s.rows()["P"] * FINE)
        s.base(not R or len(R) > s.h["f"] and set(R) <= set(S) and all(x["tag"] == s.tag("report", rid, l, s.i, x["rep"]) and len(x["rep"]) == s.net.ar.roots for l, x in R.items()))
        add = [min(max(c), cap) for c in zip(*[x["rep"] for x in R.values()])] or [cap] * s.net.ar.roots
        pays = rule == "merge" or s.i in S or s.keeps("helpers pay")
        U, O = s.last[1][rule]
        s.write(**{rule: (tuple(min(a + b * pays, STOP) for a, b in zip(U, s.charge(add, m, rule))), O - {t})})
        return True

    @step("by", "q", "rid?")
    def void(s, by, q, rid=None):
        s.base(s.up and s.h["void"] and {"kid", "M", "S", "K", "n"} <= q.keys() <= {"kid", "M", "S", "K", "n", "ledger"} and len(q["n"]) == len(q["M"]))
        s.need(void_requester=by == s.by, void_rid=rid is None, void_nonce=s.nonce in q["n"], void_place=s.nonce not in q["n"] or dict(zip(q["M"], q["n"])).get(s.i) == s.nonce)
        if s.keeps("void drops"):
            s.nonce = None
        if s.keeps("void writes"):
            s.write()
        return s.report(rid or H("request", q), [0] * s.net.ar.roots)

    @step()
    def retire(s):
        """The host erases a key that is spent."""
        def full(m, rule):
            U, O = s.last[1][rule]
            K = [(1, m)] + [t[2:] for t in O if not s.keeps("spent by sums")]
            room = [sum(x) for x in zip(U, *[s.charge([k * s.rows()["P"] * FINE] * s.net.ar.roots, n, rule) for k, n in K])]
            return any(x > s.limit(m, rule)[j // s.net.ar.roots] for j, x in enumerate(room))
        s.net.met.add("spent by sums")
        s.base(all(full(*x) for x in s.h["sizes"]))
        s.up, s.held = False, {}
        del s.host.disk[s.kid]
        return True

    @step("S", "msg")
    def flurry(s, S, msg):
        """A session of Flurry for one honest signer, in one step, on a ledger of Flurry."""
        s.need(no_flurry_session=False)
        h, ar, (v, key, left) = s.h, s.net.ar, s.net.ar.spread(s.rows())
        s.base(msg in s.approved and len(S) >= h["T"] and rising(S) and 1 <= S[0] and S[-1] <= h["N"] and s.i in S)
        s.spare = (1 / left[1] - 1 / key[1]) / (h["N"] - h["T"] + 1) if s.spare is None else s.spare
        y = ar.draw(s.fresh(), "y", [x / h["N"] for x in v])
        ch = ar.steer(s.rec, s.rows(), msg, ar.image(None, *y), 1, s.rows()["P"])
        s.base(ch and s.spare >= s.rows()["P"] * h["N"] / v[1], "room")
        s.spare -= ch["spec"][0] * h["N"] / v[1]
        return dict(w=ar.image(None, *y), z=ar.add("p", (1, y[0]), (1, ar.times(ch["c"], weights(S, 0)[S.index(s.i)], s.share, "p"))))
