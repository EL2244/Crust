"""Parts for mobile_rule_inputs.py: a machine with the tests of Table A of proofs/adaptive-mobile.md, over an ideal design.

The design is ideal: a new place can test that its points fit the sharing of the source that its approval names, and T true shares on one string give the signature.
Design F has key files and tags for echoes, E has key files and signed echoes, and S has the second form of trigger, signed approvals and no domain for reports.
Dealers hear nothing from new places. A disk keeps each copy that was ever written, and shares are linear forms under pads from the key of a slot.
"""
from itertools import combinations

from _inputs_kit import *

COLD, TOP = "cold", 2 ** 64 - 1


def ev(poly, j): return sum((c * j ** k for k, c in enumerate(poly)), Lin(0))
def report(hash, order, name, key): return ("255", H(hash, order, name, key[1]))
def above(a, b): return a != COLD and b != COLD and a > b
def keys(d): return [k for line in d["lines"] for k in line]
def bounded(d): return 1 <= d["T"] <= len(d["lines"]) and 0 <= d["f"] < d["T"] and (d["order"] == COLD or 0 <= d["order"] <= TOP)


def weight(j, crowd):
    x = 1
    for k in set(crowd) - {j}:
        x = x * k * pow(k - j, -1, PRIME) % PRIME
    return x


def at0(points): return sum((v * weight(j, points) for j, v in points.items()), Lin(0))


class World(Net):
    """The ideal design, the clock, and notes for the judges."""

    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.gsk, w.val, w.polys, w.tokens, w.desc, w.machines, w.exposed, w.drawn, w.held, w.own, w.now = {}, {}, {}, {}, {}, [], set(), set(), set(), set(), 100
        w.theirs, w.by_host, w.kept, w.value, w.dealer, w.ended, w.by, w.origin = set(), False, True, {}, {}, set(), {}, {}
        w.failed, w.beyond = set(), False

    def key(w, design, own=False):
        sk, pk = w.pair("sig")
        key = (design, pk)
        w.gsk[key], w.val[key] = sk, Lin(7) if own else w.secret(1)[0]
        own and w.own.add(key)
        return key

    def poly(w, const, T, known=False):
        """A handle for a polynomial, by which the ideal test reads it."""
        seed = w.rng.bytes(32)
        known and w.tell(seed)
        h = w.rng.bytes(16)
        w.polys[h] = [const] + list(w.stream(seed, max(T - 1, 0), "poly"))
        return h, seed

    def seal(w, h, d, coins=None):
        out = {}
        for k, line in enumerate(d["lines"], 1):
            c = w.rng.bytes(32)
            coins is None or coins.append(c)
            ct, ss = w.encaps(line[0], c)
            out[k] = (ct, ev(w.polys[h], k) + w.stream(ss, 1, "pad")[0])
        return out

    def open(w, dk, ct, masked): return masked - w.stream(w.decaps(dk, ct), 1, "pad")[0]

    def fits(w, handles, j, points, value, T):
        return all(h in w.polys and len(w.polys[h]) <= T and ev(w.polys[h], j) == v for h, v in zip(handles, points, strict=True)) and value is not None and sum((w.polys[h][0] for h in handles), Lin(0)) == value

    def token(w, *part):
        t = w.rng.bytes(16)
        w.tokens[t] = part
        return t

    def combine(w, tokens):
        """The signature from T true shares of one sharing on one string, or None."""
        parts = [w.tokens[t] for t in tokens if t]
        for key, hash, name, text in {(p[0], p[1], p[2], p[5]) for p in parts}:
            pts = {p[3]: p[4] for p in parts if (p[0], p[1], p[2], p[5]) == (key, hash, name, text)}
            if any(at0({j: pts[j] for j in c}) == w.val[key] for c in combinations(pts, w.desc[hash]["T"])):
                return w.show(w.sign(w.gsk[key], text))

    def fit(w):
        """(B) on each list that an honest operator approved. A line counts if its place was read while live, or if its keys are not those of one clean birth for this list.
        Plays on the tests that keep (B) set by_host: then a line counts if it was read or if the machine that was named for it is controlled."""
        bad = lambda h, j, line: line in w.exposed or ((h, j) in w.theirs if w.by_host else (line, h, j) not in w.drawn)
        w.kept &= all(sum(bad(h, j, line) for j, line in enumerate(w.desc[h]["lines"], 1)) <= w.desc[h]["f"] for h in w.held)
        return w.kept

    def end(w, *coms):
        """The play claims that the lives of these committees have ended, so that later reads of their machines are free."""
        w.fit()
        w.held -= {K.hash for K in coms}
        w.ended |= {K.hash for K in coms}

    def shown(w): return w.fixes() > 0 and w.fit()

    def holders(w, key):
        out = {}
        for m in w.machines:
            for p in ([] if m.corrupt else m.places.values()):
                for name, s in p["shares"].items():
                    if s["key"] == key:
                        out.setdefault((H(p["desc"]), name), {})[p["idx"]] = s["share"]
        return out

    def able(w):
        """(A) on each list that fit() tests: at most N - T lines count under (B), at any time, or have lost or damaged their stored state. Plays that pass (A) set beyond."""
        bad = lambda h, j, line: line in w.exposed | w.failed or (h, j) in w.theirs or not w.by_host and (line, h, j) not in w.drawn
        return w.beyond or all(sum(bad(h, j, line) for j, line in enumerate(w.desc[h]["lines"], 1)) <= len(w.desc[h]["lines"]) - w.desc[h]["T"] for h in w.held)

    def lost(w, key, last=True):
        """No T machines that are not controlled hold true shares of one sharing. At the end of a play (last) each open run of these machines first stores the points that it holds, if its tests pass, and (A) must hold."""
        [m.store(run=i) for m in w.machines if last and not m.corrupt for i, r in list(m.runs.items()) if "name" in r]
        return w.fit() and (w.able() or not last) and not any(at0({j: pts[j] for j in c}) == w.val[key] for (h, _), pts in w.holders(key).items() for c in combinations(pts, w.desc[h]["T"]))


def public(*fields):
    """A step whose message and reply the network sees."""
    def mark(f):
        g = step(*fields)(f)
        return lambda s, **m: s.net.show((s.net.show(m), g(s, **m))[1])
    return mark


class Reader(Party):
    """The strings that are signed, and the tests on a trigger."""

    def uses(s, rule): s.net.met.add(rule); return rule not in s.net.drop      # a field of a string, which cheaters form as all others do
    def string(s, d, label, name, key, src=None): return (label if s.uses("label") else "", H(d), d["order"], name if s.uses("name in an echo") else "", key[1] if s.uses("key in an echo") else "", src if s.uses("source in an acknowledgement") else None)
    def dealt(s, D, hash, order, key): return ("dealt", H(D), hash, order, key[1] if s.uses("key in the signature of a dealer") else "")
    def inside(s, j, d): return 1 <= j <= len(d["lines"]) or not s.keeps("lines in range") and -len(d["lines"]) < j <= 0

    def sound(s, key, t, record):
        w = s.net
        if t["form"] == "file":
            return s.need(valid_file=lambda: w.valid(key[1], t["sig"], report(t["hash"], t["order"], t["name"], key)))
        D, K = t["dealers"], t["desc"]
        s.need(dealers_on_record=H(D) in record, hash_of_the_description=H(K) == t["hash"])
        by = [j for j, e in t["sigs"] if s.inside(j, D) and w.valid(D["lines"][j - 1][1], e, s.dealt(D, t["hash"], t["order"], key))]
        sub = lambda n: s.string(K, "stored", n, key)[:1] + (t["hash"], t["order"]) + s.string(K, "stored", n, key, H(D))[3:]
        acks = [j for j, n, e in t["acks"] if (n == t["name"] or not s.keeps("one name")) and s.inside(j, K) and w.valid(K["lines"][j - 1][1], e, sub(n))]
        s.need(enough_dealers=(len(set(by)) if s.keeps("distinct dealers") else len(by)) > (D if s.keeps("f of the dealers") else K)["f"])
        if (len(set(acks)) if s.keeps("distinct acknowledgements") else len(acks)) < (len(K["lines"]) if s.keeps("all acknowledge") else K["T"]):
            raise Refused("all acknowledge")


class Machine(Reader):
    def __init__(s, w, name, corrupt=False):
        super().__init__(w, name, corrupt)
        s.chain = {}
        s.slots, s.disk, s.trig, s.accepted, s.known, s.out, s.last, s.places, s.opkey = {}, {}, {}, set(), {}, {}, {}, {}, None
        s.clear()
        w.machines.append(s)

    def clear(s): s.life, s.count, s.appr, s.runs, s.batches, s.timers = s.net.rng.bytes(8), set(), {}, {}, {}, {}

    def lasting(s, rule, x):
        """A fresh secret. If the rule is dropped, it follows from a seed that lasts as long as the machine."""
        if not (s.keeps(rule) or s.corrupt):
            s.net.rule((s.last.setdefault("seed", s.fresh()),), x)
        return x

    def write(s, n):
        w, p, k = s.net, s.places[n], s.slots[n]
        p["writes"] += 1
        nonce = b"" if not (s.keeps("nonce") or s.corrupt) else s.fresh() if s.keeps("no counter") or s.corrupt else p["writes"]
        forms = ([x["share"] for x in p["shares"].values()] + [Lin(0)] * 3)[:3]
        for x in [p["dk"], p["sk"], p["rs"], p["link"]] + [y for v in p["shares"].values() for y in v["pair"].values()]:
            w.rule((k,), x)
        s.disk.setdefault(n, []).append(dict(under=k, state=wire(p), forms=[a + b for a, b in zip(forms, w.stream(k, 3, "slot", nonce))], ok=True))

    def erase(s, n):
        p = s.places.pop(n)
        s.out[p["line"][2]] = p["rs"]
        s.runs = {i: r for i, r in s.runs.items() if r["at"] != n or not s.keeps("end runs")}
        s.batches = {i: b for i, b in s.batches.items() if b["at"] != n or not s.keeps("end batches")}
        if s.keeps("drop approvals"):
            s.appr.pop(n, None)
        k = s.slots.pop(n)
        if not s.keeps("overwrite"):
            s.last[k] = k

    def of(s, p, key):
        stored = {x["key"] for x in p["shares"].values()}
        return key in stored if stored and s.keeps("stored key") else key in stored | p["told"]

    def designs(s, key): return {k[0] for p in s.places.values() for k in {x["key"] for x in p["shares"].values()} | p["told"] if k[1] == key[1]} | {k[0] for k in s.trig if k[1] == key[1]}

    def order(s, o, rule, other): return o if o != COLD or s.keeps(rule) else other

    def sweep(s):
        for key, t in list(s.trig.items()):
            o = s.order(t["order"], "cold file", TOP)
            for n, p in list(s.places.items()):
                mine = p["desc"] and s.order(p["desc"]["order"], "cold place", -1)
                if p["desc"] and (s.of(p, key) or not s.keeps("this key")) and (above(o, mine) or not s.keeps("below")):
                    s.erase(n)
            if not s.keeps("keep trigger") and not any(s.of(p, key) for p in s.places.values()):
                del s.trig[key]

    def start(s, back=None):
        """A start. back is a restore of the older copy with this number, which counts as lost state."""
        s.clear()
        s.places, s.cut = {}, False
        for n, k in s.slots.items():
            mine = [c for c in s.disk[n] if c["under"] == k]
            c = mine[back] if back is not None else mine[-1] if s.keeps("last write") else mine[0]
            s.places[n] = wire(c["state"])
            s.places[n]["bad"] = set(c["state"]["shares"]) if not c["ok"] and s.keeps("check") else c["state"]["bad"]
            if s.keeps("deadline at a start"):
                s.timers[n, "deadline"] = s.places[n]["deadline"]
        if not s.keeps("keep the chain"):
            s.chain, s.accepted = {}, {(k, t["hash"]) for k, t in s.trig.items()}
        if not s.keeps("strings at a start"):
            s.out = {}
        if s.keeps("step 4 at a start"):
            s.sweep()
        s.tick()

    def damage(s, n):
        c = s.disk[n][-1]
        c["ok"] = False
        s.net.failed.add(s.places[n]["line"])
        for x in c["state"]["shares"].values():
            x["share"] = x["share"] + 1

    def read(s):
        """The adversary reads the machine and gets a copy to act with."""
        w = s.net
        w.tell(*s.slots.values(), *s.last.values())
        w.show([s.runs, s.batches, s.out, [c["forms"] for v in s.disk.values() for c in v]])
        w.exposed |= {p["line"] for p in s.places.values()}
        x = Machine(w, s.name + "*", True)
        x.slots, x.places, x.runs, x.batches, x.known = wire(s.slots), wire(s.places), wire(s.runs), wire(s.batches), wire(s.known)
        return x

    def lose(s): s.net.failed |= {p["line"] for p in s.places.values()}; s.slots, s.places, s.disk, s.trig, s.out, s.chain, s.known, s.accepted = {}, {}, {}, {}, {}, {}, {}, set(); s.clear()

    @step()
    def hello(s): return s.life

    def heard(s, kind, by, at, /, **m):
        """The tests on a word of the operator. by holds signature, start, number and the hash of the listed keys."""
        sig, life, count, whose = by
        s.need(sender=lambda: s.net.valid(s.opkey, sig, kind, life, count, whose, at, m), start=life == s.life, once=(life, count) not in s.count)
        s.count.add((life, count))
        if whose is not None:
            if at not in s.places:
                raise Refused("no place")
            s.need(keys_of_the_place=whose == H(s.places[at]["line"]))
            return s.places[at]

    def live(s, at, name=None):
        if at not in s.places or name is not None and (name not in s.places[at]["shares"] or name in s.places[at]["bad"]):
            raise Refused("not held")
        return s.places[at]

    def knows(s, key, d): s.known.setdefault(key, {})[H(d)] = d; s.net.desc[H(d)] = d

    @step("by", "deadline", "at?")
    def birth(s, by, deadline, at=None):
        s.heard("birth", by, at, deadline=deadline)
        w, at = s.net, next(n for n in range(999) if n not in s.slots) if s.keeps("free slot") or at is None else at
        (dk, ek), (sk, vk), link = w.pair("kem"), w.pair("sig"), w.pair("kem")
        s.lasting("fresh keys", dk), s.lasting("end of the link", link[0])
        rs = s.fresh(64) if s.keeps("fresh string") or s.corrupt else flow(64, "receipt", vk)
        s.slots[at] = s.lasting("fresh slot key", s.fresh())
        when = deadline if s.keeps("deadline at birth") else None
        s.places[at] = dict(dk=dk, sk=sk, rs=rs, link=link[0], line=(ek, vk, H(rs), link[1]), deadline=when, desc=None, idx=0, bind=None, told=set(), shares={}, note=False, sent=set(), marks=set(), bad=set(), writes=0)
        s.timers[at, "deadline"], s.timers[at, "give up"] = when, s.places[at]["line"]
        s.corrupt and w.tell(dk, sk, link[0])
        s.write(at)
        return at, w.show(s.places[at]["line"])

    @step("by", "at", "desc", "kind", "key", "source", "name", "dealer", "first", "run")
    def to_take(s, by, at, desc, kind, key, source, name, dealer, first, run):
        """With run unset this is the word that binds and approves no run."""
        p = s.heard("to take", by, at, desc=desc, kind=kind, key=key, source=source, name=name, dealer=dealer, first=first, run=run)
        idx = next((j for j, l in enumerate(desc["lines"], 1) if l[0] == p["line"][0]), 1)
        s.need(one_description=p["desc"] in (None, desc), own_line=desc["lines"][idx - 1] == p["line"], twice_at_a_take=len(set(keys(desc))) == len(keys(desc)),
               bounds_at_a_take=bounded(desc), binding=p["bind"] in (None, (kind, key, dealer)))
        if key and key[0] != desc["design"]:
            raise Refused("a key is named with the design of the place")
        s.need(one_design_for_a_key=key is None or s.designs(key) <= {key[0]})
        if kind == "move" and run:
            cold = COLD in (desc["order"], source["order"])
            s.need(design_at_a_take=source["design"] == desc["design"], order_at_a_take=cold or above(desc["order"], source["order"]))
            if cold and not s.keeps("cold skips") and not s.corrupt:
                raise Refused("orders")
            s.knows(key, source)
            first and key[0] == "S" and s.keeps("the first committee on record") and s.knows(key, first)
        p["desc"], p["idx"], p["bind"], p["deadline"] = desc, idx, (kind, key, dealer), p["deadline"] if s.keeps("deadline at birth") else desc["deadline"]
        s.timers[at, "deadline"] = p["deadline"]
        p["told"] |= {key} - {None}
        (run or not s.keeps("a bind accepts no committee")) and s.knows(key, desc)
        s.write(at)
        run and s.appr.setdefault(at, []).append(dict(role="take", kind=kind, key=key, desc=desc, source=source, old=name, dealer=dealer, spent=False))
        if s.keeps("step 4 at an approval"):
            s.sweep()
        return at in s.places

    @step("by", "at", "name", "desc")
    def to_give(s, by, at, name, desc):
        s.heard("to give", by, at, name=name, desc=desc)
        p = s.live(at, name)
        key, cold = p["shares"][name]["key"], COLD in (desc["order"], p["desc"]["order"])
        s.need(twice_at_a_give=len(set(keys(desc))) == len(keys(desc)), bounds_at_a_give=bounded(desc), design_at_a_give=key[0] == desc["design"], no_shared_key=not set(keys(desc)) & set(keys(p["desc"])),
               order_at_a_give=cold or above(desc["order"], p["desc"]["order"]))
        if cold and not s.keeps("cold skips") and not s.corrupt:
            raise Refused("orders")
        s.knows(key, desc)
        s.appr.setdefault(at, []).append(dict(role="give", name=name, desc=desc, spent=False))
        return True

    @step("by", "at", "name", "text")
    def to_sign(s, by, at, name, text):
        s.heard("to sign", by, at, name=name, text=text)
        p = s.live(at, name)
        key = p["shares"][name]["key"]
        s.need(domain=key[0] == "S" or text[0] == "0")
        s.appr.setdefault(at, []).append(dict(role="sign", name=name, key=key, text=text, spent=False))
        return s.net.show(s.signed(p, "approval", text[1], key, p["shares"][name]["src"])) if key[0] == "S" else True

    @step("by", "at")
    def give_up(s, by, at):
        p = s.heard("give up", by, at)
        s.need(no_note=not p["note"])
        if getattr(s, "cut", False):      # a crash after the string is copied out
            s.out[p["line"][2]] = p["rs"]
            return False
        s.erase(at)
        return True

    @public("at")
    def timer(s, at):
        p = s.live(at)
        s.need(timer_of_the_birth=s.timers.get((at, "give up")) == p["line"], no_note=not p["note"])
        s.erase(at)
        return True

    @public("time?")
    def tick(s, time=None):
        now = s.net.now if s.keeps("own clock") or time is None else time
        for n in [n for n in s.places if s.timers.get((n, "deadline")) is not None and s.timers[n, "deadline"] <= now]:
            s.erase(n)

    def signed(s, p, label, name, key, src): return s.net.sign(p["sk"], s.string(p["desc"], label, name, key, src))
    def tag(s, k, label, name, a, b): return flow(32, k, label if s.uses("label") else "", name, a if s.uses("sender in a tag") else 0, b if s.uses("receiver in a tag") else 0)
    def vouch(s, p, x, label, name, to): return s.tag(x["pair"][to], label, name, p["idx"], to) if x["key"][0] == "F" else s.signed(p, label, name, x["key"], x["src"])

    def pick(s, at, role, name=None):
        if s.corrupt:
            return next((a for a in reversed(s.appr.get(at, [])) if a["role"] == role), None)
        pool = [a for n, v in s.appr.items() for a in v if (n == at or not s.keeps("approval of this place")) and (a.get("name", name) == name or not s.keeps("approval on this name"))]
        a = next((a for a in pool if (a["role"] == role or role == "give" and a["role"] == "take" and not s.keeps("role")) and not (a["spent"] and s.keeps("spent"))), None)
        if a:
            a["spent"] = True
        return a

    @public("at")
    def join(s, at):
        p, w = s.live(at), s.net
        a = s.pick(at, "take")
        if not a or a["desc"] != p["desc"]:
            raise Refused("no approval")
        i, nonce, made = w.rng.bytes(8), s.fresh(), {j: w.encaps(l[0], s.fresh()) for j, l in enumerate(p["desc"]["lines"], 1) if j != p["idx"]}
        s.runs[i] = dict(at=at, a=a, dk=p["dk"], link=p["link"], nonce=nonce, half={j: x[1] for j, x in made.items()})
        return dict(run=i, nonce=nonce, cts={j: x[0] for j, x in made.items()})

    @public("at", "name", "S", "desc?")
    def deal(s, at, name, S, desc=None):
        p, w = s.live(at, name), s.net
        a = s.pick(at, "give", name)
        s.need(an_approval_to_give=a is not None)
        K = a["desc"] if a and (s.keeps("fields from the approval") and not s.corrupt or desc is None) else desc
        x, coins = p["shares"][name], []
        if p["idx"] not in S or len(set(S)) < p["desc"]["T"] or K is None:
            raise Refused("set")
        h, seed = w.poly(x["share"] * weight(p["idx"], S) + getattr(s, "shift", 0), K["T"], s.corrupt)
        points, w.by[h], w.origin[h] = w.seal(h, K, coins), x["key"][1], (H(p["desc"]), name)      # the dealer names its key in what the ideal test covers, and the test knows the sharing that it deals from
        if not s.keeps("erase the run"):
            s.runs[h] = dict(at=at, seed=seed, coins=coins)
        return dict(handle=h, points=points, sig=w.sign(p["sk"], s.dealt(p["desc"], H(K), K["order"], x["key"])))

    @public("at", "name", "desc")
    def sign_as_dealer(s, at, name, desc):
        p = s.live(at, name)
        s.need(a_dealer_signs_in_its_run=False)
        return s.net.sign(p["sk"], s.dealt(p["desc"], H(desc), desc["order"], p["shares"][name]["key"]))

    @public("run", "view", "points", "cts", "sig?", "name?")
    def points(s, run, view, points, cts, sig=None, name=None):
        if run not in s.runs or "name" in s.runs[run]:
            raise Refused("no run")
        r, w = s.runs[run], s.net
        p, a = s.live(r["at"]), r["a"]
        d, j, key = a["desc"], p["idx"], a["key"] or view["key"]
        got = [w.open(r["link" if a["kind"] == "dealt" else "dk"], *x) for x in points]
        if a["kind"] == "dealt":
            s.need(the_bound_dealer=lambda: w.valid(a["dealer"], sig, "deal", H(d), j, key, view, points))
        else:
            old = (H(a["source"]), a["old"]) if a["kind"] == "move" else None
            s.need(test_of_the_share=lambda: w.fits(view["handles"], j, got, w.value.get(old) if old else w.val[key], d["T"]) and all(w.origin.get(h) == old for h in view["handles"]))
        if a["kind"] == "move":
            s.need(key_of_the_dealers=lambda: all(w.by.get(h) == key[1] for h in view["handles"]))
        if a["kind"] == "made" and w.polys.get(("made", view["handles"][0]), {}).get(j) != r["nonce"]:
            raise Refused("key generation")
        formed = H(a["kind"], H(d), H(a["source"]), a["dealer"], key, view)
        r.update(name=formed if s.keeps("formed name") or name is None else name, key=key, share=sum(got, Lin(0)), src=a["source"] and H(a["source"]), pair={})
        w.value[H(d), r["name"]] = sum((w.polys[h][0] for h in view.get("handles") or [w.polys.get(view["salt"])] if h in w.polys), Lin(0))      # for the ideal test of later runs
        for l, ct in cts.items():
            x, y = w.F(r["half"][l], "pair", j, l, view), w.F(w.decaps(r["dk"], ct), "pair", l, j, view)
            r["pair"][l] = xor(x, y)
            w.rule((x, y), r["pair"][l])
        r["half"] = {}
        return dict(name=r["name"], view={l: s.vouch(p, r, "view", r["name"], l) for l in r["pair"]})

    @public("run")
    def store(s, run):
        r = s.runs.pop(run, {})
        if "name" not in r:
            raise Refused("no run")
        p = s.live(r["at"])
        s.need(one_key_at_the_store=all(x["key"] == r["key"] for x in p["shares"].values()) and p["bind"][1] in (None, r["key"]), a_new_name=r["name"] not in p["shares"])
        p["shares"][r["name"]] = {k: r[k] for k in ("share", "key", "src", "pair")}
        s.knows(r["key"], p["desc"]), s.write(r["at"])
        if s.keeps("step 4 at a store"):
            s.sweep()
        return True

    @public("at", "name", "to")
    def echo(s, at, name, to):
        p = s.live(at)
        x = p["shares"].get(name) or next((r for r in s.runs.values() if r.get("name") == name and r["at"] == at), None)
        if not x or to not in x["pair"] or name in p["bad"]:
            raise Refused("not held")
        s.need(stored_at_the_echo=name in p["shares"])
        if s.keeps("note first") or not getattr(s, "cut", False):
            p["note"] = True
            p["sent"].add(name), s.write(at)
        return s.vouch(p, x, "stored", name, to)

    @public("at", "name", "echoes", "word?")
    def mark(s, at, name, echoes, word=None):
        p, w = s.live(at, name), s.net
        d, x = p["desc"], p["shares"][name]
        listed = lambda j, vk: d["lines"][j - 1][1] if s.keeps("listed key of the sender") or vk is None else vk
        good = [j for j, e, vk in echoes if j in x["pair"] and (not s.keeps("valid echoes") or (e == s.tag(x["pair"][j], "stored", name, j, p["idx"]) if x["key"][0] == "F" else w.valid(listed(j, vk), e, s.string(d, "stored", name, x["key"], x["src"]))))]
        count, N = len(set(good)) if s.keeps("distinct echoes") else len(good), len(d["lines"])
        if s.keeps("no word of a dealer") or not (word and w.valid(p["bind"][2], word, "all stored", H(d))):
            if count < (N - 1 if s.keeps("all echoes") else d["T"] - 1) and not s.corrupt:
                raise Refused("all echoes")
            s.need(own_echo=name in p["sent"])
        p["marks"].add(name), s.write(at)
        return True

    @public("at", "name", "S")
    def prepare(s, at, name, S):
        p = s.live(at, name)
        i, x = s.net.rng.bytes(8), p["shares"][name]
        s.batches[i] = dict(at=at, name=name, part=x["share"] * weight(p["idx"], S), of=(x["key"], H(p["desc"]), name, p["idx"], x["share"]))
        return i

    @public("at", "batch", "name", "report", "text?")
    def respond(s, at, batch, name, report, text=None):
        p = s.live(at, name)
        if batch not in s.batches:
            raise Refused("no batch")
        b, key = s.batches[batch], p["shares"][name]["key"]
        s.need(batch_of_this_place=b["at"] == at, batch_of_this_name=b["name"] == name)
        if report:
            if key[0] == "S":
                raise Refused("no reports")
            s.need(the_mark=name in p["marks"])
            text = text if text and not s.keeps("formed report") else globals()["report"](H(p["desc"]), p["desc"]["order"], name, key)
        else:
            a = s.pick(at, "sign", name)
            s.need(an_approval_to_sign=a is not None)
            text = a["text"] if a else text
        return s.net.token(*s.batches.pop(batch)["of"], text)

    @public("key", "trigger")
    def take(s, key, trigger):
        t = trigger
        s.need(a_known_key=key in s.trig or any(s.of(p, key) for p in s.places.values()))
        if s.keeps("form also where nothing is erased") or any(p["desc"] and s.of(p, key) and above(t["order"], p["desc"]["order"]) for p in s.places.values()):
            s.need(form_of_the_design=all(t["form"] == ("acks" if d == "S" else "file") for d in s.designs(key)))
        stored = set(s.known.get(key, {})) if s.keeps("dealers stored for this key") else {h for v in s.known.values() for h in v}
        s.sound(key, t, stored | {h for k, h in s.accepted if k == key or not s.keeps("a trigger of this key")})
        if not s.keeps("signed order"):
            t["order"] = t.get("claimed", t["order"])
        if t["form"] == "acks" and (key, t["hash"]) not in s.accepted:
            s.chain.setdefault(key, []).append(t)
        s.accepted.add((key, t["hash"]))
        if t["order"] == COLD and s.keeps("a cold trigger is not held"):
            return True
        if not (key in s.trig and above(s.trig[key]["order"], t["order"]) and s.keeps("only a higher one")):
            s.trig[key] = t
        if not getattr(s, "cut", False):      # else a crash after the write
            s.sweep()
        return True

    @public("key")
    def show(s, key): return (s.chain.get(key, []) if s.keeps("show the chain") else []) + ([s.trig[key]] if key in s.trig else [])

    @public("hash")
    def receipt(s, hash):
        s.need(receipt_after_the_erasure=all(p["line"][2] != hash for p in s.places.values()))
        return s.out.get(hash)
