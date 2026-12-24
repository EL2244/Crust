"""Parts for mobile_rule_inputs.py: operators, a dealer and an outsider with the tests of Table B of proofs/adaptive-mobile.md, and the moves of a coordinator."""
from _mobile_rule import *

STEP = 1000


def terms(d): return d["design"], d["T"], d["f"], len(d["lines"]), d["g2"], d["order"]


class Operator(Reader):
    def __init__(s, w, m):
        super().__init__(w, "op " + m.name, m.corrupt)
        s.m, (s.sk, s.vk), s.n = m, w.pair("sig"), 0
        m.opkey, m.op = s.vk, s
        s.book = dict(born={}, until={}, named={}, confirmed={}, first={}, orders={}, coms={}, trig={}, strings={}, got={}, closed=set())

    def reboot(s):
        if not s.keeps("ledger"):
            s.book["orders"] = {k: v[:1] for k, v in s.book["orders"].items()}
            s.book["coms"] = {k: dict(list(v.items())[:1]) for k, v in s.book["coms"].items()}

    def word(s, kind, at, /, **m):
        """A word on the channel, which the play may deliver late or again."""
        s.n += 1
        w, life, whose = s.net, s.m.hello(), H(s.book["born"][at]) if kind != "birth" else None
        key = m.get("key") if kind == "to take" else s.m.places.get(at, dict(shares={}))["shares"].get(m.get("name"), {}).get("key")      # this and the next three lines serve the judge only
        w.held |= {H(m[x]) for x in ("desc", "source", "first") if m.get(x) and m.get("run", True) and H(m[x]) not in w.ended and not s.corrupt and key not in w.own}
        if m.get("dealer") and key not in w.own and w.dealer.get(key) != m["dealer"] and not w.by_host:
            w.exposed.add(s.book["born"][at])
        by = (w.sign(s.sk, kind, life, s.n, whose, at, m), life, s.n, whose)
        return lambda: getattr(s.m, kind.replace(" ", "_"))(by=by, **m, **({} if at is None else dict(at=at)))

    def say(s, kind, at, /, **m):
        out = s.word(kind, at, **m)()
        if kind == "birth" and out:
            s.book["born"][out[0]] = out[1]
            s.book["until"][out[1]] = m["deadline"]
        return out

    @step("line", "values")
    def naming(s, line, values): s.book["named"][line[0]] = values

    @step("key", "entry", "before?")
    def found(s, key, entry, before=()):
        """The first committee enters the ledger once the key is known. With a dealing the dealer tells its ledger again. If it does not, the entries of the join stay."""
        h, all_ = H(entry["desc"]), list(s.book["coms"].get(key, {}).values() if before is None else before) + [entry]
        s.book["first"][key], s.book["coms"][key], s.book["orders"][key] = h, {H(e["desc"]): e for e in all_}, [e["desc"]["order"] for e in all_]

    @step("key", "first", "f", "lists")
    def join(s, key, first, f, lists):
        """lists holds the ledgers of operators of the source: orders, committees and triggers."""
        s.book["first"].setdefault(key, first)
        use = lists if s.keeps("union of ledgers") else lists[:1]
        stays = lambda x, k: sum(x not in y[k] for y in lists) <= f or not s.keeps("denied entries go")
        s.book["orders"].setdefault(key, []).extend(o for y in use for o in y[0] if stays(o, 0))
        s.book["coms"].setdefault(key, {}).update({h: c for y in use for h, c in y[1].items() if stays(h, 1)})
        [s.keep(key=key, trigger=t) for y in lists for t in y[2]]

    @step("key", "trigger")
    def keep(s, key, trigger):
        have = s.book["trig"].setdefault(key, [])
        if trigger["form"] != ("acks" if key[0] == "S" else "file"):
            raise Refused("form")
        s.sound(key, trigger, {s.book["first"].get(key)} | {t["hash"] for t in have})
        any(t["hash"] == trigger["hash"] for t in have) or have.append(trigger)

    @step("key", "number")
    def order(s, key, number):
        given = s.book["orders"].setdefault(key, [])
        if key is None or not given:
            s.need(first_order=number == 0)
        else:
            s.need(above_the_ledger=number > max(given), small_step=number <= max(given) + STEP)
        key is None or given.append(number)
        return True

    @step("desc", "j", "kind", "key", "dealer")
    def confirm(s, desc, j, kind, key, dealer):
        line = desc["lines"][j - 1]
        s.need(confirm_own_keys=line in s.book["until"], twice_at_a_confirmation=len(set(keys(desc))) == len(keys(desc)), confirm_the_deadline=s.book["until"].get(line, desc["deadline"]) == desc["deadline"], as_named=s.book["named"].get(line[0], terms(desc)) == terms(desc),
               confirm_once=s.book["confirmed"].get(line[0]) in (None, (H(desc), kind, key)))
        at = next((n for n, l in s.book["born"].items() if l[0] == line[0]), max(s.book["born"], default=None))      # if no birth fits the line, the word goes to the place in the last slot
        if s.keeps("bind before the confirmation") and (at is None or not s.say("to take", at, desc=desc, kind=kind, key=key, source=None, name=None, dealer=dealer, first=None, run=False)):
            raise Refused("not bound")
        s.book["confirmed"][line[0]] = H(desc), kind, key
        return j, s.vk, H(desc), s.net.sign(s.sk, "confirm", j, H(desc), s.what(kind, key))

    def what(s, kind, key): return (kind, key[1]) if s.uses("kind and key in a confirmation") else None

    def confirmed(s, desc, ops, words, all_, kind, key):
        good = {j for j, vk, h, e in words if 1 <= j <= min(len(ops), len(desc["lines"])) and s.net.valid(ops[j - 1] if s.keeps("operator of the line") else vk, e, "confirm", j, H(desc) if s.keeps("on its hash") else h, s.what(kind, key))}
        s.need(**{all_: len(good) == len(desc["lines"])})

    def on_record(s, key, source): return H(source) == s.book["first"][key] or any(t["hash"] == H(source) for t in s.book["trig"].get(key, []))

    @step("key", "entry", "words", "source")
    def back(s, key, entry, words, source):
        """The word of an operator of the source on a committee that it is about to approve."""
        s.confirmed(entry["desc"], entry["ops"], words, "all_confirm", "move", key)
        return s.net.sign(s.sk, "backs", key, entry, H(source))

    @step("key", "entry", "words", "source", "backs")
    def enter(s, key, entry, words, source, backs):
        desc, old = entry["desc"], s.book["coms"][key].get(H(source), dict(ops=[]))["ops"]
        s.confirmed(desc, entry["ops"], words, "all_confirm", "move", key)
        s.need(entry_on_words_of_the_source=s.on_record(key, source) and len({j for j, e in backs if 1 <= j <= len(old) and s.net.valid(old[j - 1], e, "backs", key, entry, H(source))}) > source["f"])
        s.book["coms"][key][H(desc)] = entry
        desc["order"] in s.book["orders"][key] + [COLD] or s.book["orders"][key].append(desc["order"])
        return s.vk, s.net.sign(s.sk, "entered", H(desc))

    @step("key", "entry", "words", "source", "answers")
    def approve(s, key, entry, words, source, answers):
        coms, desc = s.book["coms"][key], entry["desc"]
        if not s.keeps("entry after the confirmations"):
            coms[H(desc)] = entry
        s.confirmed(desc, entry["ops"], words, "all_confirm", "move", key)
        heard = {vk for vk, e in answers if s.net.valid(vk, e, "entered", H(desc))}
        s.need(cold_operators_answer=all(set(c["ops"]) <= heard for h, c in coms.items() if c["desc"]["order"] == COLD and h not in (H(desc), H(source))))
        s.need(source_on_record=s.on_record(key, source),
               target_at_the_top=not any(above(c["desc"]["order"], desc["order"]) for c in coms.values()))
        others = {h: c["desc"] for h, c in coms.items() if h != H(desc) and c["desc"]["order"] != COLD}
        bar = source["order"] if source["order"] != COLD or not s.keeps("windows at a cold source") else max(d["order"] for d in others.values())
        bars = [bar] + [t["order"] if t["order"] != COLD or s.keeps("cold file") else TOP for t in s.book["trig"].get(key, []) if s.keeps("windows below a kept trigger")]
        s.need(windows=all(h in s.book["closed"] for h, d in others.items() if any(above(b, d["order"]) for b in bars) and (d if s.keeps("receipts by the own entry") else desc)["g2"] is not None))
        coms[H(desc)] = entry
        return True

    @step("key", "entry", "words")
    def approve_dealing(s, key, entry, words):
        """Two tests of an approval, on a dealing: the confirmations and the order. The entry comes with the dealing, and these lists have no windows."""
        s.confirmed(entry["desc"], entry["ops"], words, "all_confirm", "dealt", key)
        s.need(target_at_the_top=not any(above(c["desc"]["order"], entry["desc"]["order"]) for c in s.book["coms"][key].values()))
        return True

    @step("key", "hash", "strings", "desc?", "g2?")
    def count(s, key, hash, strings, desc=None, g2=None):
        d = s.book["coms"][key][hash]["desc"] if s.keeps("description of the ledger") or desc is None else desc
        got = s.book["got"].setdefault(hash, [])
        good = [(j, x) for j, x in strings if s.inside(j, d) and (H(x) == d["lines"][j - 1][2] or not s.keeps("hash of a receipt"))]
        got += [j for j, _ in good]
        s.book["strings"].setdefault(hash, []).extend(good)      # it shows these to whoever asks
        if (len(set(got)) if s.keeps("distinct receipts") else len(got)) >= len(d["lines"]) - (d["g2"] if s.keeps("formed count") or g2 is None else g2):
            s.book["closed"].add(hash)
        return hash in s.book["closed"]

    @step("key", "trigger", "source")
    def hand(s, key, trigger, source):
        """The machines to which a trigger goes, and the triggers that go there."""
        to = lambda h, d: (above(trigger["order"], d["order"]) or trigger["order"] == COLD and key[0] == "S") if s.keeps("all lower committees") else h == source
        chain = s.book["trig"].get(key, []) if key[0] == "S" and s.keeps("hand the chain") else []
        return sorted({m for h, c in s.book["coms"][key].items() if to(h, c["desc"]) for m in c["hosts"]}), chain + [trigger]


class Dealer(Operator):
    def __init__(s, w, key, corrupt=False):
        Party.__init__(s, w, "dealer", corrupt)
        (s.sk, s.vk), s.key, s.h, s.design, s.before = w.pair("sig"), key, None, None, []
        corrupt or w.dealer.update({key: s.vk})

    @step()
    def ledger(s): return list(s.before) if s.keeps("a dealer tells earlier committees") else []

    @step("desc", "ops", "words", "hosts?")
    def deal(s, desc, ops, words, hosts=()):
        w = s.net
        s.confirmed(desc, ops, words, "a_dealer_asks_all", "dealt", s.key)
        s.need(one_design_at_the_dealer=s.design in (None, desc["design"]), rising_dealings=all(above(desc["order"], e["desc"]["order"]) or e["desc"] == desc for e in s.before))
        s.design, told = desc["design"], list(s.before) if s.keeps("the ledger again with the dealing") else None
        s.before.append(dict(desc=desc, ops=ops, hosts=hosts))
        s.h = s.h if s.h and not s.keeps("fresh dealing") else w.poly(w.val[s.key] + getattr(s, "shift", 0), desc["T"], s.corrupt)[0]
        view, key = dict(salt=s.fresh()), (desc["design"], s.key[1])
        w.polys[view["salt"]] = s.h
        sealed = w.seal(s.h, dict(lines=[(l[3],) for l in desc["lines"]]))
        return w.show(dict(view=view, out={j: ([x], w.sign(s.sk, "deal", H(desc), j, key, view, [x])) for j, x in sealed.items()}, word=w.sign(s.sk, "all stored", H(desc)), before=told))


class Outsider(Party):
    @step("key", "told", "trigger")
    def accept(s, key, told, trigger):
        s.need(no_key_from_a_trigger=key == told)
        return s.net.valid(key[1], trigger["sig"], report(trigger["hash"], trigger["order"], trigger["name"], key))


def hosts(w, n, tag="m", corrupt=()):
    out = [Machine(w, "%s%d" % (tag, j), j in corrupt) for j in range(1, n + 1)]
    [Operator(w, m) for m in out]
    return out


class Com:
    """A committee as the coordinator sees it. lines replaces what a line shows, shown what the description shows of the naming, and reuse takes the places of another committee."""

    def __init__(K, w, ms, T, order, design, f=None, deadline=None, g2=None, lines={}, reuse=None, born=None, shown={}):
        K.w, K.ms, K.T, K.design = w, list(ms), T, design
        K.at, own = (reuse.at, reuse.desc["lines"]) if reuse else map(list, zip(*[m.op.say("birth", None, deadline=born or deadline) for m in ms]))
        K.desc = dict(design=design, T=T, f=T - 1 if f is None else f, order=order, deadline=deadline, g2=g2, lines=[lines.get(j, l) for j, l in enumerate(own, 1)])
        [m.op.naming(line=l, values=terms(K.desc)) for m, l in zip(ms, own)]
        K.number = order
        K.desc.update(shown)
        K.hash, K.all = H(K.desc), list(range(1, len(ms) + 1))
        w.desc[K.hash] = K.desc
        w.theirs |= {(K.hash, j) for j, m in enumerate(ms, 1) if m.corrupt}
        w.drawn |= {(l, K.hash, j) for j, (m, l) in enumerate(zip(ms, own), 1) if not m.corrupt and not reuse}

    def m(K, j): return K.ms[j - 1]
    def say(K, j, kind, /, **x): return K.m(j).op.say(kind, K.at[j - 1], **x)
    def do(K, j, act, **x): return getattr(K.m(j), act)(at=K.at[j - 1], **x)
    def ops(K): return [m.op.vk for m in K.ms]
    def confirms(K, key, D=None): return [x for j in K.all for x in [K.m(j).op.confirm(desc=K.desc, j=j, kind="dealt" if D else "move", key=key, dealer=D and D.vk)] if x]
    def entry(K): return dict(desc=K.desc, ops=K.ops(), hosts=[x.name for x in K.ms])
    def named(K, key, before=()): [m.op.found(key=key, entry=K.entry(), before=before) for m in K.ms]
    def told(K, kind, key, source=None, dealer=None, who=None, name=None): return all([K.say(j, "to take", desc=K.desc, kind=kind, key=key, source=source and source.desc, name=name or source and source.name, dealer=dealer, first=K.w.desc.get(K.m(j).op.book["first"].get(key)), run=True) for j in who or K.all])
    def play(K, j): K.ms[j - 1] = x = K.m(j).read(); Operator(K.w, x).book = K.w.op(x.name[:-1]).book; return x      # from now on the adversary acts for line j
    def alive(K): return [j for j in K.all if K.at[j - 1] in K.m(j).places and K.m(j).places[K.at[j - 1]]["line"][0] == K.desc["lines"][j - 1][0]]

    def echoes(K, name, to, who=None): return [(j, e, None) for j in who or K.all if j != to for e in [K.do(j, "echo", name=name, to=to)] if e]
    def mark(K, name, who=None):
        got = {j: K.echoes(name, j) for j in K.all}
        return all([K.do(j, "mark", name=name, echoes=got[j]) for j in who or K.all])

    def sign(K, name, S, report=False, text=None):
        S = list(S)
        return K.w.combine([K.do(j, "respond", batch=K.do(j, "prepare", name=name, S=S), name=name, report=report, text=text) for j in S])

    def file(K, name, key, S=None):
        sig = K.sign(name, S or K.all[:K.T], True)
        return sig and dict(form="file", hash=K.hash, order=K.desc["order"], name=name, sig=sig)

    def acks(K, name, D, sigs, who=None):
        got = [(j, name, K.do(j, "echo", name=name, to=j % len(K.all) + 1)) for j in who or K.all]
        return dict(form="acks", hash=K.hash, order=K.desc["order"], name=name, desc=K.desc, dealers=D.desc, sigs=sigs, acks=[x for x in got if x[2]])


World.op = lambda w, name: next(m for m in w.machines if m.name == name).op


class Run:
    """One run toward K, in parts that a play can cut."""

    def __init__(r, K, who=None):
        r.K, r.hello, r.seen, r.sigs = K, {j: x for j in who or K.all for x in [K.do(j, "join")] if x}, {}, []

    def deal(r, A, name, S=None, **more):
        S = list(S or A.all[:A.T])
        out = {j: x for j in S for x in [A.do(j, "deal", name=name, S=S, **more)] if x}
        r.view, r.sigs = dict(handles=[x["handle"] for x in out.values()], S=S), [(j, x["sig"]) for j, x in out.items()]
        r.out = {i: ([x["points"][i] for x in out.values()], None) for i in r.K.all if all(i in x["points"] for x in out.values())}
        return len(out) == len(S)

    def make(r):
        w, K = r.K.w, r.K
        if len(r.hello) < len(K.all):
            return None
        key = w.key(K.design)
        h = w.poly(w.val[key], K.T)[0]
        w.polys["made", h] = {j: x["nonce"] for j, x in r.hello.items()}
        r.view, r.out = dict(handles=[h], key=key), {j: ([x], None) for j, x in w.show(w.seal(h, K.desc)).items()}
        return key

    def dealt(r, got): r.view, r.out = got["view"], got["out"]

    def hear(r, who=None, **more):
        K = r.K
        for j in who or r.hello:
            cts = {l: r.hello[l]["cts"][j] if l in r.hello else bytes(32) for l in K.all if l != j}
            x = j in r.out and j in r.hello and K.m(j).points(run=r.hello[j]["run"], view=r.view, points=r.out[j][0], cts=cts, **({"sig": r.out[j][1]} if r.out[j][1] else {}), **more)
            if x:
                r.seen[j], r.name = x, x["name"]
        return r.seen

    def store(r, who=None): return all([r.K.m(j).store(run=r.hello[j]["run"]) for j in who or r.seen])

    def trigger(r, key, A=None):
        K = r.K
        return K.acks(r.name, A, r.sigs) if key[0] == "S" else K.mark(r.name) and K.file(r.name, key)


def first(w, ms, T, design, order=0, **more):
    """A key generation to its end. The committee gets key, name and, with key files, a trigger."""
    K = Com(w, ms, T, order, design, **more)
    K.told("made", None)
    r = Run(K)
    K.key = r.make()
    r.hear(), r.store()
    K.name = r.name
    K.mark(K.name)
    K.trigger = design != "S" and K.file(K.name, K.key)
    K.named(K.key)
    return K


def give(A, B, S=None, name=None): return all([A.say(j, "to give", name=name or A.name, desc=B.desc) for j in S or A.all[:max(A.T, A.desc["f"] + 1)]])


def begun(A, B, S=None, who=None, name=None):
    """A move up to the points at the new places, on words of operators that no duty has tested."""
    S = S or A.all[:max(A.T, A.desc["f"] + 1)]
    B.key = A.key
    B.told("move", A.key, A, who=who, name=name), give(A, B, S, name)
    r = Run(B, who)
    r.deal(A, name or A.name, S) and r.hear()
    B.name = getattr(r, "name", None)
    return r


def move(A, B, S=None):
    r = begun(A, B, S)
    B.trigger = bool(r.seen) and r.store() and r.trigger(A.key, A)
    return B.trigger


def duties(A, B, words=None, tell=True):
    """The tests of Table B before a move, at each operator of both committees."""
    ops, key = list(dict.fromkeys(m.op for m in A.ms + B.ms)), A.key
    lists = [(x.op.book["orders"].get(key, []), x.op.book["coms"].get(key, {}), x.op.book["trig"].get(key, [])) for x in A.ms]
    for m in B.ms:
        key in m.op.book["first"] or m.op.join(key=key, first=A.m(A.T).op.book["first"][key], f=A.desc["f"], lists=lists)
        [m.op.count(key=key, hash=h, strings=list(v)) for x in A.ms for h, v in list(x.op.book["strings"].items()) if h in m.op.book["coms"][key] and h not in m.op.book["closed"]]
    if B.number != COLD and not all([o.order(key=key, number=B.number) for o in ops]):
        return False
    words = B.confirms(key) if words is None else words
    cold = [B.w.op(m) for h, c in A.m(A.T).op.book["coms"][key].items() if c["desc"]["order"] == COLD and h != A.hash for m in c["hosts"]] if tell else []
    backs = [(j, A.m(j).op.back(key=key, entry=B.entry(), words=words, source=A.desc)) for j in A.all] if cold else []
    answers = [x for o in cold for x in [o.enter(key=key, entry=B.entry(), words=words, source=A.desc, backs=backs)] if x]
    return all([o.approve(key=key, entry=B.entry(), words=words, source=A.desc, answers=answers) for o in ops])


def hand(key, t, *ms): return [m.take(key=key, trigger=t) for m in ms if not m.corrupt] if t else []


def handed(B, t, A):
    """The operators in the ledger keep the trigger, and one of them hands it on."""
    if t:
        [B.w.op(m).keep(key=A.key, trigger=t) for m in sorted({m for c in B.m(1).op.book["coms"][A.key].values() for m in c["hosts"]}) if A.key in B.w.op(m).book["first"]]
        to, chain = B.m(1).op.hand(key=A.key, trigger=t, source=A.hash)
        return [hand(A.key, x, *[m for m in B.w.machines if m.name in to]) for x in chain][-1]


def forged(w, key, hash, order, name=b"x"): return dict(form="file", hash=hash, order=order, name=name, sig=w.sign(w.gsk[key], report(hash, order, name, key)))      # by whoever holds the key


def foreign(w, ms, design="F"):
    """A key that the adversary holds, dealt to places on these machines."""
    Z = w.key(design, own=True)
    D, K = Dealer(w, Z, True), Com(w, ms + hosts(w, 1, "z", {1}), 1, 0, design)
    K.told("dealt", Z, dealer=D.vk)
    r = Run(K)
    r.dealt(D.deal(desc=K.desc, ops=K.ops(), words=[])), r.hear(), r.store()
    K.key, K.name = Z, r.name
    return K
