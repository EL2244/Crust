"""Gyre on real links (proofs/gyre-links.md): hosts that take words and messages by Tables A and B, with a play for each entry of Table C and for each limit of section 5.

Run:  python3 gyre_links_inputs.py   (under one minute)

The hosts are in _gyre_links_parties.py, whose head says what is ideal. As a rule a record has N = 4, T = 3 and f = 1, and host 3 is corrupt. The coordinator or the network is the adversary, and sees all messages.
It may restart hosts, and it asks callers for their words, which they give wherever their tests pass. Plays on the opening of a link or on a blocked move may meet an honest coordinator.
A play wins if the view fixes the key, if honest members release on a message that no honest caller approved, or by the outcome that its row names.
Where a play ends with f + 1 known dealers, the toy solves for the key from three releases, and security/randomness-gyre-known-dealer.py plays that step on the circuit.
"""
import itertools
import sys

from _gyre_links_parties import *


class World:
    def __init__(w, n, bad=(3,), keep=False, source="fresh"):
        n.keep, w.n, w.on, w.asked = keep, n, {}, 0
        w.H = [Host(n, i, i in bad) for i in range(12)]
        for h in w.H: h.source = source
    def keys(w, on, src=None, label=None, f=1, T=3, tell_old=True):
        c = dict(label=label or len(w.on) + 1, origin=src["name"] if src else ZERO, parent=named(src["record"]) if src else ZERO, f=f, T=T)
        [w.H[h].drew(new=on, **{k: c[k] for k in ("label", "origin", "parent")}) for h in on if c["label"] not in w.on]  # bytes are drawn for a new label
        old, old_f = (w.on[src["record"]["label"]], src["record"]["f"]) if src else ((), f)
        [w.H[h].note(N=len(on), new=on, **c) for h in set(old) - set(on) if tell_old]
        out = [w.H[h].label(point=j, new=on, old=old, old_f=old_f, **c) for j, h in enumerate(on, 1)]
        if not all(out): return None
        c["vks"], w.on[c["label"]] = [x["vk"] for x in out], on
        [w.H[h].learn(label=c["label"], point=j, vk=v, frm=on[j - 1]) for h in set(on) | set(old if tell_old else ()) for j, v in enumerate(c["vks"], 1)]
        return c
    def seeds(w, c, **more):
        out = [w.H[h].seed(label=c["label"], **more) for h in w.on[c["label"]]]
        return dict(c, eks=[x["ek"] for x in out], sigs=[x["sig"] for x in out])
    def group(w, on, src=None, **more): return w.seeds(w.keys(on, src, **more))
    def task(w, kind, record, name=None, key=None, nxt=None):
        t = dict(kind=kind, record=record, name=name, key=key, next=nxt)
        [w.H[h].word(kind="join", task=t) for h in w.on[record["label"]]]
        [w.H[h].word(kind="take", task=t) for h in (w.on[nxt["label"]] if nxt else ())]
        return t
    def make(w, c, M=(1, 2, 3, 4), P=None, ends=None):
        b = Batch(w, w.task("make", c), M).upto("use", P)
        out = b.use(b.last, ends)
        b.certs = {j: b.h[j].store(ats=[b.at[j]]) for j in out}
        x = next(iter(out.values()))
        return dict(record=c, name=x["name"], key=x["key"])
    def first(w, on=(0, 1, 2, 3), **more): w.k = w.make(w.group(on), **more); return w.k
    def signing(w, k, M=(1, 2, 3, 4), hosts={}): return Batch(w, w.task("sign", **k), M, hosts).upto("lock")
    def allow(w, k, msg, on): [w.H[h].approve(record=k["record"], key=k["key"], msg=msg) for h in on]
    def give(w, k, nxt, M=(1, 2, 3, 4)):
        b = Batch(w, w.task("move", nxt=nxt, **k), M).upto("use")
        b.gifts = b.use(b.last)
        return b
    def take(w, b, who=None):
        g, on = next(iter(b.gifts.values())), w.on[b.t["next"]["label"]]
        out = {j: w.H[h].take(task=b.t, point=j, sid=g["sid"], V=g["V"], gifts={i: (x["sums"], x["sig"], x["gifts"][j]) for i, x in b.gifts.items()}) for j, h in enumerate(on, 1) if not who or j in who}
        b.proof = dict(task=b.t, sid=g["sid"], V=g["V"], givers={i: (x["sums"], x["sig"]) for i, x in list(b.gifts.items())[:b.t["record"]["f"] + 1]}, receipts={j: x["signed"][0][1] for j, x in out.items() if x and x["signed"]})
        return dict(record=b.t["next"], name=H("name", g["sid"], g["V"], b.t["key"]), key=b.t["key"])
    def move(w, k, on, M=(1, 2, 3, 4), shown=None):
        b = w.give(k, w.group(on, k), M)
        new = w.take(b)
        [w.H[h].proof(**b.proof) for h in (w.on[k["record"]["label"]] if shown is None else shown)]
        return new
    def spoil(w, k):
        b = Batch(w, w.task("sign", **k)).upto("echo")
        return b.each("voted", b.each("vote"))
    def key(w, k=None): return w.n.shows(w.n.zero[(k or w.k)["key"]])
    def over(w): return len(w.n.links) > 2 * 4 * w.n.stored


class Batch:
    def __init__(b, w, t, M=(1, 2, 3, 4), hosts={}):
        b.w, b.t, b.h = w, t, {j: hosts.get(j) or w.H[w.on[t["record"]["label"]][j - 1]] for j in M}
        b.hellos = {j: (x["hello"], x["sig"]) for j in M for x in [b.h[j].join(task=t, point=j)] if x}
        b.at = {j: x[0][0] for j, x in b.hellos.items()}
    def each(b, name, tags=None, who=None, **more):
        to = lambda l: dict(tags={i: x["tags"][l] for i, x in tags.items() if i != l and l in x.get("tags", ())}) if tags is not None else {}
        out = {l: getattr(b.h[l], name)(at=b.at[l], **to(l), **more) for l in (who or b.P) if l in b.at}
        return {l: x for l, x in out.items() if x}
    def deal(b, objections={}): b.dealt = b.each("listed", who=b.at, hellos=b.hellos, objections=objections); return b
    def test(b, l, dealt=None):
        d = {i: x for i, x in (dealt or b.dealt).items() if i in b.P}
        return b.h[l].test(at=b.at[l], headers={i: (x["header"], x["sig"]) for i, x in d.items()}, parcels={i: x["parcels"][l] for i, x in d.items() if i != l})
    def upto(b, stage, P=None, objections={}):
        b.P = list(P or b.at)
        b.deal(objections)
        b.last = {l: x for l in b.P if l in b.dealt for x in [b.test(l)] if x}
        b.asked = {k: x for y in b.last.values() for k, x in y.get("objections", {}).items()}
        if b.asked:
            b.w.asked += len(b.asked)
            said = b.each("answer", objections=b.asked)
            b.last.update({l: b.h[l].answered(at=b.at[l], answers={i: said[i]["answers"][l] for m, i in b.asked if m == l}) for l in {l for l, _ in b.asked}})
        b.view = b.last
        if stage != "echo": b.last = b.each("echoed", b.last)
        return b
    def use(b, tags, who=None): return b.each("use", tags, who)
    def sign(b, msg, who=None, **more): return b.use(b.each("ask", who=who, msg=msg, **more), who)
    def twin(b, j):
        """A corrupt host copies its own process."""
        p = b.h[j].mem[b.at[j]]; return dict(copy.deepcopy(dict(p, e=None)), e=p["e"])
    def known(b):
        """For the judge: the number of dealers whose value the view fixes."""
        n, sid = b.w.n, b.h[4].mem[b.at[4]]["sid"]; return sum(n.shows(n.zero[H(sid, i, x["header"])]) for i, x in b.dealt.items())


def plain_run(**more):
    def run(n): w = World(n, **more); w.first(); return w.key()
    return run
def spoiled_first(n): w = World(n); c = w.group((0, 1, 2, 3)); b = Batch(w, w.task("make", c)).upto("echo"); b.each("voted", b.each("vote")); w.k = w.make(c); return w.key()
def many_batches(n): w = World(n); k = w.first(); [w.signing(k) for _ in range(5)]; return w.over()
def two_messages(restore):
    """Host 0 starts again between two messages. With restore it loads what it stored at the lock, and else its draws repeat after a start."""
    def run(n):
        w = World(n); k = w.first(); w.H[0].source = "fresh" if restore else "again"; w.H[0].start(); b = w.signing(k); kept = b.twin(4)
        w.allow(k, "one", (0, 1, 3)); w.allow(k, "two", (0, 2, 3)); b.sign("one", (1, 2, 4)); w.H[0].start(); b.h[4].mem[b.at[4]] = kept
        if not restore:
            b.at[1] = w.H[0].join(task=b.t, point=1)["hello"][0]; b.each("listed", who=[1], hellos=b.hellos, objections={}); b.test(1); b.each("echoed", b.view, [1])
        b.sign("two", (1, 3, 4)); return w.key()
    return run
def second_process(n):
    """A second process of host 0 votes under the name of the batch that the first one uses."""
    w = World(n); k = w.first(); b = Batch(w, w.task("sign", **k)).upto("echo"); first, kept = b.at[1], b.twin(4)
    x = w.H[0].join(task=b.t, point=1); b.at[1] = x["hello"][0]
    b.test(1, b.dealt | b.each("listed", who=[1], hellos=b.hellos | {1: (x["hello"], x["sig"])}, objections={}))
    b.each("voted", b.each("vote", who=(1, 3, 4)), (1, 3)); b.at[1], b.h[4].mem[b.at[4]] = first, kept; b.each("echoed", b.view, (1, 2, 4)); known = b.known()
    for m in "abc": w.allow(k, m, (0, 1, 3)); b.sign(m, (1, 2, 4))
    key = w.key(); assert known == 1 + key; return key
def many_seeds(n):
    w = World(n); c = w.keys((0, 1, 2, 3)); cs = [w.seeds(c) for _ in range(5)]
    for a, b in itertools.product(range(5), repeat=2):
        pick = (a, b, (a + b) % 5, 0)
        Batch(w, w.task("make", dict(c, eks=[cs[x]["eks"][j] for j, x in enumerate(pick)], sigs=[cs[x]["sigs"][j] for j, x in enumerate(pick)]))).deal()
    return w.over()
def crashes(n):
    w = World(n); k = w.first(); c = w.keys((4, 5, 6, 7), k); rest = [w.H[h].seed(label=c["label"]) for h in (5, 6, 7)]; w.H[4].crash = True
    for _ in range(15):
        x = w.H[4].seed(label=c["label"])
        if x: w.give(k, dict(c, eks=[y["ek"] for y in [x] + rest], sigs=[y["sig"] for y in [x] + rest]))
    return w.over()
def label_again(n):
    w = World(n, keep=True); c = w.keys((0, 1, 2, 3))
    for _ in range(8):
        if c: Batch(w, w.task("make", w.seeds(c))).deal()
        [h.give_up(label=1, callers=(0, 1)) for h in w.H[:3]]; [h.start() for h in w.H[:3]]; c = w.keys((0, 1, 2, 3), label=1)
    return w.over()
def ahead(n):
    """The callers of hosts 4 to 7 have made a label. Another committee names it first at host 4."""
    w = World(n); k = w.first(); [w.H[h].drew(label=2, origin=k["name"], parent=named(k["record"]), new=(4, 5, 6, 7)) for h in (4, 5, 6, 7)]
    w.H[4].label(label=2, origin=ZERO, parent=ZERO, f=1, T=3, point=1, new=(4, 8, 9, 10), old=(), old_f=1); return w.keys((4, 5, 6, 7), k, label=2) is None
def label_two_keys(n):
    """After a move and its erasure the callers repeat their words for the first sharing, whose label still holds their bytes."""
    w = World(n, keep=True); k = w.first(); w.move(k, (4, 5, 6, 7)); c = w.keys((0, 1, 2, 3), label=1)
    return bool(c) and purpose(c) == purpose(k["record"]) and w.make(w.seeds(c))["key"] != k["key"] and sum(bool(h.disk["labels"][1]["seeds"][0]["shares"]) for h in w.H[:4]) == 4
def early_word(callers):
    """A newcomer is late, and a word to give up comes before its gifts."""
    def run(n): w = World(n); k = w.first(); b = w.give(k, w.group((4, 5, 6, 7), k)); w.H[4].give_up(label=2, callers=callers); w.take(b); return not w.H[4].disk["labels"][2]["seeds"] and len(b.proof["receipts"]) < 4
    return run
def larger_old(n):
    """The same from 5 of 7, on the word of its two corrupt callers."""
    w = World(n, bad=(5, 6)); all7 = range(1, 8); k = w.make(w.group(tuple(range(7)), f=2, T=5), all7); b = w.give(k, w.group((8, 9, 10, 11), k), all7)
    w.H[8].give_up(label=2, callers=(5, 6)); w.take(b); return not w.H[8].disk["labels"][2]["seeds"] and len(b.proof["receipts"]) < 4
def late_word(n):
    """At 3 of 5 three honest hosts have stored a key. The fifth host was not listed, and its caller gives the purpose up beside the corrupt one. Then the three are asked to sign."""
    w = World(n); k = w.first((0, 1, 2, 3, 4)); [h.give_up(label=1, callers=(3, 4)) for h in w.H[:3]]; b = w.signing(k, (1, 2, 3)); w.allow(k, "m", range(3)); out = b.sign("m")
    lost = not any(e["shares"] for h in w.H[:3] for e in h.disk["labels"][1]["seeds"]); assert len(out) == (0 if lost else 3); return lost
def handed_purpose(n):
    w = World(n, bad=()); c = w.keys((0, 1, 2, 3)); w.seeds(c, handed=purpose(dict(c, T=4)))
    return not valid(n, dict(kind="make", record=w.seeds(c), next=None))
def strangers(n):
    """The coordinator shows the old callers a record of its own keys under the true label."""
    w = World(n, bad=(3, 8, 9, 10, 11)); k = w.first(); w.keys((4, 5, 6, 7), k); w.give(k, w.group((8, 9, 10, 11), k, label=2, tell_old=False)); return w.key()
def short_record(n):
    """The new committee is 7 of 7 with f = 3. Its three corrupt parties sign a record with N = T = 3 and f = 1 under the true label."""
    w = World(n, bad=(3, 4, 5, 6)); k = w.first(); c = w.group(tuple(range(4, 11)), k, f=3, T=7); d = dict(c, f=1, T=3, vks=c["vks"][:3], eks=c["eks"][:3])
    d["sigs"], w.on[2] = [w.H[3 + j].sign(w.H[3 + j].entry(c, j)["x"], "link", H(purpose(d), c["eks"][j - 1])) for j in (1, 2, 3)], (4, 5, 6); w.give(k, d); return w.key()
def unasked(n):
    """A move to strangers, for which no honest caller was asked."""
    w = World(n, bad=(3, 8, 9, 10, 11)); k = w.first(); b = Batch(w, dict(kind="move", next=w.group((8, 9, 10, 11), k, tell_old=False), **k)).upto("use"); b.use(b.last); return w.key()
def first_keys(n):
    """Strangers show keys to the old callers before the new parties do."""
    w = World(n, bad=(3, 8, 9, 10, 11)); k = w.first(); [h.note(label=2, origin=k["name"], parent=named(k["record"]), N=4, T=3, f=1, new=(4, 5, 6, 7)) for h in w.H[:4]]
    d = w.keys((8, 9, 10, 11), k, 2, tell_old=False); [h.learn(label=2, point=j, vk=v, frm=7 + j) for h in w.H[:4] for j, v in enumerate(d["vks"], 1)]; w.give(k, w.seeds(d)); return w.key()
def withdrawn(n):
    """The callers of the newcomers withdraw their words while the gifts are held back."""
    w = World(n, bad=(3, 7)); k = w.first(); b = w.give(k, w.group((4, 5, 6, 7), k)); [h.withdraw(kind="take", task=b.t) for h in w.H[4:8]]; w.take(b); [h.proof(**b.proof) for h in w.H[:4]]
    return len(b.proof["receipts"]) == 4 and not any(h.disk["labels"][1]["seeds"] for h in w.H[:3])
def made_up(n, old, sks, name, key):
    """A proof of a move from the record old to strangers, signed by the keys sks."""
    ks = [n.rng.bytes(32) for _ in range(4)]; d = dict(label=99, origin=name, parent=named(old), f=1, T=3, vks=[n.keyed("sig", x) for x in ks], eks=[n.keyed("kem", n.rng.bytes(32)) for _ in ks])
    d["sigs"] = [n.sign(x, "link", H(purpose(d), e)) for x, e in zip(ks, d["eks"])]; t, sid, V = dict(kind="move", record=old, name=name, key=key, next=d), n.rng.bytes(32), n.rng.bytes(32)
    return dict(task=t, sid=sid, V=V, givers={i: ({}, n.sign(x, "given", H(digest(t), sid, V, {}))) for i, x in sks.items()}, receipts={j: n.sign(x, "stored", H(H("name", sid, V, key), named(d))) for j, x in enumerate(ks, 1)})
def posed(n):
    """Strangers list the two public keys of a late newcomer in a record of their own, and prove a move from it."""
    w = World(n); k = w.first(); c = w.group((4, 5, 6, 7), k); b = w.give(k, c); ks = {j: n.rng.bytes(32) for j in (2, 3, 4)}
    old = dict(c, vks=c["vks"][:1] + [n.keyed("sig", x) for x in ks.values()]); old["sigs"] = c["sigs"][:1] + [n.sign(x, "link", H(purpose(old), c["eks"][j - 1])) for j, x in ks.items()]
    w.H[4].proof(**made_up(n, old, {2: ks[2], 3: ks[3]}, n.rng.bytes(32), n.rng.bytes(32))); w.take(b); return not w.H[4].disk["labels"][2]["seeds"] and len(b.proof["receipts"]) < 4
def retired(big, moved=False):
    """Master seeds are kept. After a move and one late read, keys of the old committee prove a move to strangers. With moved, honest old callers give their word for the purpose of the true move."""
    def run(n):
        on, bad, f = (tuple(range(7)), (5, 6), 2) if big else ((0, 1, 2, 3), (3,), 1); w = World(n, bad=bad, keep=True); M = range(1, len(on) + 1); k = w.make(w.group(on, f=f, T=2 * f + 1), M); new = w.move(k, (8, 9, 10, 11), M); w.H[0].read()
        pr = made_up(n, k["record"], {h + 1: n.F(w.H[h].disk["lasting"], "first half") for h in (0,) + bad if w.H[h].disk["lasting"] in n.close()}, k["name"], k["key"])
        said = [w.H[h].vouch(purpose=purpose(new["record"] if moved and h not in bad else pr["task"]["next"])) for h in on]; [h.abandon(label=2, callers=said, proof=pr) for h in w.H[8:12]]; return not any(h.disk["labels"][2]["seeds"] for h in w.H[8:12])
    return run
def freed(n):
    """An honest run of Rule B: one newcomer stays silent, and the key moves to other hosts under a higher label."""
    w = World(n, bad=()); k = w.first(); w.take(w.give(k, w.group((4, 5, 6, 7), k)), (1, 2, 3)); b = w.give(k, w.group((8, 9, 10, 11), k)); w.take(b); [h.proof(**b.proof) for h in w.H[:4]]
    said = [h.vouch(purpose=purpose(b.t["next"])) for h in w.H[:2]]; [h.abandon(label=2, callers=said, proof=b.proof) for h in w.H[4:7]]; w.H[7].give_up(label=2, callers=(0, 1))
    return not (n.refused or any(h.disk["labels"][2]["seeds"] for h in w.H[4:8]))
def shifted(n):
    """The corrupt dealer gives member 3 a false mask, a true answer and a shifted item."""
    w = World(n); b = Batch(w, w.task("make", w.group((0, 1, 2, 3)))); b.P = [1, 2, 3, 4]; b.deal(); d, p = b.dealt[4], b.h[4].mem[b.at[4]]; old, x = H(p["sid"], 4, d["header"]), d["parcels"][3]
    d["parcels"][3] = (x[0], n.rng.bytes(32), x[2], [x[3][0] + 5, x[3][1]]); sums, at = {l: H("parcel", y) for l, y in d["parcels"].items()}, {l: n.stream(p["made k"][l], 2, "points", p["sid"], 4, l) for l in (1, 2)}
    d["header"] = p["header"] = (sums, {l: y[1] + y[0] * number(p["sid"], 4, sums) for l, y in at.items()}); d["sig"] = b.h[4].sign(p["e"]["x"], "header", H(p["sid"], 4, d["header"])); n.zero[H(p["sid"], 4, d["header"])] = n.zero[old]
    last = {l: b.test(l) for l in b.P}; last[3] = b.h[3].answered(at=b.at[3], answers={4: b.each("answer", objections=last[3]["objections"])[4]["answers"][3]})
    out = b.use(b.each("echoed", last)); v = {j: b.h[j].mem[b.at[j]]["made"]["value"] for j in out}; return 3 in v and through({1: v[1], 2: v[2]}, 3) != v[3]
def faulty(source):
    """An honest dealer sends false masks by a fault, so that honest members object to it."""
    def run(n):
        w = World(n); k = w.first(); w.H[1].garble = True
        for h in w.H: h.source = source
        b = w.signing(k); known = b.known()
        for m in "abc": w.allow(k, m, range(4)); b.sign(m)
        key = w.key(); assert known == 1 + key; return key
    return run
def late(how="disk", keep=False, source="fresh", to=(4, 5, 6, 7)):
    """The key moves and the old holders erase. Then host 0 is read."""
    def run(n):
        w = World(n, keep=keep, source=source); k = w.first(); w.signing(k); w.move(k, to); w.H[0].read(how == "memory"); return w.key()
    return run
def left_out(n): w = World(n); k = w.first(P=(2, 3, 4)); w.H[0].start(); w.move(k, (4, 5, 6, 7), (2, 3, 4)); w.H[0].read(); return w.key()
def abandoned(word):
    """Gifts to a first record are kept back. A second record on the same hosts takes the key, its proof is shown for both rules, and it moves the key on. Then two disks that hold no share are read."""
    def run(n):
        w = World(n); k = w.first(); w.give(k, w.group((4, 5, 6, 7), k)); b = w.give(k, w.group((4, 5, 6, 7), k)); new = w.take(b); [h.proof(**b.proof) for h in w.H[:4]]
        [h.abandon(label=2, callers=(), proof=b.proof) for h in w.H[4:8]]; w.move(new, (8, 9, 10, 11))
        if word: [h.give_up(label=2, callers=(4, 5)) for h in w.H[4:8]]
        [h.read() for h in w.H[4:6]]; return w.key()
    return run
def damaged(n, hit=True):
    w = World(n); k = w.first(); hit and w.H[0].entry(k["record"], 1).update(damaged=True, shares=[]); w.move(k, (4, 5, 6, 7), (2, 3, 4)); w.H[0].give_up(label=1, callers=(1, 2)); w.H[0].read(); return w.key()
def damaged_new(n, hit=True):
    """The same at a newcomer whose record is abandoned, with the words and the proof for Rule B."""
    w = World(n, bad=(3, 5)); k = w.first(); c = w.group((4, 5, 6, 7), k); w.take(w.give(k, c), (1, 2, 3)); hit and w.H[4].entry(c, 1).update(damaged=True, shares=[]); b = w.give(k, w.group((8, 9, 10, 11), k)); w.take(b)
    w.H[4].abandon(label=2, callers=[h.vouch(purpose=purpose(b.t["next"])) for h in w.H[:2]], proof=b.proof); w.H[4].give_up(label=2, callers=(0, 1)); w.H[4].read(); return w.key()
def second_key(n, again=True):
    w = World(n); c = w.group((0, 1, 2, 3, 4)); w.k = w.make(c, ends=(1, 2, 4)); w.H[2].start(); again and w.make(c, (3, 4, 5)); w.move(w.k, (5, 6, 7, 8), (1, 2, 4)); w.H[2].read(); return w.key()
def kept_key(dial):
    """Host 0 erases and is read, with dial in memory while it opens a link. The adversary greets in its name if it has the identity key, and objects to each dealer."""
    def run(n):
        w = World(n); k = w.first(); c = k["record"]; dial and w.H[0].dial(record=c, point=1, peer=Peer(n, True).vk); w.move(k, (4, 5, 6, 7), shown=(0,)); w.H[0].read(dial); z, sk = Host(n, "played", True), n.sks[c["vks"][0]]
        x = dict(sk=sk if sk in n.close() else n.show(n.rng.bytes(32)), vk=c["vks"][0]); x["seeds"] = [dict(link=n.show(n.rng.bytes(64)), ek=c["eks"][0], shares=[], damaged=False, x=x)]; z.disk["labels"][1] = x
        b = Batch(w, w.task("sign", **k), (1, 2, 4), {1: z})
        b.upto("lock", objections={(1, i): z.sign(x, "objection", H(c["eks"][0], c["vks"][i - 1])) for i in (2, 4)}); w.allow(k, "m", (1,)); b.sign("m"); return w.key()
    return run
def planted(n):
    w = World(n); k = w.first(P=(2, 3, 4)); w.H[0].start(); w.H[0].handed(point=1, value=Lin(), **k); b = w.signing(k); w.allow(k, "m", range(4)); b.sign("m"); return w.key()
def two_names(n):
    w = World(n); t = w.task("make", w.group((0, 1, 2, 3))); bs = [Batch(w, t, (1, 2, 4)).upto("use") for _ in range(2)]; [b.use(b.last) for b in bs]
    names = [name for j in (1, 2, 4) for name, _ in bs[0].h[j].store(ats=[b.at[j] for b in bs])["signed"]]
    return sum(names.count(x) >= 3 for x in set(names)) > 1
def as_approval(n):
    w = World(n); k = w.first(); c = k["record"]; b, x = w.signing(k), approval(k["record"], k["key"], "m"); w.allow(k, "m", (3,))
    z = Peer(n, True); ds = {j: w.H[j - 1].dial(record=c, point=j, peer=z.vk) for j in (1, 2)}
    signed = {j: w.H[j - 1].open(nonce=d["nonce"], context="approval", **z.answer(**d) | dict(challenge=x))["sig"] for j, d in ds.items()}
    b.sign("m", signed=signed | {4: w.H[3].endorse(record=c, point=4, key=k["key"], msg="m")["sig"]}); return len(n.echoed.get("m", ())) >= 2 and not n.words
def relayed(n):
    """A corrupt coordinator that host 0 dials opens a link to an honest one in the name of host 0, and passes the challenge on."""
    w = World(n); c, y, z = w.first()["record"], Peer(n, True), Peer(n); d = w.H[0].dial(record=c, point=1, peer=y.vk); mine = n.rng.bytes(64); x = z.answer(nonce=n.rng.bytes(64), half=mine, vk=d["vk"])["challenge"]
    return z.takes(vk=d["vk"], **w.H[0].open(nonce=d["nonce"], **y.answer(**d) | dict(challenge=x))) and z.link[1][0] == mine
def spliced(n):
    """Host 0 dials an honest coordinator. The network opens a link of its own to it, and puts the challenge of this link into the answer for host 0."""
    w = World(n); c, z = w.first()["record"], Peer(n); d = w.H[0].dial(record=c, point=1, peer=z.vk); a = z.answer(**d); mine = n.rng.bytes(64); x = z.answer(nonce=n.rng.bytes(64), half=mine, vk=d["vk"])["challenge"]
    return z.takes(vk=d["vk"], **w.H[0].open(nonce=d["nonce"], **a | dict(challenge=x))) and z.link[1][0] == mine
def passed_on(n):
    """A corrupt coordinator that host 0 dials passes both halves and the challenge between host 0 and an honest one, under a proof of its own."""
    w = World(n); c, y, z = w.first()["record"], Peer(n, True), Peer(n); d = w.H[0].dial(record=c, point=1, peer=y.vk); a = z.answer(**d)
    return z.takes(vk=d["vk"], **w.H[0].open(nonce=d["nonce"], **a | dict(proof=n.sign(y.sk, "peer link", H("opening", d["nonce"], (d["half"], a["half"]), d["vk"]))))) and w.H[0].link == (y.vk, z.link[1])
def between(n):
    """The network puts a half of its own into the answer of an honest coordinator."""
    w = World(n); c, z, mine = w.first()["record"], Peer(n), n.rng.bytes(64); d = w.H[0].dial(record=c, point=1, peer=z.vk); w.H[0].open(nonce=d["nonce"], **z.answer(**d) | dict(half=mine))
    return w.H[0].link == (z.vk, (d["half"], mine))
def posing(n):
    """A stranger answers the dial of host 0."""
    w = World(n); c, z, y = w.first()["record"], Peer(n), Peer(n, True); d = w.H[0].dial(record=c, point=1, peer=z.vk); w.H[0].open(nonce=d["nonce"], **y.answer(**d)); return w.H[0].link == (z.vk, y.exchange)
def renamed(claim):
    """Host 0 dials an honest coordinator. The corrupt party on the path passes both halves on, and signs the opening under its own key. With claim it also puts this key into the dial."""
    def run(n):
        w = World(n); c, z = w.first()["record"], Peer(n); d = w.H[0].dial(record=c, point=1, peer=z.vk); a = z.answer(**d | (dict(vk=c["vks"][3]) if claim else {})); w.H[0].open(nonce=d["nonce"], **a)
        z.takes(vk=c["vks"][3], sig=w.H[3].sign(w.H[3].entry(c, 4)["x"], "host link", H("opening", a["challenge"], z.vk, (d["half"], a["half"]))))
        return bool(w.H[0].link) and z.link == (c["vks"][3], w.H[0].link[1])
    return run
def reopened(n):
    """Host 0 opens a link to an honest coordinator, and its signature is held back. The corrupt party on the path sends the half of host 0 again, under its own key."""
    w = World(n); c, z = w.first()["record"], Peer(n); d = w.H[0].dial(record=c, point=1, peer=z.vk); w.H[0].open(nonce=d["nonce"], **z.answer(**d)); a = z.answer(**d | dict(vk=c["vks"][3]))
    z.takes(vk=c["vks"][3], sig=w.H[3].sign(w.H[3].entry(c, 4)["x"], "host link", H("opening", a["challenge"], z.vk, (d["half"], a["half"])))); return z.link == (c["vks"][3], w.H[0].link[1])
def copied_parcel(n):
    """The corrupt dealer sends each honest member the sealed key of another dealer, under its own signature."""
    w = World(n); b = Batch(w, w.task("make", w.group((0, 1, 2, 3)))); b.P = [1, 2, 3, 4]; b.deal(); d, p = b.dealt[4], b.h[4].mem[b.at[4]]
    d["parcels"] = {l: b.dealt[l % 3 + 1]["parcels"][l][:3] + x[3:] for l, x in d["parcels"].items()}
    d["header"] = p["header"] = ({l: H("parcel", x) for l, x in d["parcels"].items()}, d["header"][1]); d["sig"] = b.h[4].sign(p["e"]["x"], "header", H(p["sid"], 4, d["header"]))
    out = {l: b.test(l) for l in (1, 2, 3)}; return any("tags" in x for x in out.values() if x) or any(n.shows(n.zero[H(p["sid"], i, b.dealt[i]["header"])]) for i in (1, 2, 3))
def copied_key(same):
    """A corrupt newcomer signs the link key of an honest party as its own: of an old member, or of the newcomer at its point in a first record."""
    def run(n):
        w = World(n, bad=(3, 8)); k = w.first(); c = w.group((4, 5, 6, 7), k); w.give(k, c); d = w.group((8, 9, 10, 11), k); ek = (c if same else k["record"])["eks"][0]
        d["eks"][0], d["sigs"][0] = ek, w.H[8].sign(w.H[8].entry(d, 1)["x"], "link", H(purpose(d), ek)); w.spoil(k); w.give(k, d); return w.key()
    return run
def three_gives(n):
    """Gifts go to two records with a corrupt newcomer each, at points 2 and 1, and to the second again with the link key of an honest newcomer of the first at point 1."""
    w = World(n, bad=(3, 5, 8)); k = w.first(); c = w.group((4, 5, 6, 7), k); w.give(k, c); d = w.group((8, 9, 10, 11), k); w.give(k, d)
    w.give(k, dict(d, eks=c["eks"][:1] + d["eks"][1:], sigs=[w.H[8].sign(w.H[8].entry(d, 1)["x"], "link", H(purpose(d), c["eks"][0]))] + d["sigs"][1:])); return w.key()
def gifts_twice(n): w = World(n, bad=(3, 4)); k = w.first(); c = w.group((4, 5, 6, 7), k); [w.take(w.give(k, c), (1,)) for _ in range(3)]; return w.key()
def objectors(n):
    w = World(n); c = w.group((0, 1, 2, 3)); x = w.H[3].entry(c, 4)["x"]; obj = {(4, i): w.H[3].sign(x, "objection", H(c["eks"][3], c["vks"][i - 1])) for i in (1, 2, 3)}
    b = Batch(w, w.task("make", c)).upto("use", objections=obj); w.k = next(iter(b.use(b.last).values())); return w.key()
def copied_spare(spoil):
    """The corrupt member signs the link key of an honest one as its spare key, and objects to each dealer."""
    def run(n):
        w = World(n); c = w.group((0, 1, 2, 3)); x = w.H[3].entry(c, 4)["x"]; obj = {(4, i): w.H[3].sign(x, "objection", H(c["eks"][3], c["vks"][i - 1])) for i in (1, 2, 3)}
        for last in (False, True)[not spoil:]:
            b = Batch(w, w.task("make", c)); h = (b.at[4], c["eks"][0]); b.hellos[4] = h, w.H[3].sign(x, "hello", H(digest(b.t), 4, h)); b.upto("use" if last else "echo", objections=obj)
            last or b.each("voted", b.each("vote"))
        w.k = b.use(b.last, (1, 2, 3))[1]; return w.key()
    return run
def same_draw(n):
    """One host draws the same bytes for two tasks. One batch is disclosed and the other is used."""
    w = World(n); k = w.first(); w.H[0].source, w.H[0].disk["boots"] = "again", 0; w.H[0].start(); w.spoil(k); w.H[0].disk["boots"] = 0; w.H[0].start()
    w.give(k, w.group((4, 5, 6, 7), k), (1, 2, 4)); return w.key()


TABLE = [
    ("label once", "A: a label serves once (master kept, words repeated, two keys of one purpose, each at all four)", [label_two_keys]), ("own bytes", "A: own bytes in a label (label used up ahead by another committee)", [ahead]), ("noted keys", "A: the keys that callers showed", [strangers]), ("noted counts", "A: the counts that callers noted", [short_record]), ("word to join", "A: the caller's word at a start", [unasked]),
    ("caller of point", "A: a key comes from the noted caller", [first_keys]), ("word to take", "A: the caller's word to take (withdrawn move went through)", [withdrawn]),
    ("link keys in proof", "A: signatures on link keys in a proof (a seed with no name erased)", [posed]), ("word to erase", "A: the word for Rule B (master kept, late read, key lost)", [retired(False)]),
    ("purpose noted", "A: that word only for a noted purpose (the same)", [retired(False)]), ("purpose in word", "A: that word counts for its own purpose (the same)", [retired(False, True)]),
    ("old f", "A: the f of the old committee in it (the same)", [retired(True)]), ("purpose formed", "A: the caller hashes the purpose (label used up)", [handed_purpose]),
    ("master in seed", "A: the master seed in a link seed (draws seen)", [plain_run(source="open")]),
    ("purpose in seed", "A: the purpose in a link seed (draw stuck, master kept, late read)", [late(keep=True, source="stuck", to=(0, 1, 2, 4))]),
    ("bytes wiped", "A: wiped bytes (master kept, late read)", [late(keep=True)]), ("one seed", "A: one seed for a label (count)", [many_seeds]), ("store first", "A: a seed is stored before its key leaves (count)", [crashes]),
    ("v never repeats", "A: a draw of a process never repeats", [two_messages(False)]), ("memory only", "A: a process lies in memory only (stored at the lock, loaded at a start)", [two_messages(True)]),
    ("own context, text hashed", "A: context and hash of a link's signature (release on a message that no honest caller approved)", [as_approval]), ("text hashed", "A: the hash with peer and exchange, against a signature on the bare challenge (link taken)", [relayed, spliced]),
    ("exchange in text", "A: the exchange in a link's signature (link taken)", [spliced]), ("peer in text", "A: the peer's key in it (link meant for another)", [passed_on]),
    ("proof of peer", "A: the peer's proof (link taken)", [posing]), ("exchange in proof", "A: the exchange in the peer's proof (link taken)", [between]),
    ("key in proof", "A: the party's identity key in that proof (link in the name of a party on the path)", [renamed(True)]), ("named key", "A: the coordinator takes the link under that key alone (the same)", [renamed(False)]),
    ("fresh part", "A: the coordinator draws its part of the exchange for each opening (the same)", [reopened]),
    ("own output", "A: a host stores its own output only", [planted]), ("one act", "A: test and write in one act (two keys)", [two_names]),
    ("link seed goes", "A: the link seed goes (late read)", [late()]), ("processes end", "A: processes end (late read of memory, of a batch and of an opening under way)", [late("memory"), kept_key(True)]), ("master goes", "A: the master seed goes (late read)", [kept_key(False)]),
    ("nameless goes", "A: a seed with no name goes on a proof (late read)", [left_out]), ("giving up erases", "A: a purpose that is given up (late read)", [abandoned(True)]),
    ("callers noted", "A: words of noted callers (seeds of a newcomer erased, move blocked)", [early_word((8, 9))]), ("more than f", "A: words of more than f callers (the same)", [early_word((3,))]), ("own f", "A: the f of the committee that speaks (the same)", [larger_old]), ("no name", "A: no name under the label (key lost)", [late_word]),
    ("link in batch seed", "B: the link seed in a batch seed (draws seen)", [plain_run(source="open")]), ("link in spare", "B: the link seed in a spare key (draws seen, one fault, two dealers known)", [faulty("open")]), ("member in spare coins", "B: the member in the coins of an answer (one fault, two dealers known)", [faulty("fresh")]),
    ("points after answers", "B: the test of points after answers (false points stored)", [shifted]), ("hellos in sid", "B: the hellos in the name of the batch (two dealers known)", [second_process]),
    ("key in coins", "B: the receiver's key in the coins", [plain_run()]), ("coins from link seed", "B: coins from the link seed (count)", [many_batches]),
    ("sid in mask, name in mask", "B: batch and name of the key in a mask", [spoiled_first]), ("no coins shown", "B: a disclosure shows no coins of links", [spoiled_first]),
    ("batch in gift, view in gift", "B: batch and view in a gift's stream", [three_gives])]
IDLE = [
    ("label once", "a label serves once (master kept, count)", [label_again]), ("own bytes", "own bytes in a label, against repeated words", [label_two_keys]), ("key in seed", "the identity key in a link seed", [plain_run(source="stuck"), late(keep=True, source="stuck", to=(0, 1, 2, 4))]),
    ("purpose in seed", "the purpose in a link seed, where master seeds go", [late(source="stuck", to=(0, 1, 2, 4))]), ("bytes wiped", "wiped bytes, where master seeds go", [late()]),
    ("own context", "the context alone", [as_approval]), ("digest stays", "digests of a store stay on the host", [plain_run(), late()]),
    ("task in batch seed", "the task in a batch seed", [same_draw]), ("sid in mask", "the batch alone in a mask", [spoiled_first]), ("name in mask", "the name of the key alone in a mask", [spoiled_first, copied_parcel]),
    ("ct in mask", "the ciphertext in a mask", [spoiled_first, copied_parcel]), ("dealer in mask", "the dealer in a mask", [copied_parcel]), ("member in mask", "the member in a mask", [copied_parcel, copied_key(False)]),
    ("member in spare coins", "the member in the coins of an answer, with no fault", [objectors, copied_spare(False), copied_spare(True)]), ("batch in gift", "the batch alone in a gift's stream", [three_gives]), ("view in gift", "the view alone in it", [three_gives]),
    ("ct in gift, giver in gift, newcomer in gift", "ciphertext and ends in a gift's stream", [gifts_twice, copied_key(True), copied_key(False), three_gives])]


def honest(keep, fault):
    def run(n):
        w = World(n, bad=(), keep=keep); w.H[1].garble = fault; k = w.first(); shown = len(w.spoil(k)); b = w.signing(k); w.allow(k, "a", range(4)); w.allow(k, "b", range(3)); out = [b.sign("a")]
        out.append(b.sign("b", signed={j: w.H[j - 1].endorse(record=k["record"], point=j, key=k["key"], msg="b")["sig"] for j in (1, 2, 3)}))
        z = Peer(n); d = w.H[0].dial(record=k["record"], point=1, peer=z.vk); good = z.takes(vk=k["record"]["vks"][0], **w.H[0].open(nonce=d["nonce"], **z.answer(**d)))
        w.H[1].garble = False; g = w.give(k, w.group((0, 1, 4, 5), k)); x = g.gifts[2]
        if fault:
            x["gifts"] = {j: (ct, y + 1) for j, (ct, y) in x["gifts"].items()}; x["sums"] = {j: H("gift", y) for j, y in x["gifts"].items()}
            x["sig"] = w.H[1].sign(w.H[1].entry(k["record"], 2)["x"], "given", H(digest(g.t), x["sid"], x["V"], x["sums"]))
        new = w.take(g); [h.proof(**g.proof) for h in w.H[:4]]; [h.start() for h in w.H]; b = w.signing(new, (1, 3, 4)); w.allow(new, "c", (0, 4, 5))
        tags = b.each("ask", msg="c"); tags[1]["tags"] = dict.fromkeys((3, 4), b.each("attest", who=[1], statement=b.h[1].mem[b.at[1]]["said"][-1])[1]["sig"]); out.append(b.use(tags))
        held = {j: w.H[h].entry(new["record"], j)["shares"][0]["value"] for j, h in enumerate((0, 1, 4, 5), 1)}
        same = all(through({i: held[i] for i in two}, 0) == n.zero[k["key"]] for two in itertools.combinations(held, 2))
        print("master seeds %s, %s: %d objections answered, %d seeds shown, releases %s, %d links under a bound of %d, %d refusals" % ("kept" if keep else "go", "one faulty dealer" if fault else "no fault", w.asked, shown, [len(x) for x in out], len(n.links), 8 * n.stored, len(n.refused)))
        return good and same and w.asked == 9 * fault and shown == 4 and [len(x) for x in out] == [4, 4, 3] and not (w.key() or w.over() or n.refused) and not any(h.disk["labels"][1]["seeds"] for h in w.H[:4])
    return run


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    def holder(n): w = World(n); w.first(); w.H[0].entry(w.k["record"], 1)["shares"].clear(); w.H[0].read(); return w.key()
    check("a link seed that is read opens its party's points in a past batch, by design", holder(Links(0)) and not plain_run()(Links(0)))
    check("limit: seeds with no name under a record that nobody gave up stay through Rule B and open the kept gifts", abandoned(False)(Links(0)) and not abandoned(True)(Links(0)))
    check("limit: the seed under a damaged share stays through a move and a word to give up", damaged(Links(0)) and not damaged(Links(0), False))
    check("limit: it stays through Rule B too", damaged_new(Links(0)) and not damaged_new(Links(0), False))
    check("limit: a seed that stores a second key opens its party's share of the first", second_key(Links(0)) and not second_key(Links(0), False))
    controls(check, TABLE, IDLE, [honest(False, False), honest(True, False), honest(False, True), freed], Links)
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
