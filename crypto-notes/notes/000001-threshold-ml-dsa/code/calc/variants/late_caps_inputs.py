"""Caps at birth as messages (proofs/adaptive-late-committees.md, section 4, Tables A and B).

Run: python3 late_caps_inputs.py   (about three minutes)

Operators and places take messages and make the tests of Table A, in key runs that have the shape of those of both Moulins and Graupel.
Real: these tests, their order, the counts, and sharings over a small field. Ideal: the KEM, hashes, streams, the signatures on the words of operators and the first sharing of most sources. A run makes no check on dealt values, a batch is a round of tags and the load of the share, and nothing is signed.
As in FIPS 203 a receiver learns the coins of a ciphertext. A ciphertext to a weak key shows its secret with chance 1 in 4,000, so all that the cap admits (261 and 351 at the two sizes) show it with chance under 0.09. Shares are linear forms, so the rank of the view decides whether the key shows.
The cap is passed if an honest key gets more than 2N - 1 + Nv cells, or a cell more than r ciphertexts (one, on coins from a seed), at lines that do not count as corrupt. Only ciphertexts that leave are counted.
Plays read r and v at the bounds of the design, as the count of Table A does. Honest runs and walks read them at the birth of each key. N is the largest list of a play, and stands for the bound of the design on sizes.
"""
import sys
from itertools import combinations

from _inputs_kit import *

RARE, NEW, RMAX, VMAX, bad = 4000, 128, 9, 8, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def ev(poly, j): return sum((c * j ** k for k, c in enumerate(poly)), Lin(0))
def tag(x): return None if x is None else H(x)


def weight(j, crowd, at=0):
    x = 1
    for k in set(crowd) - {j}:
        x = x * (at - k) * pow(j - k, -1, PRIME) % PRIME
    return x


class World(Net):
    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.made, w.owner, w.weak, w.vk, w.all, w.named, w.size = {}, {}, set(), {}, [], {}, 0
        w.number = w.greatest = False      # what stands in the place of a dropped rule

    def kept(w, rule):
        w.met.add(rule)
        return rule not in w.drop

    def lucky(w, ek, ct): return ek in w.weak and int.from_bytes(ct[:4], "big") % RARE == 0

    def encaps(w, ek, coins):
        ct, ss = super().encaps(ek, coins)
        if ek in w.sks:
            w.rule((w.sks[ek], ct), coins)
        if w.lucky(ek, ct):
            w.rule((ct,), ss)
        return ct, ss

    def said(w, new, source, side, line):
        """The string of a confirmation."""
        return ("confirm",) + tuple(x if w.kept(rule) else None for rule, x in (("names the new description", tag(new)), ("names the source", tag(source)), ("names the side", side == "old"), ("names the line", line)))

    def among(w, words, o, m):
        """True if the words hold a valid one of this operator on m."""
        return o in w.vk and (o, w.sign(w.sks[w.vk[o]], *m)) in words

    def note(w, sender, cell, d, j, ek, ct):
        """The judge counts a ciphertext of an honest sender toward a line that is own or pending."""
        p = w.owner.get(ek)
        if p and not sender.corrupt and not p.corrupt and w.named[H(d)][j - 1] == p.op.name and (not p.accepted or H(d) in p.accepted):
            w.made.setdefault(ek, {}).setdefault((sender.ek,) + cell, set()).add(ct)

    def most(w, p): return len(w.made.get(p.ek, ())), max(map(len, w.made.get(p.ek, {0: ()}).values()))
    def cells(w, birth=False): return any(w.most(p)[0] > 2 * w.size - 1 + w.size * (p.v if birth else VMAX) for p in w.owner.values())
    def slots(w, birth=False): return any(w.most(p)[1] > (1 if p.form == "derived" else p.r if birth else RMAX) for p in w.owner.values())
    def falls(w): return 0 < len(w.keyvars) == w.fixes()


class Operator(Party):
    def __init__(s, w, corrupt=False):
        super().__init__(w, "op%d" % len(w.vk), corrupt)
        s.sk, w.vk[s.name] = w.pair("sig")
        s.births, s.places, s.named, s.seed = {}, {}, {}, s.fresh(64)      # seed: a lasting secret of its machine, which no rule reads
        s.own, s.source, s.targets, s.count, s.open, s.forms = {}, {}, {}, {}, {}, {}
        s.life, s.seen, s.n, s.decided, s.intent, s.hold = w.rng.bytes(8), set(), 0, set(), None, False      # life and seen belong to its machine
        w.all.append(s)

    @step("r", "v")
    def caps(s, r, v):
        s.need(range_of_the_caps=1 <= r <= RMAX and 1 <= v <= VMAX)
        return True

    def birth(s, r, v, form="fresh"):
        if not s.caps(r=r, v=v):
            return None
        p = Place(s, r, v, form=form)
        s.births[p.ek], s.places[p.ek], s.forms[p.ek] = (r, v), p, form
        return p

    def decide(s, new, source, side, line): s.decided.add((H(new), tag(source), side, line))      # the own decision on a confirmation, which comes in no message
    def intend(s, ek, new, source, side): s.intent = ek, H(new), tag(source), side      # the own decision on one request for an approval

    def reboot(s):
        s.life, s.seen = s.net.rng.bytes(8), set()
        for p in s.places.values():
            p.approvals, p.runs = [], {}
        if not s.keeps("ledger kept"):
            s.own, s.source, s.targets, s.count = {}, {}, {}, {}

    def read(s):
        """A read of the machine."""
        s.net.tell(s.seed)
        [p.read() for p in s.places.values()]

    @step("desc", "ops")
    def told(s, desc, ops): s.named.setdefault(H(desc), tuple(ops))      # a map from a message, which is read only if the rule on the map is dropped

    def ops(s, d): return d["ops"] if s.corrupt or s.keeps("map in the description") else s.named.get(H(d), d["ops"])

    def on(s, words, new, source, side, j):
        """True if the words hold one for this side and line."""
        m, named = s.net.said(new, source, side, j), s.ops(source if side == "old" else new)[j - 1]
        return any(s.net.among(words, o, m) for o in ([named] if s.keeps("named operator") else sorted({o for o, _ in words})))

    @step("new", "source", "side", "line", "words")
    def confirm(s, new, source, side, line, words):
        d = source if side == "old" else new
        if not 1 <= line <= len(d["lines"]) or s.ops(d)[line - 1] != s.name or (side == "kg") != (source is None):
            raise Refused("form")
        ek, r, v = d["lines"][line - 1]
        s.need(own_decision=(H(new), tag(source), side, line) in s.decided, own_keys=ek in s.births, caps_of_the_birth=s.births.get(ek, (r, v)) == (r, v), form_of_the_birth=s.forms.get(ek, new["coins"]) == new["coins"], one_description=s.own.get(ek, H(d)) == H(d))
        if side == "old":
            words = set(words)
            s.need(new_words_first=all(s.on(words, new, source, "new", j) for j in range(1, len(new["lines"]) + 1)))
            s.need(at_most_v=len(s.targets.get(ek, set()) | {H(new)}) <= v)
            s.targets.setdefault(ek, set()).add(H(new))
        else:
            s.need(one_source=s.source.get(ek, tag(source)) == tag(source))
            s.source.setdefault(ek, tag(source))
        s.own.setdefault(ek, H(d))
        if ek in s.places:
            s.places[ek].accepted.add(H(d))
        return s.name, s.net.sign(s.sk, *s.net.said(new, source, side, line))

    @step("ek", "new", "source", "side", "words")
    def approve(s, ek, new, source, side, words):
        w, d, intent, s.intent = s.net, source if side == "old" else new, s.intent, None
        if ek not in s.places or (side == "kg") != (source is None) or ek not in [x[0] for x in d["lines"]]:
            raise Refused("form")
        words = set(words)
        s.need(own_description_at_an_approval=s.own.get(ek) == H(d), own_decision_at_an_approval=intent == (ek, H(new), tag(source), side))
        s.need(all_new_lines=all(s.on(words, new, source, "new", j) for j in range(1, len(new["lines"]) + 1)))
        to = [x for x in new["lines"] + (source["lines"] if side == "new" and not s.keeps("least r at new lines only") else []) if x[0] != ek]
        cap = min((x[1] for x in to), default=0) if s.keeps("least r") else max(x[1] for x in to) if w.greatest else s.births[ek][0]
        at = (ek, H(new), side) + (() if s.keeps("count by description") else (H(words),))
        s.need(count=s.count.get(at, 0) < cap)
        sure = [j for j, x in enumerate(source["lines"], 1) if s.on(words, new, source, "old", j) and (s.count.get(at, 0) < x[1] or not s.keeps("r of an old line"))] if side == "new" else []
        s.need(T_old_lines=side != "new" or len(sure) >= source["T"])
        if s.keeps("failed runs count"):
            s.count[at] = s.count.get(at, 0) + 1
        else:
            s.open[ek] = at
        s.n += 1
        m = dict(new=new, source=source, side=side, sure=sure)
        s.word = dict(m, by=(w.sign(s.sk, "approval", s.life, s.n, ek, m), s.life, s.n, ek))      # the network may hold this word back, or deliver it again or elsewhere
        return s.hold or s.places[ek].approval(**s.word)

    def ended(s, ek):
        if at := s.open.pop(ek, None):
            s.count[at] = s.count.get(at, 0) + 1


class Place(Party):
    def __init__(s, op, r, v, stands=None, poses=None, form="fresh"):
        super().__init__(op.net, "place", op.corrupt)
        s.op, s.r, s.v, s.accepted, s.approvals, s.runs, s.share, s.pairs, s.desc, s.rids = op, r, v, set(), [], {}, None, {}, None, {}
        s.form, s.live, s.major = form, True, False
        s.dk, s.ek = (None, stands) if stands else s.net.pair("kem")      # stands: the adversary answers for a key whose secret it lacks
        s.line = poses or s.ek      # poses: a cheater with a key of its own takes the line of another key
        s.seed = s.fresh(64) if s.corrupt or s.keeps("seed at birth") else op.seed
        if s.corrupt:
            s.net.tell(s.dk)
        if not stands:
            s.net.owner[s.ek] = s

    def read(s):
        s.net.tell(s.dk, s.seed, *s.pairs.values())
        s.net.show(s.share)

    def erase(s):
        s.dk, s.share, s.pairs, s.approvals, s.runs, s.live = None, None, {}, [], {}, False
        if s.keeps("seed erased"):
            s.seed = bytes(64)      # a wipe leaves zeros

    @step("by", "new", "source", "side", "sure")
    def approval(s, by, new, source, side, sure):
        sig, life, n, ek = by
        s.need(sender=lambda: s.net.valid(s.net.vk[s.op.name], sig, "approval", life, n, ek, dict(new=new, source=source, side=side, sure=sure)), start=life == s.op.life, a_word_counts_once=(life, n) not in s.op.seen, place_of_the_word=ek == s.ek, live_place=s.live)
        s.op.seen.add((life, n))
        keys, derived = [x[0] for x in new["lines"] + (source["lines"] if source else [])], new["coins"] == "derived"
        s.need(no_key_twice=len(set(keys)) == len(keys), opens_no_coins=not (derived and new["opens"] == "coins"), opens_no_pair_key=not (derived and new["opens"] == "pairs"))
        s.approvals.append(dict(new=new, source=source, side=side, sure=sure, spent=False))
        return True

    @step("new", "source", "side", "S", "run", "keys?")
    def begin(s, new, source, side, S, run, keys=None):
        a = next((a for a in s.approvals if (H(a["new"]), tag(a["source"]), a["side"]) == (new, source, side) and not (a["spent"] and s.keeps("one run"))), None)
        if a is None:
            raise Refused("one run")
        K, D = a["new"], a["source"]
        own = 1 + [x[0] for x in (D if side == "old" else K)["lines"]].index(s.line)
        if run in s.runs or D and (len(set(S)) < D["T"] or not set(S) <= set(range(1, len(D["lines"]) + 1))) or side == "old" and (own not in S or s.share is None or s.desc != source) or side != "old" and s.share is not None:
            raise Refused("form")
        s.need(rising=rising(S), confirmed_set=side != "new" or set(S) <= set(a["sure"]))
        a["spent"], up = True, NEW if D else 0
        num = own if side == "old" else up + own
        to = [(up + j, K, j) for j in range(1, len(K["lines"]) + 1) if up + j != num] + ([(j, D, j) for j in S] if side == "new" else [])
        keys = {} if s.keeps("keys from the descriptions") else keys or {}
        s.runs[run] = dict(K=K, D=D, side=side, S=S, num=num, to=[(n, d, j, keys.get(n, d["lines"][j - 1][0])) for n, d, j in to], nonce=s.fresh(), task=H(new, source, S), at=1, sent=None)
        return s.runs[run]["nonce"]

    def state(s, run, at):
        if run not in s.runs or s.runs[run]["at"] != at:
            raise Refused("order")
        return s.runs[run]

    @step("run")
    def first(s, run):
        x = s.state(run, 1)
        if x["sent"] is None or not s.keeps("once"):
            x["coins"], x["out"], x["sent"] = {}, {}, {}
            for n, d, j, ek in x["to"]:
                if n in x["sent"] and s.keeps("one for each line"):
                    continue
                s.net.show(x["sent"].get(n))      # with the rule dropped, the first ciphertext leaves too
                if x["K"]["coins"] == "derived" and not s.corrupt:
                    c = s.net.F(s.seed, "coins", H(x["K"]) if s.keeps("coins read the description") else None, ek if s.keeps("coins read the key") else n if s.net.number else None)
                else:
                    c = s.fresh()
                x["coins"][n], (x["sent"][n], x["out"][n]) = c, s.net.encaps(ek, c)
                s.net.note(s, (H(x["K"]), x["side"]), d, j, ek, x["sent"][n])
        return x["sent"]

    @step("run", "nonces", "cts")
    def join(s, run, nonces, cts):
        x, w = s.state(run, 1), s.net
        if x["sent"] is None or cts.keys() != x["sent"].keys():
            raise Refused("form")
        s.need(own_nonce=nonces.get(x["num"]) == x["nonce"])
        x["at"], x["pair"], x["rk"], x["tk"], rid = 2, {}, {}, {}, H(x["task"], nonces)
        for n, ct in cts.items():
            ss = w.decaps(s.dk, ct) if s.dk else w.kem.get((s.ek, ct)) if w.kem.get((s.ek, ct)) in w.close() else s.fresh()
            lo, hi = sorted(((x["num"], x["out"][n], x["sent"][n]), (n, ss, ct)))
            x["pair"][n] = H("pair", lo, hi, x["task"])
            w.rule((lo[1], hi[1]), x["pair"][n])
            x["rk"][n] = w.F(x["pair"][n], "run", rid)
            x["tk"][n] = H("tag", lo, hi, rid) if w.kept("tags under a key of their own") else x["rk"][n]      # what one end opens does not give this key
            w.rule((lo[1], hi[1]), x["tk"][n])
        return True

    @step("run")
    def tags(s, run):
        """The tags on which the others deal or store."""
        x = s.state(run, 2)
        x["at"] = 3
        return {n: s.net.F(k, "joined", x["num"]) for n, k in x["tk"].items()}

    @step("run")
    def disclose(s, run):
        """A form may open coins, pairwise keys or run keys in place of the tags, so before anything is dealt. The run ends."""
        x = s.runs.get(run)
        if x is None or x["at"] < 2 or x["K"]["opens"] is None:
            raise Refused("form")
        s.need(opens_nothing_after_the_tags=x["at"] == 2)
        del s.runs[run]
        return x[{"coins": "coins", "pairs": "pair", "runs": "rk"}[x["K"]["opens"]]]

    @step("run", "tags")
    def deal(s, run, tags):
        x, w = s.state(run, 3), s.net
        if x["side"] == "new":
            raise Refused("form")
        s.need(tags_at_a_dealer=all(tags.get(n) == w.F(k, "joined", n) for n, k in x["tk"].items()))
        const = s.share * weight(x["num"], x["S"]) if x["D"] else Lin(5) if s.corrupt else w.secret(1)[0]
        poly, up = [const] + list(w.stream(s.fresh(), x["K"]["f"], "poly")), NEW if x["D"] else 0
        x["at"], x["mine"] = 4, ev(poly, x["num"])
        w.dealt = getattr(w, "dealt", []) + [const]
        if x["D"]:
            del s.runs[run]
        return {n: ev(poly, n - up) + w.stream(k, 1, "pad", x["num"])[0] for n, k in x["rk"].items()}

    @step("run", "parts", "tags?")
    def store(s, run, parts, tags={}):
        """A new place reads the tags here. In a key generation they were read at the deal."""
        x, w = s.state(run, 3 if run in s.runs and s.runs[run]["D"] else 4), s.net
        if set(parts) != (set(x["S"]) if x["D"] else set(x["rk"])):
            raise Refused("form")
        s.need(tags_at_a_new_place=not x["D"] or all(tags.get(n) == w.F(k, "joined", n) for n, k in x["tk"].items()))
        up = NEW if x["D"] else 0
        s.share = sum((y - w.stream(x["rk"][n], 1, "pad", n)[0] for n, y in parts.items()), x.get("mine", Lin(0)))
        s.pairs, s.desc, s.at = {n - up: k for n, k in x["pair"].items() if n > up}, H(x["K"]), x["num"] - up
        s.major = x["K"]["T"] > 2 * x["K"]["f"]
        del s.runs[run]
        s.op.ended(s.ek)
        if s.corrupt:
            s.read()
        return True

    @step("rid")
    def lock(s, rid):
        """A batch of majority Moulin in two steps. First the tags of its commit point, under stored pairwise keys."""
        if s.share is None or not s.major or rid in s.rids:
            raise Refused("form")
        s.rids[rid] = "locked"
        return {j: s.net.F(k, "committed", rid, s.at) for j, k in s.pairs.items()}

    @step("rid", "tags")
    def load(s, rid, tags):
        """Then, on the tags of all partners, the share under masks that follow from these keys."""
        if s.rids.get(rid) != "locked" or any(tags.get(j) != s.net.F(k, "committed", rid, j) for j, k in s.pairs.items()):
            raise Refused("batch")
        s.rids[rid] = "loaded"
        return sum((s.net.stream(s.net.F(k, "batch", rid), 1, s.at)[0] for k in s.pairs.values()), s.share)


class Com:
    """A named list. C: foreign lines. put: a place for a line. under: an operator for a line. shows: other caps at a line."""

    def __init__(c, w, size, C=(), r=2, v=2, coins="fresh", opens=None, put={}, under={}, shows={}):
        N, T, f = size
        assert len(C) <= f
        c.w, c.all, w.size = w, list(range(1, N + 1)), max(w.size, N)
        c.p = {j: put.get(j) or (under.get(j) or Operator(w, j in C)).birth(r, v, coins) for j in c.all}
        c.op = {j: under.get(j) or c.p[j].op for j in c.all}
        c.desc = dict(T=T, f=f, coins=coins, opens=opens, label=w.rng.bytes(8), ops=tuple(c.op[j].name for j in c.all), lines=[(c.p[j].ek,) + shows.get(j, (c.p[j].r, c.p[j].v)) for j in c.all])
        w.named[H(c.desc)] = c.desc["ops"]      # for the judge

    def holds(c, true=True):
        """An ideal first sharing, of the key or of another one, after each operator has confirmed the list."""
        w = c.w
        words(c)
        c.key = w.secret(1)[0] if true else w.stream(w.rng.bytes(32), 1)[0]
        poly = [c.key] + list(w.stream(w.rng.bytes(32), c.desc["f"], "first"))
        for j, p in c.p.items():
            p.share, p.desc, p.at = ev(poly, j), H(c.desc), j
            p.read() if p.corrupt else None
        return c

    def true(c, key): return all(sum((c.p[j].share * weight(j, S) for j in S), Lin(0)) == key for S in (c.all[:c.desc["f"] + 1], c.all[-c.desc["f"] - 1:]))


ALL = ("kg", "new", "old")


def words(K, A=None, new=None, old=None, more=(), own=ALL):
    """Requests for confirmations. On the sides in own they are decisions of the operators, and on the others they come from outside."""
    src = A and A.desc

    def say(x, side, j, said):
        x.op[j].decide(K.desc, src, side, j) if side in own else None
        return x.op[j].confirm(new=K.desc, source=src, side=side, line=j, words=said)

    out = [x for j in (K.all if new is None else new) for x in [say(K, "new" if A else "kg", j, [])] if x]
    out += [say(A, "old", j, out + list(more)) for j in ((A.all if old is None else old) if A else [])]
    return [x for x in out if x]


def ask(p, K, A, side, said, own=ALL):
    """One request for an approval, with own as above."""
    p.op.intend(p.ek, K.desc, A and A.desc, side) if side in own else None
    return p.op.approve(ek=p.ek, new=K.desc, source=A and A.desc, side=side, words=said)


def fire(p, K, A, side, said, S=None, approve=True, again=1):
    """One approval, one start and the first message of a place."""
    w, run = K.w, K.w.rng.bytes(8)
    if (not approve or ask(p, K, A, side, said)) and p.begin(new=H(K.desc), source=tag(A and A.desc), side=side, S=S or (A.all if A else []), run=run):
        return run, [w.show(p.first(run=run)) for _ in range(again)][-1]


def run(K, A, said, S=None, until="store", nonces=None, keys=None, who=None, started={}, own=ALL, mute=()):
    """A whole key run. until: 'disclose' ends it by a disclosure, and 'dealt' asks for one after the deal. mute: places that send nothing. It gives the list of nonces, or whether all stored."""
    w, S, name = K.w, S or (A.all if A else []), K.w.rng.bytes(8)
    who = who or ({NEW + j: K.p[j] for j in K.all} | {j: A.p[j] for j in S} if A else dict(K.p))
    who = {n: p for n, p in who.items() if n not in mute}
    side = lambda n: "kg" if not A else "new" if n > NEW else "old"
    names, drawn, cts = {}, {}, {}
    for n, p in who.items():
        if n in started:
            names[n], cts[n] = started[n]
            drawn[n] = p.runs[names[n]]["nonce"]
            continue
        p.approval(by=(None,) * 4, new=K.desc, source=A and A.desc, side=side(n), sure=S) if p.corrupt else ask(p, K, A, side(n), said, own=own)
        names[n] = name
        drawn[n] = w.show(p.begin(new=H(K.desc), source=tag(A and A.desc), side=side(n), S=S, run=name, **(dict(keys=keys) if keys else {})))
        if drawn[n] is None:
            return False
        cts[n] = w.show(p.first(run=name))
    if not all([p.join(run=names[n], nonces=nonces or drawn, cts={m: cts[m][n] for m in cts[n] if m in cts}) for n, p in who.items()]):
        return False
    if until == "disclose":
        [w.show(p.disclose(run=names[n])) for n, p in who.items()]
        return drawn
    tags = {n: w.show(p.tags(run=names[n])) for n, p in who.items()}
    parts = {n: w.show(p.deal(run=names[n], tags={m: tags[m][n] for m in tags[n]})) for n, p in who.items() if side(n) != "new"}
    if until == "dealt":
        [w.show(p.disclose(run=names[n])) for n, p in who.items()]
        return drawn
    return None not in parts.values() and all([p.store(run=names[n], parts={m: y[n] for m, y in parts.items() if m != n}, tags={m: tags[m][n] for m in tags[n]}) for n, p in who.items() if side(n) != "old"])


def batch(K, tags=None):
    """A batch of a committee. The network hands on the tags, or others in their place. It gives whether all loaded."""
    sent = {j: K.w.show(p.lock(rid=b"r")) or {} for j, p in K.p.items()}
    return all([K.w.show(p.load(rid=b"r", tags=tags[j] if tags else {m: sent[m].get(j) for m in K.all if m != j})) is not None for j, p in K.p.items()])


SIZES, MAJORITY, TOP = ((3, 2, 1), (4, 3, 1)), ((3, 3, 1), (4, 3, 1)), dict(r=RMAX, v=VMAX)      # sizes are N, T, f; plays with a batch take T > 2f


def both(play, *a, sizes=SIZES): return [lambda w, size=size: play(w, size, *a) for size in sizes]
def rounds(size): return (2 * size[0] - 1 + size[0] * VMAX) // (size[0] - 1) + 2


def lists(w, size, how):
    """One honest key u stands in many lists of key generation."""
    O, X = Operator(w), Operator(w, True)
    u = O.birth(RMAX, VMAX)
    for _ in range(rounds(size)):
        K = Com(w, size, **TOP, put={1: u}, under={2: O} if how == "line" else {})
        said = words(K, new=None if how in ("confirm", "reboot") else K.all[1:])
        said += [(X.name, w.sign(X.sk, *w.said(K.desc, None, "new", 1)))] if how == "stranger" else []
        [fire(K.p[j], K, None, "kg", said) for j in K.all[1:]]
        O.reboot() if how == "reboot" else None
    return w.cells()


def weak(w, size, how):
    """The forgery of section 4: a weak key, one honest line and T - 1 foreign ones, with f = T - 1. The holder of the weak key is never told. Only a secret that shows beyond the cap is used."""
    (N, T, _), sent = size, 0
    O, X = Operator(w), Operator(w, True)
    u = O.birth(RMAX, VMAX)
    w.weak.add(u.ek)
    while sent < 10 * RARE:
        K = Com(w, (T + 1, T, T - 1), C=range(3, T + 2), **TOP, put={1: u}, under={1: Operator(w)} if how == "copy" else {})      # copy: under another honest operator
        if how == "map":      # the operator of the sender hears a map with a cheater at the line of u
            K.op[2].told(desc=K.desc, ops=(X.name,) + K.desc["ops"][1:])
        said = words(K, new=None if how == "copy" else K.all[1:]) + ([(X.name, w.sign(X.sk, *w.said(K.desc, None, "new", 1)))] if how in ("stranger", "map") else [])
        for _ in range(RMAX):
            got = fire(K.p[2], K, None, "kg", said)
            if not got:
                return False
            sent += 1
            if sent > (2 * N - 1 + N * VMAX) * RMAX and w.lucky(u.ek, got[1][1]):
                return run(K, None, said, who={**K.p, 1: Place(X, 2, 2, stands=u.ek)}, started={2: got}) and K.p[2].share is not None and w.falls()


def wide(w, size, how):
    """The old places of one list meet the new places of many targets."""
    (N, T, _), big, kept = size, VMAX + 4, []
    if how == "range" and not Operator(w).birth(RMAX, big):
        return False
    A = Com(w, size, C={N} if how == "set" else (), r=RMAX, v=big if how == "range" else VMAX, shows=dict.fromkeys(range(1, N + 1), (RMAX, big)) if how == "caps" else {}).holds()
    for k in range((N - 1) * VMAX // (T - 1) if how == "set" else big):
        B = Com(w, size, **TOP, under=A.op if how == "side" else {})      # side: each operator holds the same line in both lists
        old = [] if how == "side" or how == "word" and k else None
        if how == "set":      # a cheater and T - 1 honest lines in turn confirm each target, and the task names all lines
            old = sorted((k * (T - 1) + i) % (N - 1) + 1 for i in range(T - 1)) + [N]
        said = words(B, A, old=old)
        kept = kept or said
        [fire(p, B, A, "new", said + kept) or how == "set" and fire(p, B, A, "new", said, S=old, approve=False) for p in B.p.values()]
        [o.reboot() for o in A.op.values()] if how == "reboot" else None
    return w.cells()


def sources(w, size, how):
    """A new place meets the old places of many sources."""
    B, kept = Com(w, size, **TOP), []
    for k in range(VMAX + 4):
        A = Com(w, size, **TOP).holds(False)
        said = words(B, A, new=[] if how == "word" and k else None, more=kept)
        kept = kept or said
        [fire(p, B, A, "old", said + kept) for p in A.p.values()]
    return w.cells()


def many(w, size, how):
    """One sender makes more than r ciphertexts to one key in one cell."""
    big, w.greatest = RMAX + 3, how == "greatest"
    u = Operator(w).birth(big if how == "range" else 2 if how == "own" else RMAX, VMAX)
    if not u:
        return False
    shows = dict.fromkeys(range(1, size[0] + 1) if how == "caps" else [3] if w.greatest else [], (big, VMAX))      # greatest: a cheater prints a large r
    K = Com(w, size, C={3} if w.greatest else (), r=big if how == "range" else RMAX, v=VMAX, put={1: u, 3: u} if how == "twice" else {1: u}, shows=shows)
    said, h = words(K), K.p[2]
    for k in range(big):
        fire(h, K, None, "kg", said, approve=how != "spent" or not k, again=2 if how == "again" else 1)
        (h.op.reboot(), words(K)) if how == "reboot" else None
    return w.slots()


def varied(w, size):
    """A new place asks with each set of T or more words of old lines."""
    (N, T, _), A, B = size, Com(w, size, **TOP).holds(), Com(w, size, **TOP)
    said = words(B, A)
    for S in (list(S) for k in range(T, N + 1) for S in combinations(A.all, k)):
        [fire(B.p[1], B, A, "new", said[:N] + [said[N + j - 1] for j in S], S=S) for _ in range(RMAX)]
    return w.slots()


def again(w, size, how):
    """The word of an operator comes from the network, comes again, comes after a start, or reaches another place of the machine."""
    O = Operator(w)
    K = Com(w, size, **TOP, under={2: O, 3: O})
    said, h = words(K), K.p[2]
    O.hold = True
    for k in range(2 * RMAX + 2):
        if how == "sender" and k:      # the value of this start stands in the first word
            word = dict(word, by=(w.rng.bytes(32), word["by"][1], 100 + k, h.ek))
        elif how == "place" or not k:
            if not ask(K.p[2 + k % 2] if how == "place" else h, K, None, "kg", said):
                continue
            word = O.word
        h.approval(**word)
        fire(h, K, None, "kg", said, approve=False)
        O.reboot() if how == "start" else None
    return w.slots()


def repeated(w, size):
    """The set of old places names line 1 twice."""
    A, B = Com(w, size, **TOP).holds(), Com(w, size, **TOP)
    said = words(B, A)
    [fire(B.p[1], B, A, "new", said, S=[1] + A.all) or fire(B.p[1], B, A, "new", said, approve=False) for _ in range(RMAX + 3)]
    return w.slots()


def small(w, size, how):
    """An honest old line has a smaller r than the other new lines print. honest: these are honest. cheats: the new list is T of T, and its other T - 1 lines cheat."""
    T = size[1]
    if how == "honest":
        A, B = Com(w, size, **TOP, put={1: Operator(w).birth(2, 2)}).holds(), Com(w, size, **TOP)
    else:
        A, B = Com(w, size, **TOP).holds(), Com(w, (T, T, T - 1), C=range(2, T + 1), **TOP, shows=dict.fromkeys(range(2, T + 1), (RMAX + 3, VMAX)))
    said = words(B, A)
    [fire(B.p[1], B, A, "new", said) for _ in range(RMAX + 3)]
    return w.slots()


def mixed(w, size):
    """A list that was born for coins from a seed is moved to one that names fresh coins."""
    A, B = Com(w, size, coins="derived").holds(), Com(w, size)
    said = words(B, A)
    [fire(p, B, A, "new", said) for _ in range(2) for p in B.p.values()]
    return w.slots()


def frozen(w, size, how):
    """No move of the key ends, although T honest old places and all places of four new lists are willing, and each message of the last run toward each list is delivered."""
    N, T, _ = size
    A, S, X = Com(w, size, C={N}, r=4, v=3, shows={N: (1, 3)} if how == "r" else {}), list(range(1, T + 1)), Operator(w, True)
    w.dealt = []
    assert run(A, None, words(A))
    key, early, own = sum(w.dealt, Lin(0)), [], ()
    if how == "targets":      # the old operators decide on three lists, and the new operators of these lists never do
        early, own = [Com(w, size, r=4) for _ in range(3)], ("old",)
    if how == "spend":      # requests from outside on three lists with one cheater each
        early = [Com(w, size, C={1}, r=4) for _ in range(3)]
    [words(K, A, own=own) for K in early]
    for _ in range(4):
        B = Com(w, size, r=4)
        if how == "none":      # the new operators have decided on the move, and a request from outside on the source none comes first
            [B.op[j].decide(B.desc, A.desc, "new", j) for j in B.all]
            words(B, new=[1], own=())
        said = words(B, A)
        if how == "r":      # the cheater printed r = 1, and one new machine restarts once
            ask(B.p[1], B, A, "new", said), B.op[1].reboot()
        if how == "few":      # one new operator asks r times before the words of the old lines have come, and nothing is held back
            [ask(B.p[1], B, A, "new", said[:N]) for _ in range(4)]
        if how == "listed":      # one new operator asks r times on the words of T - 1 honest old lines and of the cheater, who is silent in the run
            [ask(B.p[1], B, A, "new", words(B, A, old=S[:-1] + [N])) for _ in range(4)]
            assert not run(B, A, said, S[:-1] + [N], mute={N})
        if how in ("outside", "held"):      # r requests with all words, from outside or by the operator, whose approvals the network holds back
            B.op[1].hold = True
            [ask(B.p[1], B, A, "new", said, own=ALL if how == "held" else ()) for _ in range(4)]
            B.op[1].hold = False
        if how == "taken":      # one new operator decides on a key generation of a list that shows its key under the name of a cheater, and the place stores there
            K = Com(w, size, put={1: B.p[1]}, under={1: X})
            run(K, None, words(K))
        if run(B, A, said, S) and B.true(key):
            return False
    own, mute = (ALL, {NEW + 1}) if how == "spend" else (own, ())      # a move to each early list is tried too; on a list with a cheater all honest operators now decide, and the cheater is silent
    return not any(run(K, A, words(K, A, own=own), S, own=own, mute=mute) and K.true(key) for K in early)


def dead(w, size):
    """Coins from a seed. After a move one new place is erased, and its operator approves the same run again."""
    A, B = Com(w, size, coins="derived").holds(), Com(w, size, coins="derived")
    said = words(B, A)
    assert run(B, A, said) and B.true(A.key)
    B.p[2].erase()
    fire(B.p[2], B, A, "new", said)
    return w.slots()


def brought(w, size):
    """The task brings keys of the cheaters for all new lines."""
    A, B, X = Com(w, size).holds(), Com(w, size), Operator(w, True)
    x = {NEW + j: Place(X, 2, 2, poses=B.p[j].ek) for j in B.all}
    run(B, A, words(B, A), keys={n: p.ek for n, p in x.items()}, who=x | A.p)
    return w.falls()


def late(w, size, how):
    """Coins from a seed. The key moves among the same machines and then away. All old places are erased, and their machines are read."""
    A = Com(w, size, coins="derived").holds()
    B = Com(w, size, coins="derived", under=A.op)
    D = Com(w, size, coins="derived")
    assert run(B, A, words(B, A)) and run(D, B, words(D, B)) and D.true(A.key)
    [p.erase() for K in (A, B) for p in K.p.values()]
    [o.read() for o in A.op.values()]
    return w.falls()


def same(w, size, number):
    """One cheater on each side of a resharing takes the coins out of the ciphertexts that it gets."""
    w.number = number
    A, B = Com(w, size, C={1}, coins="derived").holds(), Com(w, size, C={1}, coins="derived")
    assert run(B, A, words(B, A))
    return w.falls()


def numbers(w, size):
    """Coins on the number of the receiver alone. Cheaters in later targets open the pairwise keys of B, and a batch shows the key."""
    w.number = True
    A, B = Com(w, size, coins="derived").holds(), Com(w, size, v=size[0], coins="derived")
    assert run(B, A, words(B, A))
    for j in B.all:
        D = Com(w, size, C={j}, coins="derived")
        said = words(D, B)
        [fire(p, D, B, "old", said) for p in B.p.values()]
    assert batch(B)
    return w.falls()


def opened(w, size, what, coins="derived", kg=False):
    """A first run ends by a disclosure, and a retry moves or makes the key. Nobody is corrupt."""
    A, B = None if kg else Com(w, size, coins=coins).holds(), Com(w, size, coins=coins, opens=what)
    said = words(B, A)
    nonces = run(B, A, said, until="disclose")
    return bool(nonces) and run(B, A, said, nonces=nonces if what == "runs" else None) and w.falls()


def tardy(w, size, coins, kg):
    """In a form that opens run keys, the places are asked for them after the deal. Nobody is corrupt."""
    A, B = None if kg else Com(w, size, coins=coins).holds(), Com(w, size, coins=coins, opens="runs")
    return bool(run(B, A, words(B, A), until="dealt")) and w.falls()


def forged(w, size, coins, opens):
    """f + 1 new places open in place of their tags, and the network forms these tags from what they opened. Nobody is corrupt."""
    A, B = Com(w, size, coins=coins).holds(), Com(w, size, coins=coins, opens=opens)
    said, who, drawn, cts = words(B, A), {NEW + j: B.p[j] for j in B.all} | A.p, {}, {}
    for n, p in who.items():
        ask(p, B, A, "new" if n > NEW else "old", said)
        drawn[n] = w.show(p.begin(new=H(B.desc), source=H(A.desc), side="new" if n > NEW else "old", S=A.all, run=b"r"))
        cts[n] = w.show(p.first(run=b"r"))
    [p.join(run=b"r", nonces=drawn, cts={m: cts[m][n] for m in cts[n]}) for n, p in who.items()]
    got, rid = {n: w.show(who[n].disclose(run=b"r")) for n in list(who)[:size[2] + 1]}, H(H(H(B.desc), H(A.desc), A.all), drawn)
    tags = {n: {m: w.F(k if opens == "runs" else w.F(k, "run", rid), "joined", n) for m, k in got[n].items()} if n in got else w.show(p.tags(run=b"r")) for n, p in who.items()}
    [w.show(p.deal(run=b"r", tags={m: tags[m][j] for m in tags[j]})) for j, p in A.p.items()]
    return w.falls()


def crossed(w, size):
    """The new places stand in two runs, and the network crosses their ciphertexts. They open their pairwise keys in the first run and store these keys in the second. In a batch the network forms the tags from the opened keys. Nobody is corrupt."""
    A, B = Com(w, size).holds(), Com(w, size, opens="pairs")
    said, new, drawn, cts, got = words(B, A), {NEW + j: B.p[j] for j in B.all}, {}, {}, {}
    for name, who in ((b"P", new), (b"Q", new | A.p)):
        for n, p in who.items():
            ask(p, B, A, "new" if n > NEW else "old", said)
            drawn[name, n] = w.show(p.begin(new=H(B.desc), source=H(A.desc), side="new" if n > NEW else "old", S=A.all, run=name))
            cts[name, n] = w.show(p.first(run=name))
    nonces = lambda name: {n: x for (a, n), x in drawn.items() if a == name}
    for n, p in (new | A.p).items():
        p.join(run=b"Q", nonces=nonces(b"Q"), cts={m: cts[b"P" if min(m, n) > NEW else b"Q", m][n] for m in cts[b"Q", n]})
    for n, p in new.items():
        p.join(run=b"P", nonces=nonces(b"P"), cts={m: cts[b"Q", m][n] for m in cts[b"P", n]})
        got[n] = w.show(p.disclose(run=b"P"))
    tags = {n: w.show(p.tags(run=b"Q")) for n, p in (new | A.p).items()}
    parts = {j: w.show(p.deal(run=b"Q", tags={m: tags[m][j] for m in tags[j]})) for j, p in A.p.items()}
    [p.store(run=b"Q", parts={j: y[n] for j, y in parts.items()}, tags={m: tags[m][n] for m in tags[n]}) for n, p in new.items()]
    batch(B, {j: {m: w.F(got[NEW + m][NEW + j], "committed", b"r", m) for m in B.all if m != j} for j in B.all})
    return w.falls()


def single(w, size):
    """The set names one old line T times, so that the new places would store the share of this line and take no later run."""
    A = Com(w, size, r=4, v=3).holds()
    for _ in range(4):
        B = Com(w, size, r=4)
        said = words(B, A)
        if any(run(B, A, said, S) and B.true(A.key) for S in ([1] * size[1], A.all[:size[1]])):
            return False
    return True


def chain(size, coins, opens, cheats):
    """Key generation and two moves, each after a failed run and a restart, with a batch on each committee if T > 2f."""
    def play(w):
        C = {size[0]} if cheats else ()
        K, A, key, ok = Com(w, size, C, coins=coins, opens=opens), None, None, True
        for _ in range(3):
            said = words(K, A, old=A and A.all[-size[1]:])
            S = A and A.all[-size[1]:]
            ok = ok and (run(K, A, said, S, until="disclose") if opens else all(fire(p, K, A, "new" if A else "kg", said, S) for p in K.p.values() if not p.corrupt))
            [o.reboot() for x in (K, A) if x for o in x.op.values() if not o.corrupt]
            w.dealt = []
            ok = ok and run(K, A, said, S)
            key = key or sum(w.dealt, Lin(0))
            ok = ok and K.true(key)
            if size[1] > 2 * size[2]:
                ok = ok and batch(K)
            [p.erase() for p in A.p.values() if not p.corrupt] if A else None
            A, K = K, Com(w, size, C, coins=coins, opens=opens)
        one = coins == "fresh" or all(w.most(p)[1] <= 1 for p in w.owner.values())
        return ok and one and not w.fixes() and not w.cells(True) and not w.slots(True)
    return play


def dealer(w):
    """A dealer that sends under listed keys is a source with one line."""
    D, K = Com(w, (1, 1, 0)).holds(), Com(w, SIZES[1], C={1})
    return run(K, D, words(K, D)) and K.true(D.key) and not w.fixes()


def full(size):
    """All approvals that the rules admit are spent on one key. The cap is met and not passed, and the next target is refused."""
    def play(w):
        A, B = Com(w, size).holds(), Com(w, size)
        said = words(B, A)
        [fire(p, B, A, side, said) for _ in range(4) for side, K in (("old", A), ("new", B)) for p in K.p.values()]
        for _ in range(4):
            D = Com(w, size)
            said = words(D, B)
            [fire(p, D, B, "new", said) for _ in range(4) for p in D.p.values()]
        return w.most(B.p[1]) == (4 * size[0] - 1, 2) and not w.cells(True) and not w.slots(True)
    return play


def walk(seed, drop=(), size=(2, 1, 0), top=1):
    """Random acts on lists of one size, whose keys are new or come from a pool of two, under any operator. Each birth draws r and v from 1 to top.
    No word of an honest operator on a line of the first key of the pool enters a request. The last 30 N words go into each request. Lists print the caps of the births.
    It gives whether the cap was passed, the first messages of honest places, and the least room under the cap on slots and under that on cells."""
    w = World(seed, drop)
    rng, ops, (N, T, _) = w.rng, [Operator(w) for _ in range(4)] + [Operator(w, True)], size
    pick, lines = lambda x: x[rng.integers(len(x))], range(1, N + 1)
    born = lambda o: o.birth(*(rng.integers(1, top + 1, 2).tolist() if top > 1 else (1, 1)))
    sets = [list(S) for k in range(T, N + 1) for S in combinations(lines, k)] + [[1] * max(T, 2)]
    pool, coms, said, sent = [born(pick(ops[:4])), born(pick(ops))], [], [], 0
    for _ in range(400):
        act = rng.integers(8)
        if act in (0, 1) or len(coms) < 2:
            put = {j: pick(pool) for j in lines if rng.integers(N) == 1}
            under = {j: pick(ops) for j in lines if j not in put or not rng.integers(4)}
            coms.append(Com(w, size, put={j: put.get(j) or born(under[j]) for j in lines}, under=under))
            coms[-1].holds(False) if rng.integers(2) and len({id(p) for p in coms[-1].p.values()}) == N and all(p.share is None for p in coms[-1].p.values()) else None
        K, A = pick(coms[-3:]), pick(coms[-3:] + [None] * 3)
        if act in (1, 2, 3) and K is not A:
            said += words(K, A, [j for j in lines if K.p[j] is not pool[0]], A and [j for j in lines if A.p[j] is not pool[0]], said[-30 * N:])
            said += [(ops[4].name, w.sign(ops[4].sk, *w.said(K.desc, A and A.desc, side, j))) for side in ("old", "new") for j in lines]
        if act in (2, 3, 4, 5, 6) and K is not A:
            for side, x in (("new" if A else "kg", K), ("old", A))[:1 + bool(A)]:
                sent += sum(bool(fire(p, K, A, side, said[-30 * N:], S=pick(sets), approve=bool(rng.integers(4)), again=2)) and not p.corrupt for p in x.p.values())
        if act == 7:
            pick(ops).reboot()
    return w.cells(True) or w.slots(True), sent, min(p.r - w.most(p)[1] for p in w.owner.values()), min(2 * N - 1 + N * p.v - w.most(p)[0] for p in w.owner.values())


FORGED = both(forged, "fresh", "runs") + both(forged, "derived", "runs") + both(forged, "fresh", "pairs")
TABLE = (("range of the caps", "r within the bound of the design: slots pass", both(many, "range")), ("range of the caps", "and v: cells pass", both(wide, "range")),
         ("map in the description", "the map of operators stands in the description: beside a weak key the key shows", both(weak, "map")),
         ("own keys", "the key of an own birth: the same, where a copy counts as honest", both(weak, "copy")), ("form of the birth", "the form of coins is that of the birth: slots pass", both(mixed)),
         ("new words first", "the old side confirms on the words of all new lines: no move ends, where the new operators of v lists never decide", both(frozen, "targets")),
         ("own decision", "a confirmation follows the own decision of the operator: no move ends", both(frozen, "spend")), ("own decision", "the same, on a request that names the source none", both(frozen, "none")),
         ("own decision at an approval", "so does each request for an approval: the same", both(frozen, "outside")),
         ("own description at an approval", "an approval is on the own description: the same", both(frozen, "taken")),
         ("sender", "the sender of an approval: slots pass", both(again, "sender")), ("start", "its start: the same", both(again, "start")),
         ("a word counts once", "it counts once: the same", both(again, "once")), ("place of the word", "its place: the same", both(again, "place")),
         ("live place", "the place is live: slots pass, on coins from a wiped seed that reads as zero", both(dead)),
         ("r of an old line", "an old line whose r is spent is left out: slots pass, from a list of T lines with T - 1 cheaters", both(small, "cheats")), ("least r at new lines only", "it does not bound the count: no move ends", both(frozen, "r")),
         ("T old lines", "T old lines in an approval: early requests spend the count, and no move ends", both(frozen, "few")),
         ("caps of the birth", "the line shows the r of the birth: slots pass", both(many, "caps")), ("caps of the birth", "and its v, which the test on targets reads at the line: cells pass", both(wide, "caps")),
         ("one description", "one description for a key: cells pass", both(lists, "confirm")), ("one source", "one source: cells pass", both(sources, "confirm")),
         ("at most v", "at most v targets: cells pass", both(wide, "confirm")),
         ("names the new description", "a word names the new description: cells pass", both(wide, "word")), ("names the source", "and the source: cells pass", both(sources, "word")),
         ("names the side", "and the side: cells pass", both(wide, "side")), ("names the line", "and the line: cells pass", both(lists, "line")),
         ("named operator", "a word counts from the operator of the line only: cells pass", both(lists, "stranger")), ("named operator", "the same with a weak key: the key shows", both(weak, "stranger")),
         ("all new lines", "a word for each new line: cells pass", both(lists, "none")), ("all new lines", "the same with a weak key: the key shows", both(weak, "none")),
         ("count", "the count of approvals: slots pass", both(many, "ask")), ("least r", "the least r at the new lines, with the greatest in its place: slots pass", both(many, "greatest")),
         ("count by description", "one count for all requests on a description: slots pass", both(varied)), ("failed runs count", "failed runs count too: slots pass", both(many, "ask")),
         ("ledger kept", "a ledger set back to the births, on counts: slots pass", both(many, "reboot")), ("ledger kept", "the same, on confirmations: cells pass", both(lists, "reboot") + both(wide, "reboot")),
         ("no key twice", "no key at two lines: slots pass", both(many, "twice")), ("one run", "an approval admits one run: slots pass", both(many, "spent")),
         ("rising, one for each line", "a set holds each line once, with one ciphertext for each line: slots pass", both(repeated)), ("confirmed set", "old lines of the task have confirmed: cells pass", both(wide, "set")),
         ("keys from the descriptions", "keys from the descriptions: the key shows", both(brought)), ("once", "a repeat gets the same bytes: slots pass", both(many, "again")),
         ("seed at birth", "the seed is drawn at the birth of the place: the key shows after the erasure", both(late, "birth")), ("seed erased", "it goes with the place: the same", both(late, "erase")),
         ("coins read the key", "coins read the key of the receiver: the key shows", both(same, False)),
         ("coins read the key, coins read the description", "coins on the number of the receiver alone: a batch shows the key", both(numbers, sizes=MAJORITY)),
         ("opens no coins", "no form that opens coins: the key shows", both(opened, "coins")), ("opens no pair key", "no form that opens a pairwise key: the key shows", both(opened, "pairs")),
         ("own nonce", "the own nonce, on coins from a seed: opened run keys come again and the key shows", both(opened, "runs") + both(opened, "runs", "derived", True)),
         ("opens nothing after the tags", "a place that has sent its tags opens nothing: the key shows", sum((both(tardy, coins, kg) for coins in ("fresh", "derived") for kg in (False, True)), [])),
         ("tags under a key of their own", "the tags come under a key that an opening does not give: the key shows", FORGED),
         ("tags at a dealer", "a place deals only on the tags of all lines that it meets: the same", FORGED),
         ("tags at a new place", "a new place stores only on the tags of all lines that it meets: it stores opened pairwise keys, and a batch shows the key", both(crossed, sizes=MAJORITY)))
IDLE = (("least r", "the least r, with the own r in its place", both(many, "own")), ("r of an old line", "the r of an old line, from honest new lists", both(small, "honest")),
        ("rising", "the test that a set holds each line once, alone, where its size counts distinct lines", both(repeated) + both(single)), ("one for each line", "one ciphertext for each line, alone", both(repeated)),
        ("coins read the description", "the new description in the coins alone", both(numbers, sizes=MAJORITY) + both(same, False) + both(late, "birth")),
        ("coins read the key", "the key in the coins, with the number in its place", both(numbers, sizes=MAJORITY) + both(same, True)),
        ("own nonce", "the own nonce, on fresh coins", both(opened, "runs", "fresh")))
HONEST = tuple(chain(size, coins, opens, cheats) for size in SIZES for coins, opens in (("fresh", None), ("fresh", "coins"), ("derived", None), ("derived", "runs")) for cheats in (False, True)) + (dealer,) + tuple(map(full, SIZES))

if __name__ == "__main__":
    controls(check, TABLE, IDLE, HONEST, World)
    check("under all rules no move ends if the network holds back r approvals toward each list: %d of 2" % sum(held := [frozen(World(i), size, "held") for i, size in enumerate(SIZES)]), all(held))
    check("the same if one new operator asks r times on T words, one of them from a cheater that is then silent: %d of 2" % sum(held := [frozen(World(i), size, "listed") for i, size in enumerate(SIZES)]), all(held))
    sets = ((2, 1, 0), 1, 30), (SIZES[0], 2, 15), (SIZES[1], 2, 15)
    for size, top, count in sets:
        out = [walk(i, (), size, top) for i in range(count)]
        check("%d walks of 400 acts at %d of %d, r and v up to %d, with %d first messages of honest places: the cap holds, with a least room of %d slots and %d cells" % (count, size[1], size[0], top, sum(x[1] for x in out), min(x[2] for x in out), min(x[3] for x in out)), not any(x[0] for x in out))
    passed = lambda rule: any(walk(i, (rule,), size, top)[0] for size, top, count in sets for i in range(count))
    for rule in ("all new lines", "named operator", "one description", "count", "ledger kept", "least r", "r of an old line"):
        check("walks pass the cap without: " + rule, passed(rule))
    for rule in ("at most v", "one source"):
        check("no walk passes the cap without: " + rule, not passed(rule))
    sys.exit(1 if bad else 0)
