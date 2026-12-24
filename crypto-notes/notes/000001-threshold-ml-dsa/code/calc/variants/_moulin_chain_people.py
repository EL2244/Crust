"""Operators, clients and coordinators for moulin_chain_inputs.py, with the tests of Tables A and C."""
from itertools import combinations

from _moulin_chain_place import *


def on(net, rule):
    """A rule on how both ends form a string."""
    net.met.add(rule)
    return rule not in net.drop


class Operator(Party):
    """The operator of one place. A name or word is (kind, hash of the description, line, name of its sender, tr), and the set I.said is the authentic channel."""

    def __init__(s, p):
        super().__init__(p.net, "operator " + p.name)
        s.p, s.named, s.entered = p, None, None

    def say(s, kind, tr, line=None):
        s.p.I.said.add(w := (kind, dsc(s.p.desc), line or s.p.i, s.p.name, tr))
        return w

    @step("tr")
    def name_key(s, tr):
        base(s.p.desc and s.p.desc == s.p.first())
        s.need(one_name=s.named in (None, tr))
        s.named = tr
        return s.say("name", tr)

    @step()
    def word(s):
        s.need(a_word_holds_the_entered_value=s.entered)
        base(s.entered or s.named)
        return s.say("entered", s.entered or s.named)

    def count(s, words, kind, tr, lists):
        good = [w for w in words if w in s.p.I.said and w[4] == tr and (w[0] == kind or not s.keeps("kind of a word"))]
        named, own = s.keeps("the committee in a word"), s.keeps("the operator of the line")
        good = [(dsc(K), w[2] if named else w[3]) for K in lists for w in good if (w[1] == dsc(K) and (K[1][w[2] - 1][0] == w[3] or not own) if named else w[3] in [l[0] for l in K[1]])]
        keyed = {(dsc(K), j + 1 if named else l[0]) for K in lists for j, l in enumerate(K[1]) if l[1] or not s.keeps("lines with keys")}
        good = [x for x in good if x in keyed]
        return len(set(good) if s.keeps("distinct operators") else good)

    def enter(s, tr, rule):
        s.need(one_entry=not s.p.tr)
        s.need(**{rule: any(K in s.p.votes() and tr in [t for _, t in s.p.established(K)] for K in s.p.named())})
        s.p.enter(tr)
        s.entered = tr
        return True

    @step("tr", "names")
    def on_names(s, tr, names):
        K = s.p.first()
        base(K)
        T, f = sizes((K if s.keeps("T of the first committee") else s.p.desc)[1])
        base(s.count(names, "name", tr, [K] if s.keeps("names of the first committee") else s.p.named()) >= (T if s.keeps("T names") else f + 1))
        return s.enter(tr, "established_at_an_entry_on_names")

    @step("tr", "words", "K")
    def on_words(s, tr, words, K):
        s.need(words_from_the_view=K in (s.p.votes() if s.keeps("words from voters") else s.p.named()))
        f = sizes((K if s.keeps("f of the committee of the words") else s.p.desc)[1])[1]
        base(s.count(words, "entered", tr, [K] if s.keeps("words of one committee") else s.p.votes()) >= f + s.keeps("f + 1 words"))
        return s.enter(tr, "established_at_an_entry_on_words")

    def carry(s, other):
        """From a place of its own. That this place has not fallen is a premise."""
        same = other.p.sid == s.p.sid or not s.keeps("carried on one setting")
        if not s.p.tr and other.p.tr and same and (not other.p.corrupt or not s.keeps("carried from a place that has not fallen")):
            s.p.enter(other.p.tr)
            s.entered = other.p.tr

    @step("pk", "setting")
    def hand(s, pk, setting):
        base(s.entered)
        s.need(the_key_gives_tr=tr_of(pk) == s.entered, the_setting_of_the_client=H(setting) == s.p.sid)
        return pk


class Client(Party):
    def __init__(s, net, setting, pk):
        super().__init__(net, "client")
        s.setting, s.pk = setting, pk

    @step("header", "sig", "digest?")
    def accept(s, header, sig, digest=None):
        d = H(header) if s.keeps("a client forms the digest") or digest is None else digest
        return s.net.valid(s.pk, sig, framed(s.setting, header["height"], d))


def channel(net, run, number, to, body): return "channel", *(x if on(net, r) else 0 for x, r in ((run, "a channel for each run"), (number, "a channel for each number"), (to, "a channel names its coordinator"))), body


def send(p, lead, run, number, body):
    """What the host of place p puts on its channel, which ends at the line that invited it. A refusal is the body None."""
    if body is None and p.keeps("a refusal sends nothing"):
        return None
    to = p.links[run][1] if run in p.links else (dsc(lead.p.desc), lead.p.i)
    return dict(run=run, number=number, body=body or (), sig=p.net.sign(p.keys.sk, *channel(p.net, run, number, to, body or ())))


class Lead(Party):
    """An honest coordinator, for one round of a run: old numbers send a point of a list that must fit, and new numbers a hash."""

    def __init__(s, p):
        super().__init__(p.net, "coordinator " + p.name)
        s.p, s.found, s.left, s.runs = p, set(), set(), {}

    def begin(s, old, new=None):
        s.runs[run := s.fresh()] = dict(old=old, new=new, points={}, invited=tuple(range(1, len(old[1]) + 1)))
        return run

    def invitation(s, run, j, sk=None, invited=None):
        r = s.runs[run]
        move, invited = r["new"] not in (None, r["old"]), invited or r["invited"]
        return dict(run=run, move=move, invited=invited, lead=s.p.i, sig=s.net.sign(sk or s.p.keys.sk, "invitation", run, j, move, invited))

    def file(s, r, number):
        K = r["new"] if number > 128 and s.keeps("a number is read on its side") else r["old"]
        s.found.add((dsc(K), number % 128) if s.keeps("findings by place") else K[1][number % 128 - 1][0])

    def named(s, K): return {j + 1 for j, l in enumerate(K[1]) if (dsc(K), j + 1) in s.found or l[0] in s.found}

    @step("run", "number", "body", "sig")
    def take(s, run, number, body, sig):
        r = s.runs[run]
        K = r["new" if number > 128 else "old"]; base(K and 0 < number < 256 and 0 < number % 128 <= len(K[1])); line = K[1][number % 128 - 1]
        keys = [line[2]] if s.keeps("the link key of the line") else [l[2] for K in s.p.named() for l in K[1] if l[0] == line[0]]
        base(any(s.net.valid(k, sig, *channel(s.net, run, number, (dsc(s.p.desc), s.p.i), body)) for k in keys) and number not in r["points"])
        if body == ("keys", len(r["invited"])):
            return
        if len(body) != 2 or body[0] != ("hash" if number > 128 else "point"):      # a complaint on a tag that it did not hand out names the sender too
            s.file(r, number)
        elif number < 128:
            r["points"][number] = body[1]

    @step("K", "j")
    def hear(s, K, j):
        s.need(no_finding_from_outside=False)
        s.found.add((dsc(K), j))

    @step("K", "j")
    def leave_out(s, K, j): s.left.add((dsc(K), j))

    def decode(s, run):
        """Algorithm 11 of specs/moulin-majority.md with no pair set aside. A search over subsets stands for the decoder."""
        r = s.runs[run]
        K, Id = r["old"], s.named(r["old"])
        f, Y = sizes(K[1])[1], {j: y for j, y in r["points"].items() if j not in Id}
        less = len(Id) + (not s.keeps("a place that is left out lowers no threshold")) * sum(d == dsc(K) for d, _ in s.left)
        for some in combinations(Y, f + 1):
            c = coefficients({j: Lin(Y[j]) for j in some})
            met = [j for j in Y if at(c, j) == Y[j]]
            if len(Y) - len(met) <= (len(Y) - f - 1) // 2:
                [s.file(r, j) for j in Y if j not in met and len(met) >= 2 * f + 1 - less]
                return
