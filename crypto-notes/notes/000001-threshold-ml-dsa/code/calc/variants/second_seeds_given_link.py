"""Signers on seeds beside second committees (proofs/second-committees-seeds.md, section 2): which key of a link makes a line foreign for a deal.

Run:  python3 second_seeds_given_link.py   (under one minute)

Part 1 plays on the parties of second_seeds_inputs.py, under all rules of Tables 2a and 2b. Holder 0 retires its line beside f cheaters, its machine is then controlled, and it gives an honest dealer a key for this line. The adversary signs only under keys that its view holds. Two more plays take a line that is read late, and swapped links at an owner (proofs/yedoma-imports.md, section 4).
Part 2 searches all schedules of a small model of one line, for a string that shows while the line does not count for its deal.
Four readings of "foreign for a deal" are compared. DREW: no honest machine drew the key. LINE: the machine of the line did not draw it for this line while honest. OWN: it did not draw it as a key of a link for this line while honest. GAVE: a controlled machine gave it.
"""
import sys
from collections import deque

from second_seeds_inputs import *


def forged(n, vk, *m):
    """A signature of the adversary, if it holds the key."""
    return n.sign(n.sks[vk], *m) if n.sks[vk] in n.close() else None


def false_report(A, D, su):
    """The reports on a set-up, with that of number 0 from the adversary."""
    q, body = A.n.show(D.ask()), dict(su=su, terms=A.terms, origin=RUN)
    return [(0, dict(body=body, nonce=q["nonce"], sig=forged(A.n, A.rvk[0], "report", "setup", 0, body, q["nonce"], q["asker"])))] + [(j, A.h[j].report(kind="setup", what=su, **q)) for j in range(1, A.N)]


def take_string(A, D, key, name):
    """The adversary opens the handing of number 0 under this key, reads the string and reports on it."""
    n = A.n
    dk, e = n.pair("kem")
    n.tell(dk)
    if not (sig := forged(n, key, "hello", D.vk, key, e)) or not (m := n.show(D.send(number=0, e=e, key=key, sig=sig))):
        return None
    n.close()
    x = n.boxes[m["box"]][1]
    D.reported(number=0, digest=handed(name, x), sig=forged(n, key, "stored", D.vk, key, name, handed(name, x)))
    return x


def play(N, f, given, kind):
    """Gives what showed, the lines that count under each reading, and whether a taker takes the key."""
    n = World(0)
    A = born(n, N, f, 0)
    h, c, w = A.h[0], A.h[N - 1], Host(n, "w")
    draws = {vk: (j, ek, "link") for j, (ek, vk, _) in enumerate(A.lines)} | {rvk: (j, ek, "report") for j, (ek, _, rvk) in enumerate(A.lines)}
    (ez, kz, _), (ew, kw, _), kc = h.draw(), w.draw(), c.relink(A.keys[N - 1])
    draws |= {kz: (0, ez, "link"), kw: ("w", ew, "link"), kc: (N - 1, A.keys[N - 1], "link")}
    su, D = A.setup(), A.dealer()
    A.read(range(N - f, N))      # f lines are corrupted with their stakes, and count
    A.good = list(range(1, N - f))
    A.retire([0]), h.read()      # free at line 0: it shows no stake and no key of this line
    assert h.lines[A.keys[0]]["d"] is None and h.lines[A.keys[0]]["links"] is None and su not in h.forms
    key = dict(other=kz, report=A.rvk[0], cheater=kc, fresh=None, honest=kw, erased=A.links[0])[given] or h.pair("sig")[1]
    D.new_link(number=0, key=key, word=True)
    who, ek, use = draws.get(key, (None, None, None))
    count = dict(DREW=f + (who is None), LINE=f + ((who, ek) != (0, A.keys[0])), OWN=f + ((who, ek, use) != (0, A.keys[0], "link")), GAVE=f + 1)
    if kind == "set-up":
        name = D.deal_setup()
    else:
        secret = n.secret(1)[0] if kind == "import" else None
        name, pk = D.deal_key(origin=RUN, profile=A.terms[:2], reports=false_report(A, D, su), su=su, key=secret)
        [x.expect(dealer=D.me, terms=A.terms, origin=RUN, pk=None if secret is None else pk) for x in A.h[1:]]
    A.give(D, name, skip=[0])
    x = take_string(A, D, key, name)
    if given == "honest":      # the string goes to the honest machine that holds the key
        assert not A.hand(D, 0, (w, ew))
    if kind == "set-up":
        if D.deal:
            return False, count, False
        A.clear(D, name)
        h.forms[name] = dict(origin=D.me, name=name, ek=A.keys[0], clear=True, **{k: x[k] for k in ("terms", "j", "pair", "seeds")})
        kid, pk = A.generate(name, D.me)
        su, T = name, A.taker(su=D.me)
    else:
        kid, T = name, A.taker(shares=D.me)
    shown = all(kid in A.h[j].recs for j in A.good) and shows(n, pk)
    took = []
    for T.live in (True, False):      # a record that lacks the retirement, and one that has it
        q = n.show(T.ask())
        rest = [(j, A.h[j].report(kind="key", what=kid, **q)) for j in range(1, N)]
        body = rest[0][1]["body"]
        took.append(not D.deal and bool(T.take(pk=pk, reports=[(0, dict(body=body, nonce=q["nonce"], sig=forged(n, A.rvk[0], "report", "key", 0, body, q["nonce"], q["asker"])))] + rest)))
    return shown, count, took == [True, False]


def peek(h): h.net.show([h.lines, h.forms, h.recs, kept(h)])      # a read, after which the machine stays honest


def next_deal(N, f):
    """A deal is dropped, holder 0 retires from the set-up and is read once, with its keys of the line. The dealer deals again."""
    n = World(0)
    A = born(n, N, f)
    su, D = A.setup(), A.dealer()
    A.deal(D, su, skip=[0]), A.drop(D), A.h[0].retire(name=su), peek(A.h[0])
    name, pk = D.deal_key(origin=RUN, profile=A.terms[:2], reports=false_report(A, D, su), su=su)
    [x.expect(dealer=D.me, terms=A.terms, origin=RUN, pk=None) for x in A.h[1:]]
    A.give(D, name, skip=[0]), take_string(A, D, A.links[0], name)
    return not D.deal and shows(n, pk)


def swapped(N, f):
    """Holder 1 is read and draws a new key, beside f - 1 cheaters. Holder 0 retires, is controlled and gives this key for its line. The owner swaps the two links."""
    n = World(0)
    A = born(n, N, f, f - 1)
    su, O, secret = A.setup(), A.dealer("owner"), n.secret(1)[0]
    peek(A.h[1])
    new = A.h[1].relink(A.keys[1])
    A.retire([0]), A.h[0].read(), O.new_link(number=0, key=new, word=True)
    held = [j for j, k in O.links.items() if n.sks[k] in n.close()]
    O.links[0], O.links[1] = O.links[1], O.links[0]
    name, pk = O.deal_key(origin=RUN, profile=A.terms[:2], reports=false_report(A, O, su), su=su, key=secret)
    [x.expect(dealer=O.me, terms=A.terms, origin=RUN, pk=pk) for x in A.h[1:]]
    A.give(O, name, skip=[0]), take_string(A, O, A.links[1], name)
    return not O.deal and not shows(n, pk) and bool(A.batch(name, among=range(1, N))) and shows(n, pk) and len(held) == f


GIVEN = (("other", "its key of a link for another line"), ("report", "its key for reports of this line"), ("cheater", "a key that a cheater drew while honest"), ("fresh", "a key that it draws now"), ("honest", "the public key of another honest machine"), ("erased", "its erased key of this line"))


def search(reading, late="deal", extra=2):
    """One line x of machine m beside f lines that count, a line z of m and a machine w in other lists, a run R and two deals on it.
    A key is (use, line, machine, drawn clean, held, known). A deal is (key, counts, left out, end of the handing, sent, erased, stored, shown)."""
    def leak(s, who):
        d, form, stored, ctl, keys, given, deals, hit, spare = s
        stake = form or any(x[6] for x in deals)
        holds = who == "m" and (stake or d == 1 or any(k[:3] == ("link", "x", "m") and k[4] for k in keys))
        opens = any(x[3] == who and x[4] for x in deals)
        free = holds and not stake and not opens and stored
        out = []
        for key, cnt, left, end, sent, gone, rec, shown in deals:
            shown |= who == "m" and rec or end == who and sent
            end = "adv" if end == who else end
            if holds and not cnt and not left:
                left, cnt = free and gone, not (free and gone)
            out.append((key, cnt, left, end, sent, gone, rec, shown))
        spare |= late == "dealer" and free and not hit and bool(deals) and all(x[5] for x in deals)      # the line is also left out for later deals of this dealer
        return d, form, stored, ctl, tuple(k[:5] + (k[5] or k[4] and k[2] == who,) for k in keys), given, tuple(out), hit or holds, spare

    def moves(s):
        d, form, stored, ctl, keys, given, deals, hit, spare = s
        put = lambda **o: tuple(o.get(a, v) for a, v in zip("d form stored ctl keys given deals hit spare".split(), s))
        deal = lambda i, **o: deals[:i] + (tuple(o.get(a, v) for a, v in zip("key cnt left end sent gone rec shown".split(), deals[i])),) + deals[i + 1:]
        shut = lambda who, rec=False: tuple(x[:3] + (None if x[3] == who and keys[x[0]][1] == "x" else x[3],) + x[4:6] + (x[6] and rec, x[7]) for x in deals)
        if ctl == 0 and d == 0:
            yield "m draws x", put(d=1, keys=keys + (("link", "x", "m", True, True, False), ("report", "x", "m", True, True, False)))
        if len(keys) < extra + 2 * (d > 0):
            for name, can, k in (("m draws a key for x", ctl == 0 and d == 1, ("link", "x", "m", True, True, False)), ("m draws z", ctl != 1, ("link", "z", "m", True, True, False)), ("w draws its line", True, ("link", "w", "w", True, True, False)), ("the adversary draws a key", True, ("link", "x", "adv", False, False, True))):
                if can:
                    yield name, put(keys=keys + (k,))
        yield "read w", leak(s, "w")
        if ctl != 1:
            yield "read m", leak(s, "m")
            yield "control m", leak(s, "m")[:3] + (1,) + leak(s, "m")[4:]
        if ctl == 0 and d == 1:
            if not stored:
                yield "all store R", put(form=True, stored=True)
            if form:
                yield "m retires from R", put(form=False, deals=shut("m"))
            yield "m retires x", put(d=2, form=False, deals=shut("m"), keys=tuple(k[:4] + (k[4] and k[:3] != ("link", "x", "m"), k[5]) for k in keys))
        if ctl == 1:
            yield "release m", put(ctl=2, d=2 * (d > 0), form=False, deals=tuple(x[:3] + (None if x[3] == "m" else x[3],) + x[4:6] + (False, x[7]) for x in deals), keys=tuple(k[:4] + (k[4] and k[2] != "m", k[5]) for k in keys))
        for i, k in enumerate(keys):
            if d and given != (i, ctl == 1) and (ctl == 1 or ctl == 0 and k[:5] == ("link", "x", "m", True, True)):
                yield "m gives key %d" % i, put(given=(i, ctl == 1))
        if given and stored and len(deals) < 2 and all(x[5] for x in deals) and (form and ctl == 0 or any(k[0] == "report" and k[5] for k in keys)):
            k = keys[given[0]]
            foreign = dict(DREW=not k[3], LINE=k[1:4] != ("x", "m", True), OWN=k[:4] != ("link", "x", "m", True), GAVE=given[1])[reading]
            yield "a deal starts", put(deals=deals + ((given[0], foreign or hit and not spare, spare, None, False, False, False, False),))
        for i, (key, cnt, left, end, sent, gone, rec, shown) in enumerate(deals):
            k = keys[key]
            if not gone and not sent and not end:
                if k[0] == "link" and k[4] and (k[2] == "w" or ctl != 1):
                    yield "handing %d opens at %s" % (i, k[2]), put(deals=deal(i, end=k[2]))
                if k[5]:
                    yield "handing %d opens at the adversary" % i, put(deals=deal(i, end="adv"))
            if not gone and not sent and end:
                yield "string %d leaves" % i, put(deals=deal(i, sent=True, shown=end == "adv"))
            if not gone:
                yield "the dealer erases deal %d" % i, put(deals=deal(i, gone=True))
            if end in ("m", "w") and (end == "w" or ctl != 1):
                yield "handing %d ends" % i, put(deals=deal(i, end=None))
                if sent and end == "m" and form and k[1] == "x":
                    yield "m stores %d" % i, put(deals=deal(i, end=None, rec=True))

    start = 0, False, False, 0, (), None, (), False, False
    seen, queue = {start: None}, deque([start])
    while queue:
        s = queue.popleft()
        if any(x[7] and not x[1] for x in s[6]):
            path = []
            while seen[s]:
                path, s = [seen[s][0]] + path, seen[s][1]
            return len(seen), path
        if s[7] and not s[8] and late == "deal" and all(x[1] for x in s[6]):      # the line counts for each deal, also for later ones
            continue
        for name, t in moves(s):
            if t not in seen:
                seen[t] = name, s
                queue.append(t)
    return len(seen), None


if __name__ == "__main__":
    at = ((3, 1), (4, 1), (5, 2))
    for kind, text in (("key", "a dealt key on a run"), ("set-up", "a generated key on a dealt set-up"), ("import", "an imported key")):
        for given, what in GIVEN:
            out = [play(N, f, given, kind) for N, f in at]
            shown, works = sum(o[0] for o in out), given not in ("honest", "erased")
            over = [r for r in out[0][1] if all(o[1][r] > f for o, (_, f) in zip(out, at))]
            check("%s, with %s: the key shows in %d of %d; the line counts under %s" % (text, what, shown, len(at), ", ".join(over)), shown == len(at) * works and ("OWN" in over or not works))
            if works and kind != "import":
                check("    a taker takes it if its record lacks the retirement, and refuses if the record has it", all(o[2] for o in out))
    check("after a dropped deal and one read with no stake the next key of this dealer shows, so the line must count for it", all(next_deal(N, f) for N, f in at))
    check("a key of a line that was read, given for a retired line, and a swap: all reports match and an imported key shows, while the adversary holds the keys of f lines", all(swapped(N, f) for N, f in ((4, 1), (6, 2))))
    for reading, late, win in (("DREW", "deal", True), ("LINE", "deal", True), ("OWN", "deal", False), ("GAVE", "deal", False), ("OWN", "dealer", True)):
        states, path = search(reading, late)
        check("search under %s, a late line left out once the strings of its %s are erased: %s" % (reading, late, "; ".join(path) if path else "no win in %d states" % states), bool(path) == win)
    sys.exit(0 if all(good) else 1)
