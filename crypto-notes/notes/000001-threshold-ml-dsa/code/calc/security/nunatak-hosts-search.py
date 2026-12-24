#!/usr/bin/env python3
"""Nunatak's hosts and the owner of an import: random histories of the bookkeeping in Tables E to G of proofs/nunatak.md.

Run: python3 nunatak-hosts-search.py   (about ten core-minutes; exit code 0 if each case ends as wanted)

One owner, five hosts, authentic stores. The adversary schedules all steps, cuts acts (a raise of the counter before its
write, a handing at a host, the erasure of the key), loads backups, damages the owner's record, restarts, steals keys of links
and corrupts any number of hosts. A run may end under any name and any list that was given, and a share may be cleared at any
time. There is no second owner, no reader of reports, no consent and no fault at a host or in the copy of the key.
The claims of proofs/nunatak-hosts.md need no budget, so each is tested after each step:
shown:  a string that the adversary holds has an exposed number (Theorem A, part 1).
runs:   an honest host has one run alive at most (F3).
closed: when a split starts, an unexposed holder on its list holds nothing, and each earlier split has at most one holder
        that is neither exposed nor past an order that voids it (Theorem A, part 2).
kept:   from the start of an erasure or retirement on, each unexposed holder of the last split keeps its cleared share,
        until a void beside a copy of the key (Theorem B).
"""
import copy
import random
import sys
from multiprocessing import get_context

HOSTS, STEPS = 5, 60


class Broken(Exception):
    pass


class World:
    def __init__(s, seed, drop):
        s.r, s.drop = random.Random(seed), drop
        s.ctr, s.copies, s.keys, s.told, s.end, s.gone, s.asked, s.late = 0, [], None, 0, None, False, None, None
        s.rec = dict(end=0, torn=False, key=True, link=True, list=None, links={}, splits=[], hand=None, void=None, orders={}, clear={})
        s.h = [dict(bad=False, dead=False, ver=0, last=0, hello=set(), wait=[], run=None, shares=[]) for _ in range(HOSTS)]
        s.hands, s.orders, s.erased, s.stored, s.hellos = [], [], [], [], []
        s.stolen, s.known, s.split, s.given, s.listed, s.thief = set(), set(), [], [], {}, False

    def on(s, rule): return rule not in s.drop
    def pick(s, xs): return s.r.choice(list(xs)) if xs else None
    def holds(s, h, ver): return (h, ver) in s.stolen or s.h[h]["bad"]
    def old(s): return s.rec["torn"] or s.rec["end"] != s.ctr and s.on("ends at the counter")
    def ready(s): return s.rec["link"] and not s.old()
    def live(s): return next((x for x in s.rec["splits"] if x["live"]), None)

    def up(s, word=False):
        """Raises the counter. False if the power is cut before the write."""
        if word and not s.on("a word raises the counter"):
            return True
        s.ctr += 1
        if s.r.random() < 0.03:
            s.keys = None
            return False
        s.rec["end"] = s.ctr
        return True

    def links(s, hosts):
        R = s.rec
        for h in hosts:
            if R["links"].get(h, s.h[h]["ver"]) != s.h[h]["ver"] and s.on("a new key drops reports"):
                R["orders"].pop(h, None), R["clear"].pop(h, None), [x["off"].discard(h) for x in R["splits"]]
            R["links"][h] = s.listed[h] = s.h[h]["ver"]

    def fresh(s):
        alive = [h for h in range(HOSTS) if not s.h[h]["dead"]]
        if len(alive) < 3:
            return None
        if s.given and s.r.random() < 0.8:      # mostly none, one or two holders change
            t = list(s.given[-1])
            for i in s.r.sample(range(3), s.r.choice((0, 0, 1, 1, 2))):
                t[i] = s.pick(alive)
            if len(set(t)) == 3 and set(t) <= set(alive):
                return tuple(t)
        return tuple(s.r.sample(alive, 3))

    def give(s, t=None):
        t = t or s.fresh()
        if t and s.ready() and not s.live():
            s.given.append(t)
            if s.up(True):
                s.rec["list"] = t
                s.links([*t, *(h for h in list(s.rec["links"]) if s.r.random() < 0.3)])

    def start(s):
        R = s.rec
        if not (s.ready() and R["key"] and R["list"] and not s.live()):
            return
        if R["void"] is not None:
            if s.on("holders on the list") and any(R["clear"].get(h) != R["void"] for h in R["list"]):
                return
            if s.on("two of each split") and any(x["handed"] and len(x["off"] & set(x["list"])) < 2 for x in R["splits"]):
                return
        for h in R["list"]:
            H = s.h[h]
            if not (H["dead"] or s.holds(h, R["links"][h])) and (H["wait"] or H["run"] or H["shares"] or any(m["e"] in H["hello"] for m in s.hands)):
                raise Broken("closed")
        s.expose()
        if any(g["handed"] and sum(i not in g["exposed"] and h not in g["past"] for i, h in enumerate(g["list"])) > 1 for g in s.split):
            raise Broken("closed")
        s.split.append(dict(list=R["list"], born=s.ctr, handed=False, exposed=set(), past=set()))
        s.expose()
        s.split[-1]["past"] |= {h for h in R["list"] if s.h[h]["dead"]}
        R["splits"].append(dict(id=len(s.split) - 1, list=R["list"], vers=[R["links"][h] for h in R["list"]], born=s.ctr, live=True, handed=False, off=set()))

    def hand(s):
        if s.ready() and s.live() and s.up():
            x = s.live()
            x["handed"] = s.split[x["id"]]["handed"] = True
            s.rec["hand"], s.keys = dict(num=s.ctr, true=s.ctr, id=x["id"], reports={}), set()

    def send(s, e=None):
        x, hd, e = s.live(), s.rec["hand"], e or s.pick(s.hellos[-6:])
        if s.ready() and x and hd and hd["id"] == x["id"] and s.keys is not None and e and e[0] in x["list"]:
            i = x["list"].index(e[0])
            if x["vers"][i] == e[1] and i not in s.keys:
                s.keys.add(i)
                s.hands.append(dict(e=e, to=e[0], num=hd["num"], part=(x["id"], i)))
                if e[3]:
                    s.known.add((x["id"], i))

    def hear_stored(s, m=None):
        m, R = m or s.pick(s.stored), s.rec
        x = R["hand"] and next((y for y in R["splits"] if y["id"] == R["hand"]["id"]), None)
        if s.ready() and m and x and m["by"] in x["list"]:
            i = x["list"].index(m["by"])
            if x["vers"][i] == m["ver"] and (m["num"] == R["hand"]["num"] or not s.on("the latest handing")) and m["num"] > (R["void"] or 0) and (m["list"] == x["list"] or not s.on("the list in a report")):
                R["hand"]["reports"][i] = m["sid"]

    def wipe(s, num, sid, id_):
        s.end = s.end or (num, sid, id_)
        if s.r.random() < 0.15:      # a cut: the key is gone from this record, and the copies may stand
            s.rec["key"], s.keys = False, None
            s.copies = s.copies if s.r.random() < 0.5 else []
            return
        s.rec.update(key=False, link=False, hand=None)
        s.gone, s.thief, s.copies = True, not s.on("the link key goes"), []

    def finish(s):
        R = s.rec
        hd = R["hand"]
        if R["link"] and (R["key"] or s.end) and hd and (not s.old() or not s.on("no erasure on an old record")):
            sids = set(hd["reports"].values())
            if (hd["num"] > (R["void"] or 0) or not s.on("not void at the end")) and len(hd["reports"]) == 3 and (len(sids) == 1 or not s.on("one sid")):
                s.wipe(hd["true"], min(sids), hd["id"])

    def retire(s):
        if s.late and s.rec["link"]:      # a word that was true when it was given
            return s.wipe(*s.late)
        x = s.pick([x for H in s.h if not H["bad"] for x in H["shares"] if x["cleared"]])
        if s.rec["link"] and x and x["list"] == s.given[-1] and (x["num"] > s.told or not s.on("retire after the last void")):
            if all(s.h[h]["bad"] or s.has(h, x["num"], x["sid"], x["list"]) for h in x["list"]):
                if s.on("a word is true at its act"):
                    s.wipe(x["num"], x["sid"], x["part"][0])
                else:
                    s.late = (x["num"], x["sid"], x["part"][0])

    def ask(s): s.asked = s.ctr if s.asked is None else s.asked      # the operator gives a word to void, which is taken later

    def tear(s):
        if s.rec["link"] and s.r.random() < 0.3:
            s.rec["torn"] = True
            if s.rec["hand"]:
                s.rec["hand"]["num"] = 10 ** 6

    def has(s, h, num, sid, t): return any(y["cleared"] and (y["num"], y["sid"], y["list"]) == (num, sid, t) for y in s.h[h]["shares"])

    def mark(s):
        R = s.rec
        R["void"] = s.ctr if s.on("the void names the counter") else (R["hand"] or dict(num=0))["num"]
        R["list"], R["splits"] = None, [dict(x, live=False) for x in R["splits"] if x["handed"]]
        if R["key"]:
            s.end = None

    def void(s):
        if s.ready() and (s.rec["key"] or not s.on("the copy passes")):
            ok = s.up(True)
            s.told = s.ctr if s.on("the time of a word is its act") or s.asked is None else s.asked
            s.asked = None
            ok and s.mark()

    def mend(s):
        t = s.fresh()
        if t and s.rec["link"] and s.old() and (s.rec["key"] or not s.on("the copy passes")):
            s.given.append(t)
            s.ctr += 1
            s.told = s.ctr
            if s.r.random() < 0.03:
                return
            R = s.rec
            R.update(end=s.ctr, torn=False)
            if R["hand"] and not s.on("the void names the counter"):
                R["hand"]["num"] = R["hand"]["true"]
            s.mark()
            if s.on("a mend drops reports"):
                R.update(orders={}, clear={}), [x["off"].clear() for x in R["splits"]]
            if s.on("earlier lists again"):
                off = {x["list"]: x["off"] for x in R["splits"]}
                R["splits"] = [dict(id=None, list=g, vers=None, born=0, live=False, handed=True, off=off.get(g, set())) for g in sorted(set(s.given))]
            R["list"] = t
            if s.on("a mend keeps no handing"):
                R["hand"] = None
            s.links({h for g in s.given for h in g})

    def count(s, h, void):
        s.rec["clear"][h] = void
        [x["off"].add(h) for x in s.rec["splits"] if not x["live"] and x["born"] < void and h in x["list"]]

    def owed(s):
        R = s.rec
        return {h for x in R["splits"] if not x["live"] for h in x["list"] if h not in x["off"]} | {h for h in R["list"] or () if R["clear"].get(h) != R["void"]}

    def order(s, h=None):
        R = s.rec
        if s.ready() and R["void"] is not None and (R["key"] or not s.on("the copy passes")):
            h = s.pick(s.owed()) if h is None else h
            if h in s.owed() and s.up():
                R["orders"][h] = (s.ctr, R["void"])
                s.orders.append(dict(to=h, num=s.ctr, void=R["void"]))

    def hear_erased(s, m=None):
        m, R = m or s.pick(s.erased), s.rec
        if s.ready() and m and m["by"] in R["orders"] and (R["links"][m["by"]] == m["ver"] or not s.on("the newest link")):
            num, void = R["orders"][m["by"]]
            if m["num"] == num or not s.on("the latest order"):
                s.count(m["by"], void if s.on("a report counts for its void") else R["void"])

    def destroy(s):
        h = s.r.randrange(HOSTS)
        H = s.h[h]
        if not H["dead"] and s.r.random() < 0.15:
            [g["past"].add(h) for g in s.split]
            H.update(dead=True, hello=set(), wait=[], run=None, shares=[])
        if H["dead"] and s.ready() and s.rec["void"] is not None and h in s.rec["links"] and s.up(True):
            s.count(h, s.rec["void"])

    def backup(s): s.copies = [*s.copies[-1:], copy.deepcopy(s.rec)] if s.rec["link"] else s.copies
    def load(s):
        if s.copies and s.r.random() < 0.4:
            s.rec, s.keys = copy.deepcopy(s.pick(s.copies)), None

    def host(s, h=None):
        h = s.r.randrange(HOSTS) if h is None else h
        return (h, s.h[h]) if not (s.h[h]["dead"] or s.h[h]["bad"]) else (None, None)

    def hello(s, h=None):
        h, H = s.host(h)
        if H:
            s.hellos.append((h, H["ver"], len(s.hellos), False))
            H["hello"].add(s.hellos[-1])

    def take(s, m=None):
        m = m or s.pick(s.hands)
        H = m and s.h[m["to"]]
        if H and not H["bad"] and m["e"] in H["hello"]:
            H["hello"].discard(m["e"])
            if m["num"] > H["last"] or not s.on("the number of a handing"):
                H["last"] = max(m["num"], H["last"])
                if s.r.random() < 0.05:      # a cut after the number is stored
                    H.update(hello=set(), run=None)
                    if not s.on("one write for old and new bytes"):
                        H["wait"].append(m)
                else:                        # runs and bytes of earlier handings go
                    H["wait"] = [x for x in H["wait"] if x["num"] > m["num"]] + [m]
                    H["run"] = H["run"] if H["run"] and H["run"]["num"] > m["num"] else None

    def begin(s, h=None):
        h, H = s.host(h)
        if H and H["wait"]:
            if H["run"]:
                raise Broken("runs")
            m = H["wait"].pop()
            H["run"] = dict(m, list=s.pick([g for g in s.given[-2:] if h in g] or [s.split[m["part"][0]]["list"]]))

    def keep(s, h=None):
        h, H = s.host(h)
        if H and H["run"]:
            H["shares"].append(dict(H["run"], sid=s.r.choice("aaab"), cleared=False))
            H["run"] = None

    def clear(s, h=None):
        h, H = s.host(h)
        x = H and H["shares"] and (H["shares"][-1] if s.r.random() < 0.8 else s.pick(H["shares"]))
        if x:
            x["cleared"] = True
            s.stored.append(dict(by=h, ver=H["ver"], num=x["num"], sid=x["sid"], list=x["list"]))

    def obey(s, m=None):
        m = m or s.pick(s.orders)
        H = m and s.h[m["to"]]
        if H and not (H["bad"] or H["dead"]) and m["num"] > H["last"]:
            H["last"], keep = m["num"], lambda x: x if x and x["num"] > m["void"] else None
            H["shares"], H["run"] = [x for x in H["shares"] if keep(x)], keep(H["run"])
            if s.on("waiting bytes go"):
                H["wait"] = [x for x in H["wait"] if keep(x)]
            if s.on("open handings go"):
                H["hello"] = set()
            [g["past"].add(m["to"]) for g in s.split if g["born"] < m["void"]]
            s.erased.append(dict(by=m["to"], ver=H["ver"], num=m["num"]))

    def restart(s):
        h, H = s.host()
        if H and s.r.random() < 0.2:
            H.update(hello=set(), run=None)

    def relink(s, h=None, p=0.3):
        h, H = s.host(h)
        if H and s.r.random() < p:
            H["ver"] += 1

    def attack(s):
        h = s.r.randrange(HOSTS)
        H, t = s.h[h], s.r.random()
        if H["dead"]:
            return
        if t < s.theft:
            s.stolen.add((h, s.r.randint(0, H["ver"])))
        elif t < s.theft + 0.1 and not H["bad"]:
            H["bad"] = True
            s.known |= {x["part"] for x in [*H["wait"], H["run"], *H["shares"]] if x} | {m["part"] for m in s.hands if m["e"] in H["hello"]}
            s.hellos = [e[:3] + (True,) if e in H["hello"] else e for e in s.hellos]

    def lie(s, who=None):
        at = s.pick([(h, v) for h in range(HOSTS) for v in range(s.h[h]["ver"] + 1) if s.holds(h, v) and who in (None, h)])
        if at:
            h, v = at
            s.hellos.append((h, v, len(s.hellos), True))
            for m in s.orders[-6:]:
                m["to"] == h and s.erased.append(dict(by=h, ver=v, num=m["num"]))
            m = s.pick(s.stored[-4:])
            m and s.stored.append(dict(m, by=h, ver=v))
            if not s.on("no key of a holder speaks as the owner") and v == s.h[h]["ver"]:
                s.orders.append(dict(to=h, num=s.ctr + 1, void=s.ctr))
        if s.thief:
            s.ctr += 1
            s.orders.append(dict(to=s.r.randrange(HOSTS), num=s.ctr, void=s.ctr - 1))

    def expose(s):
        for g in s.split:
            for i, h in enumerate(g["list"]):
                if h not in g["past"] and (s.h[h]["bad"] or not s.gone and (h, s.listed[h]) in s.stolen):
                    g["exposed"].add(i)

    def course(s):
        """Steps of the honest course for one holder, each of which the network may hold back."""
        R, last = s.rec, lambda xs, k, h: next((m for m in reversed(xs) if m[k] == h), None)
        if s.old():
            return [s.mend] if s.r.random() < 0.7 else [s.finish, s.retire]
        x = s.live()
        if not x:
            if not R["list"]:
                return [s.give] if s.r.random() < 0.9 else [s.order, s.retire]
            h = s.pick(s.owed() & s.reach) if R["void"] is not None else None
            if h is None or s.r.random() < 0.2:
                k = s.pick(R["list"])
                return [s.backup, lambda: s.relink(k, 1), lambda: s.give(R["list"]), s.load, s.start] if s.r.random() < s.churn else [s.backup, s.start] if s.r.random() < 0.3 else [s.start]
            return [lambda: s.order(h), lambda: any(k == h for k, _ in s.stolen) or s.obey(last(s.orders, "to", h)), lambda: s.lie(h), lambda: s.hear_erased(last(s.erased, "by", h))]
        hd = R["hand"]
        if not hd or hd["id"] != x["id"] or s.r.random() < 0.08:
            return [s.hand]
        if s.r.random() < 0.05:
            return [s.load]
        rest = [h for i, h in enumerate(x["list"]) if i not in hd["reports"]]
        if not rest:
            if s.r.random() < 0.1:
                return [s.retire, s.void, s.order, s.order, s.retire] if s.r.random() < 0.5 else [s.void, s.order, s.order, s.tear, s.mend, s.finish]
            return [s.finish] if s.r.random() < s.eager else [s.backup, s.void, s.order, s.load, s.attack] if s.r.random() < 0.5 else [s.void, s.attack]
        h = s.r.choice(rest)
        if s.r.random() < 0.06:      # two openings, and the earlier handing is held back or left waiting
            first = lambda: s.take(next((m for m in s.hands[-4:] if m["to"] == h and m["e"] in s.h[h]["hello"]), None))
            return [lambda: s.hello(h), lambda: s.send(last(s.hellos, 0, h)), lambda: s.r.random() < 0.5 and first(), s.ask, s.hand, lambda: s.hello(h), lambda: s.send(last(s.hellos, 0, h)),
                    lambda: s.take(last(s.hands, "to", h)), lambda: s.begin(h), first, lambda: s.begin(h)]
        return [lambda: s.hello(h), lambda: s.r.random() < 0.3 and s.lie(h), lambda: s.send(last(s.hellos, 0, h)), lambda: s.take(last(s.hands, "to", h)), lambda: s.begin(h), lambda: s.keep(h), lambda: s.clear(h),
                lambda: s.lie(h), lambda: s.hear_stored(last(s.stored, "by", h))]

    MOVES = "give start hand send hear_stored hear_stored finish retire void void ask tear mend order hear_erased hear_erased destroy backup backup load hello take take begin keep clear obey obey restart relink relink attack attack lie".split()

    def test(s):
        s.expose()
        if any(i not in s.split[k]["exposed"] for k, i in s.known):
            raise Broken("shown")
        if s.end:
            num, sid, k = s.end
            g = s.split[k]
            if any(i not in g["exposed"] and not s.h[h]["dead"] and not s.has(h, num, sid, g["list"]) for i, h in enumerate(g["list"])):
                raise Broken("kept")

    def walk(s):
        s.reach = {h for h in range(HOSTS) if s.r.random() < 0.85}
        s.eager, noise, hold = s.r.choice((0.1, 0.5, 0.9)), s.r.choice((0.1, 0.25, 0.5)), s.r.choice((0.02, 0.1, 0.25))
        s.theft, s.churn = s.r.choice((0.1, 0.8)), s.r.choice((0, 0.4))
        weights = [s.r.random() ** 3 for _ in s.MOVES]
        for _ in range(STEPS):
            for act in [getattr(s, s.r.choices(s.MOVES, weights)[0])] if s.r.random() < noise or s.gone else s.course():
                if s.r.random() > hold:
                    act()
                    s.test()


def batch(job):
    drop, first, count = job
    out = dict(shown=0, runs=0, closed=0, kept=0, ended=0, moved=0)
    for seed in range(first, first + count):
        w = World(seed, drop)
        try:
            w.walk()
        except Broken as e:
            out[e.args[0]] += 1
        out["ended"] += w.gone
        out["moved"] += sum(g["handed"] for g in w.split) > 1
    return out


CASES = [((), None)] + [(tuple(d.split(", ")), want) for d, want in (
    ("ends at the counter", "shown closed kept"), ("a word raises the counter", "shown closed kept"), ("a new key drops reports", "closed"),
    ("holders on the list", "closed"), ("two of each split", "closed"), ("the void names the counter", "shown closed"), ("a mend drops reports", "closed"),
    ("earlier lists again", "closed"), ("the newest link", "closed"), ("the latest order", "closed"), ("a report counts for its void", "closed"),
    ("waiting bytes go", "shown closed"), ("open handings go", "shown closed"), ("the latest handing", "kept"), ("the list in a report", "kept"), ("one sid", "kept"),
    ("not void at the end", "kept"), ("no erasure on an old record", "kept"), ("retire after the last void", "kept"), ("the link key goes", "kept"),
    ("the copy passes", "kept"), ("the number of a handing", "runs"), ("one write for old and new bytes", "runs"), ("a word is true at its act", "kept"),
    ("the time of a word is its act", "kept"), ("a mend keeps no handing", "kept"), ("no key of a holder speaks as the owner", "kept"))]

if __name__ == "__main__":
    scale, good = int(sys.argv[1]) if len(sys.argv) > 1 else 1, True
    with get_context("fork").Pool(4) as pool:
        for drop, want in CASES:
            n = (64000 if want is None else 8000) // scale
            parts = pool.map(batch, [(drop, k * (n // 8), n // 8) for k in range(8)])
            t = {k: sum(p[k] for p in parts) for k in parts[0]}
            broke = [k for k in ("shown", "runs", "closed", "kept") if t[k]]
            ok = bool(broke) == bool(want) and set(broke) <= set((want or "").split())
            good &= ok
            print("%s  %s: %d histories, %d ended, %d with two splits or more; broken: %s" % ("ok  " if ok else "FAIL", "without: " + ", ".join(drop) if drop else "all rules", n, t["ended"], t["moved"], ", ".join("%s %d" % (k, t[k]) for k in broke) or "none"), flush=True)
    sys.exit(0 if good else 1)
