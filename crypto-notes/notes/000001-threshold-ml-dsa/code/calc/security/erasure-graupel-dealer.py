#!/usr/bin/env python3
"""Exhaustive search of the store of Graupel's dealer, for one deal: on plain writes, and under rules N4 and N5.

Run: python3 erasure-graupel-dealer.py        (seconds; exit code 0 if each case gives the claims listed in CASES)

Text: Table A of proofs/graupel.md, section 13; N4 and N5 of specs/graupel.md, section 13; faults as in section 1 of
proofs/erasure-hosts.md. An act is a list of writes. A crash leaves a prefix of them with the last one cut, and a load
may fail once.

On plain writes a part is absent (0), whole (1) or cut (2), and a cut part stands and fails for good. The parts are two
versions of the deal (a, b), its name, its entry in the list of voids, the key for the word void and the public string.
The end is one whole write. Two faults take this away: under lost, a cut write of a version may leave secret bytes that
no name finds, and under cut-end the end is a list of writes, the string first.

Under N5 the deal, the name beside it with the mark ending, and the key are records. A record is read by parts (a) to (c)
of the lemma on records: after a cut both versions lie in its rooms, it serves nothing until a start has read it, and
the start keeps one of them and clears the other.

Claims. LEFT: the string leaves while a secret byte of the deal lies in the store. VOID: the dealer says void on a deal
whose string leaves, before or after, itself or, once the string has left, through a reader of its store. STUCK: all
have reported, nothing is void, the end is cut, and with no further fault some outcome of the starts bars the string. GONE: a string that
has served is removed. Under unread nobody reads the dealer. The last four cases drop one clause of N4 or N5 each.
Left out: values, marks by number, several deals, counts, backups, bytes that load and are not durable, the
lifting of the mark, the end of the key after a void, and reports that do not come again.
"""
import sys
def explore(start, moves, claims, left, listed):
    def reach(x):  # the states that follow with no fault and no give-up
        seen, todo = {x}, [x]
        while todo:
            for n, z in moves(todo.pop(), False):
                if n != "give up" and z not in seen: seen.add(z); todo.append(z)
        return seen
    def can_leave(x): return all(any(map(left, reach(y))) for y in reach(x))
    back, todo, found = {start: None}, [start], {}
    for x in todo:
        for n, y in moves(x):
            if n.startswith("end cut") and "STUCK" not in found and not listed(x) and not can_leave(y): found["STUCK"] = (x, n)
            if y not in back: back[y] = (x, n); todo.append(y)
        for k in claims(x): found.setdefault(k, (x, None))
    def path(x, last):
        out = [last] if last else []
        while back[x]: x, n = back[x]; out.append(n)
        return "; ".join(reversed(out))
    return len(back), {k: path(*v) for k, v in found.items()}

P = dict(a=0, b=1, name=2, void=3, key=4, string=5, lost=6)
def plain(rules, crashes, fails):
    n4 = "N4" in rules
    clear = [("a", 0), ("b", 0)]
    voiding = [("void", 1)] + clear + [("name", 0)]
    def loads(s, part, f):  # outcomes (loaded, fails left)
        if s[P[part]] != 1: return [(False, f)]
        return [(True, f)] + ([(False, f - 1)] if f else [])
    def deal(s, f):  # the open deal loads if exactly one version stands and it loads
        stand = [v for v in "ab" if s[P[v]]]
        return loads(s, stand[0], f) if len(stand) == 1 else [(False, f)]
    ending = [("key", 0)] * n4 + [("string", 1)] + clear + [("name", 0)] if "cut-end" in rules else [("END", 1)]
    def acts(s, up, begun, sent, f):  # (name, writes, output, fails left)
        if not up:
            for named, f1 in loads(s, "name", f):
                for listed, f2 in loads(s, "void", f1):
                    for strung, f3 in loads(s, "string", f2):
                        w = []
                        if strung or listed or s[P["name"]] and not named: w = clear + [("name", 0)]
                        elif s[P["a"]] and s[P["b"]]: w = voiding
                        yield "start", w, "up", f3
            return
        if not begun: yield "deal", [("key", 1)] * n4 + [("name", 1), ("a", 1)], "begun", f
        if s[P["name"]]:
            for ok, f1 in deal(s, f):
                old, new = ("a", "b") if s[P["a"]] else ("b", "a")
                if not ok: yield "step fails", voiding, None, f1; continue
                yield "send", [(new, 1), (old, 0)], "sent", f1
                yield "give up", voiding, None, f1
                if sent: yield "end", ending, None, f1
        for ok, f1 in loads(s, "string", f):
            if ok: yield "show", [], "left", f1
        for listed, f1 in loads(s, "void", f):
            if not listed: continue
            if n4:
                if s[P["key"]] == 1 and not (s[P["a"]] or s[P["b"]] or s[P["string"]]): yield "say void", [], "void", f1
            else:
                for d, f2 in deal(s, f1):
                    for g, f3 in loads(s, "string", f2):
                        if not d and not g: yield "say void", [], "void", f3
    def write(s, part, v, cut):
        s = list(s)
        if part == "END":
            if not cut:
                s[P["string"]], s[P["a"]], s[P["b"]], s[P["name"]] = 1, 0, 0, 0
                if n4: s[P["key"]] = 0
            return [tuple(s)]
        if not cut: s[P[part]] = v; return [tuple(s)]
        if s[P[part]] == v == 0 or part in ("name", "key"): return [tuple(s)]  # name and key: whole or not at all
        s[P[part]] = 2; out = [tuple(s)]
        if part in ("a", "b") and v == 1 and "lost" in rules: s[P[part]], s[P["lost"]] = 0, 1; out.append(tuple(s))
        return out
    def moves(x, faults=True):
        s, up, begun, sent, left, said, c, f = x
        if left and "unread" not in rules and (not n4 or s[P["key"]] == 1): yield "a reader says void", (s, up, begun, sent, left, 1, c, f)
        if up and c and faults: yield "crash", (s, 0, begun, sent, left, said, c - 1, f)
        for name, w, out, f1 in acts(s, up, begun, sent, f if faults else 0):
            f1 = f1 if faults else f
            t = s
            for part, v in w:
                if c and faults:
                    for u in write(t, part, v, True): yield name + " cut at " + part, (u, 0, begun or name == "deal", sent, left, said, c - 1, f1)
                t = write(t, part, v, False)[0]
            yield name, (t, 1, begun or out == "begun", sent or out == "sent", left or out == "left", said or out == "void", c, f1)
    def claims(x):
        s = x[0]
        return ["LEFT"] * bool(x[4] and (s[P["a"]] or s[P["b"]] or s[P["lost"]])) + ["VOID"] * bool(x[4] and x[5])
    return explore(((0,) * 7, 1, 0, 0, 0, 0, crashes, fails), moves, claims, lambda x: x[4], lambda x: x[0][P["void"]])

R = dict(deal=0, name=1, key=2)
def records(rules, crashes, fails):
    # A record is (versions in its rooms, serves). The entry among the voids is 0, 1 or cut (2).
    mark, key = [("name", "ending")] * ("no-mark" not in rules), [("key", "none")] * ("key-stays" not in rules)
    ending = mark + ([("deal", "string")] + key if "key-last" in rules else key + [("deal", "string")])
    def loads(s, part, f):  # outcomes (version or None, fails left)
        v, serves = s[R[part]]
        return ([(v[0], f)] + ([(None, f - 1)] if f else [])) if serves else [(None, f)]
    def listed(e, f): return [(True, f)] + ([(False, f - 1)] if f else []) if e == 1 else [(False, f)]
    def acts(s, e, begun, sent, f):  # (name, writes, output, fails left)
        for part in ("name", "key"):
            if not s[R[part]][1]:
                for v in s[R[part]][0]: yield "start " + part, [(part, v, "keep")], None, f
        if not s[R["deal"]][1]:
            for v in s[R["deal"]][0]:
                for l, f1 in listed(e, f): yield "start deal", [("deal", v, "keep")] + [("deal", "void")] * (l and v == "open"), None, f1
            if "show-early" in rules and "string" in s[R["deal"]][0]: yield "show", [], "left", f
        if not begun and all(r[1] for r in s): yield "deal", [("name", "name"), ("key", "key"), ("deal", "open")], "begun", f
        if f:  # the deal fails, in a step or at a start
            for n, f1 in loads(s, "name", f - 1):
                if n == "name" or n == "ending" and not mark: yield "deal fails", [("void", 1), ("deal", "none")], None, f1
        for d, f1 in loads(s, "deal", f):
            if d == "open":
                yield "send", [("deal", "open")], "sent", f1
                yield "give up", [("void", 1), ("deal", "void")], None, f1
                if sent and s[R["name"]][1] and s[R["key"]][1]: yield "end", ending, None, f1
            for k, f2 in loads(s, "key", f1):
                if d == "string" and (k == "none" or k and "key-stays" in rules): yield "show", [], "left", f2
                for l, f3 in listed(e, f2):
                    if l and k == "key" and d in ("void", "none"): yield "say void", [], "void", f3
    def down(s): return tuple((v, 0) for v, _ in s)
    def moves(x, faults=True):
        s, e, begun, sent, left, said, served, c, f = x
        if left and "key" in s[R["key"]][0]: yield "a reader says void", (s, e, begun, sent, left, 1, served, c, f)
        if c and faults: yield "crash", (down(s), e, begun, sent, left, said, served, c - 1, f)
        for name, w, out, f1 in acts(s, e, begun, sent, f if faults else 0):
            f1 = f1 if faults else f
            t, g = list(s), e
            for part, v, *keep in w:
                if c and faults:
                    u, h = list(t), g
                    if part == "void": h = 2 if g != 1 else 1
                    elif not keep: u[R[part]] = (tuple(sorted({*u[R[part]][0], v})), 0)
                    yield name + " cut at " + part, (down(u), h, begun or name == "deal", sent, left, said, served, c - 1, f1)
                if part == "void": g = 1
                else: t[R[part]] = ((v,), 1)
            yield name, (tuple(t), g, begun or out == "begun", sent or out == "sent", left or out == "left", said or out == "void",
                         served or t[0] == (("string",), 1), c, f1)
    def claims(x):
        s = x[0]
        return ["LEFT"] * bool(x[4] and "open" in s[0][0]) + ["VOID"] * bool(x[4] and x[5]) + ["GONE"] * bool(x[6] and "string" not in s[0][0])
    return explore((((("none",), 1),) * 3, 0, 0, 0, 0, 0, 0, crashes, fails), moves, claims, lambda x: x[4], lambda x: x[1])

CASES = [(plain, "", {"VOID"}), (plain, "unread", {"VOID"}), (plain, "N4", set()), (plain, "N4 lost", {"LEFT"}), (plain, "N4 cut-end", {"LEFT"}),
         (records, "N4 N5", set()), (records, "N4 N5 show-early", {"LEFT"}), (records, "N4 N5 no-mark", {"GONE"}),
         (records, "N4 N5 key-stays", {"VOID"}), (records, "N4 N5 key-last", {"STUCK"})]
good = True
for search, rules, due in CASES:
    n, found = search(rules.split(), 4, 4)
    good &= set(found) == due
    print(f"{rules or 'neither rule'}: 4 crashes, 4 failed loads, {n} states: {' '.join(sorted(found)) or 'no claim breaks'}")
    for k in sorted(found): print(f"    {k}: {found[k]}")
sys.exit(0 if good else 1)
