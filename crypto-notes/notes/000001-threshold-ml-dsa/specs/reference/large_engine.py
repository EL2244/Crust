"""A second program for the engine for large groups. It follows specs/large-engine.md, sections 1 to 8, plays all holders
and the coordinator on points and bytes, forms every output line of a vector file from its inputs, and compares.
Use: python3 large_engine.py FILE [LABEL ...]"""
import hashlib
import re
import sys
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from large_engine_batch import *

RING = dict(zip(("bits", "2^17", "2^64", "q", "2^104"), RINGS))
SHAPE = {"lanes": 0, "whole": 1, "equal": 2, "single-lanes": 3, "single-whole": 4, "single-plain": 5, "trace-zero": 6, "plain": 300, "level": 301}
class Stream:
    def __init__(s, word): s.hash, s.at = hashlib.shake_256(word.encode()), 0
    def read(s, n): s.at += n; return s.hash.digest(s.at)[s.at - n:]
def bytes_of(word, n, j=None): return bytes(n) if word == "zeros" else Stream(word if j is None else f"{word}/{j}").read(n)
def short(x): return hashlib.shake_256(x).hexdigest(4)
def pair(x): return f"{len(x)}:{short(x)}" if x else "0"
def shape_of(word): return LOW + int(word[4:]) if word.startswith("low-") else SHAPE[word]

def change(rule, at, strings):
    if rule and (rule := [int(x) for x in rule.split("/")])[0] == at:
        _, j, i, x = rule; s = strings[j]
        strings[j] = s[:i] + bytes([s[i] ^ x]) + s[i + 1:] if i < len(s) else s + bytes([x])
    return strings
def step(holder, reply):  # what a holder does with a reply: its word, and its next message or its result
    try: return "next", holder.send(reply)
    except StopIteration as end: return "pass", end.value
    except Refused as refusal: return refusal.args[0], None
def play(holders, coordinator, words, out, digest=None, always=False):
    """All rounds. It gives the results of the holders if all pass."""
    next(coordinator); at, replies = 0, [None] * len(holders)
    while True:
        done = [step(h, x) for h, x in zip(holders, replies)]
        refused, last = any(w not in ("next", "pass") for w, _ in done), all(w == "pass" for w, _ in done)
        if refused or last and always: out.append(f"ends {at} = " + " ".join("pass" if w == "next" else w for w, _ in done))
        if refused or last: return None if refused else [x for _, x in done]
        at += 1; sent = change(words.get("alter"), at, [x for _, x in done])
        try: replies = list(coordinator.send(sent))
        except Refused as refusal: out.append(f"round {at} = sent {pair(b''.join(sent))} replies {refusal.args[0]}"); return None
        out.append(f"round {at} = {digest() if digest else ''}sent {pair(b''.join(sent))} replies {pair(b''.join(replies))}")
        change(words.get("bend"), at, replies)

def terms(w): return Terms(*map(int, w["terms"].split("/")), *((map(int, w["members"].split(",")), int(w["slots"])) if "members" in w else ()))
def stored(results, out):
    if results: out += [f"name = {results[0][4:20].hex()}", "stored = " + " ".join(map(pair, results))]; k = Keys(results[0]).terms; return (k.M, k.f, k.k), results
def on(w, known): args, keys = known[w["on"]]; t = Terms(*args); return t, [Keys(keys[j]) for j in t.members]
def set_up(w, calls, known, out):
    t = terms(w); seeds = [bytes_of(w["kem"], 64, 0 if str(j) == w.get("twin") else j) for j in range(t.M)]
    eks = [ml_kem.KeyGen_internal(s[:32], s[32:])[0] for s in seeds]
    if "spoil" in w: eks[int(w["spoil"])] = b"\xff\xff" + eks[int(w["spoil"])][2:]
    out.append(f"holders = {H('holders', b''.join(eks))[:16].hex()}")
    holders = [pair_holder(t, j, seeds[j], eks, bytes_of(w["fresh"], 64, j)) for j in range(t.M)]
    return stored(play(holders, pair_coordinator(t), w, out), out)
def groups(w, calls, known, out):
    t, keys = on(w, known)
    return stored(play([group_holder(t, k, bytes_of(w["fresh"], 64, k.j)) for k in keys], group_coordinator(t), w, out), out)
def part(w, calls, known, out):
    args, keys = known[w["on"]]; args = (*args[:3], tuple(map(int, w["members"].split(","))), int(w["slots"])); t = Terms(*args)
    def admit(k): Keys(k).admit(t); return; yield
    takes = [step(admit(k), None)[0] for k in keys]; out.append("takes = " + " ".join(takes))
    if "pass" in takes: out.append(f"terms = {t.bytes().hex()}")
    return args, keys
def layer(w, calls, known, out):
    t, keys = on(w, known); out.append("keys = " + " ".join(pair(k.layer(t, bytes_of(w["kid"], 64))) for k in keys))
def lists(w, calls, known, out):
    t, keys = on(w, known); points, slots = [], []
    parts = [(RING[r], int(c), int(d)) for r, c, d in (x.split("/") for x in w["parts"].split(","))]
    for i, (r, count, d) in enumerate(parts):
        n = d + 1 + ("above" in w)
        points.append(r.mm(r.lagrange(t.points(r, range(n)), t.points(r)), r.planes(Stream(f"{w['points']}/{i}"), n * r.w, count)).reshape(t.M, r.w, -1))
    holders = [list_holder(t, k, bytes_of(w["name"], 64), parts, [x[j] for x in points]) for j, k in enumerate(keys)]
    play(holders, list_coordinator(t, parts, slots), w, out, always=True)
    if slots: out.insert(1, "slots = " + " ".join(map(pair, slots)))

def build(t, w, calls):
    """The plan, the named vectors and the inputs (vector, word) of given and chosen wires."""
    p, names, lifts, inputs = Plan(t, "on-groups" in w, "by-values" in w), {}, {}, []
    def vector(x): return names[x] if x[0] != "#" else p.vectors[int(x[1:])] if int(x[1:]) < len(p.vectors) else None
    def form(items):
        star = [(int(s[3]), int(s[4]), vector(s[1]), vector(s[2])) for x in items if (s := re.fullmatch(r"star\((.+),(.+),(.+),(.+)\)", x))]
        linear = [vector(x) for x in items if not re.search("[*(]", x)]
        return [tuple(map(vector, x.split("*"))) for x in items if "*" in x], linear[0] if linear else None, star[0] if star else None
    for left, (call, *a) in calls:
        if call == "source": v = p.source(RING[a[0]], shape_of(a[1]), int(a[2]))
        elif call == "given": v = p.given(RING[a[0]], shape_of(a[1]), int(a[2])); inputs.append((v, a[-1]))
        elif call == "chosen": v = p.chosen(RING[a[0]], shape_of(a[1]), int(a[2]), int(a[3])); inputs.append((v, a[4]))
        elif call == "sum": v = p.sum(int(a[0]), [(vector(x), int(k)) for k, x in (x.split("*") for x in a[1:])])
        elif call == "part": v = p.part(vector(a[0]), int(a[1]), int(a[2]))
        elif call == "join": v = p.join([vector(x) for x in a])
        elif call == "pick":
            first, by, count, c, n = map(int, a[1:])
            v = p.pick(vector(a[0]), [(first + by * i) % n for i in range(count)], [c > 0 and i % c == 0 for i in range(count)])
        elif call == "cast": v = p.cast(vector(a[0]))
        elif call == "gate": v = p.gate(*form(a))
        elif call == "values":
            kind, _, more = a[0].partition("-")
            v = p.values(kind, int(more) if more.isdigit() else more and shape_of(more), *form(a[1:]))
        elif call == "lift": lifts[left] = x = p.lift(RING[a[0]], int(a[1]), int(a[2]), *form(a[3:])); v = x.parity
        else: v = p.weigh(lifts[a[0]], int(a[1])) if call == "weigh" else p.factors(lifts[a[0]])
        names.update(zip(left.split(","), v if isinstance(v, tuple) else [v]))
    return p.finish(), names, inputs
def program(w, calls, known, out, t=None):
    try: built = build(t or terms(w), w, calls)
    except Refused as refusal: out.append(f"plan = {refusal.args[0]}"); return None
    out.append(f"plan = {built[0].digest[:16].hex()} rounds {built[0].rounds}")
    return built if t else None
def batch(w, calls, known, out):
    t, keys = on(w, known); p, names, inputs = program(w, calls, known, out, t)
    kid, body, mine = bytes_of(w["kid"], 64), w["body"].encode(), [{} for _ in keys]
    for v, word in inputs:
        r, B = v.r, basis(t, v.r, v.shape)
        if "." in word: points = [known[word.split(".")[0]][word.split(".")[1]][k.j] for k in keys]
        elif v.how[0] == 2: points = [r.planes(Stream(f"{word}/{k.j}"), B.shape[1], v.count) for k in keys]
        else:
            s = Stream(word); through = np.concatenate([r.mm(B, r.planes(s, B.shape[1], v.count)), r.planes(s, t.f * r.w, v.count)])
            points = r.mm(r.lagrange(t.slots(r, len(B) // r.w) + t.points(r, range(t.f)), t.points(r)), through).reshape(t.M, r.w, -1)
        for j in range(t.M): mine[j][v.no] = points[j]
    new = [bytes_of(w["salts"], 64, k.j) for k in keys]
    request = kid + keys[0].setup + le(len(body), 4) + body + b"".join(salt(k, kid, x) for k, x in zip(keys, new))
    out.append(f"request = {pair(request)} rid {H('name', p.digest + request)[:16].hex()}")
    requests, state = change(w.get("bend"), 0, [request] * t.M), Record()
    later = lambda j: lambda at: keys[j + (f"{at}/{j}" == w.get("swap"))]  # the keys that the caller hands in for the reply of a round
    holders = [holder(p, k, kid, new[j], requests[j], bytes_of(w["own"], 32, k.j), bytes_of(w["notes"], 32, k.j), mine[j], later(j)) for j, k in enumerate(keys)]
    results = play(holders, coordinator(p, request, state), w, out, lambda: f"g {state.g[:4].hex()} ")
    if results:
        assert all(g == state.g for g, _ in results)
        out.append(f"last = {state.g[:16].hex()}")
        if "numbers" in w: out.append("numbers = " + ",".join(str(no) for no in results[0][1] if no < 64))
        out.append("points = " + " ".join(f"{n}:{short(b''.join(listed(v.r, x[v.no]) for _, x in results))}" for n, v in names.items()))
        return {n: {k.j: x[v.no] for k, (_, x) in zip(keys, results)} for n, v in names.items()}

def run(case, known, tables):
    kind, label, words, calls = case; out = []
    set_tables(*tables)
    state = {"set-up": set_up, "groups": groups, "part": part, "layer": layer, "list": lists, "program": program, "batch": batch}[kind](words, calls, known, out)
    return [f"{label} {x}" for x in out], state
def read(path):
    cases, tables, lines = [], {}, []
    for line in open(path).read().splitlines():
        if line.startswith("#") or not line: continue
        if not line[0].islower(): lines.append(line); continue
        (kind, label), (_, *rest) = line.split()[:2], line.split()[2:]
        if kind == "table": tables[label] = [int(x, 16) for x in rest]
        elif kind == "call": cases[-1][3].append((label, rest))
        elif kind != "about":
            flags = [x for x in rest if x in ("on-groups", "by-values", "numbers")]; rest = [x for x in rest if x not in flags]
            cases.append((kind, label, dict(zip(rest[::2], rest[1::2])) | dict.fromkeys(flags), []))
    return cases, (tables["in"], tables["out"]), lines
def needs(case): return {case[2].get("on")} - {None} | {a[-1].split(".")[0] for _, a in case[3] if a[0] == "given" and "." in a[-1]}

def main(path, *labels):
    cases, tables, lines = read(path); wanted = set(labels)
    for case in cases[::-1]:
        if case[1] in wanted: wanted |= needs(case)
    if labels: cases, lines = [c for c in cases if c[1] in wanted], [x for x in lines if x.split()[0] in wanted]
    known, formed, waiting, running = {}, {}, list(cases), {}
    with ProcessPoolExecutor(3) as pool:
        while waiting or running:
            for case in [c for c in waiting if needs(c) <= known.keys()]:
                waiting.remove(case); running[pool.submit(run, case, {x: known[x] for x in needs(case)}, tables)] = case[1]
            for done in wait(running, return_when=FIRST_COMPLETED).done: label = running.pop(done); formed[label], known[label] = done.result()
    mine = [x for c in cases for x in formed[c[1]]]
    differ = [(a, b) for a, b in zip(lines + ["(none)"] * len(mine), mine + ["(none)"] * len(lines)) if a != b]
    for a, b in differ[:5]: print(f"file:   {a}\nformed: {b}")
    print(f"{len(cases)} cases, {len(lines)} lines in the file, {len(mine)} formed, {len(differ)} differ")
    return int(bool(differ) or not lines)

if __name__ == "__main__": sys.exit(main(*sys.argv[1:]))
