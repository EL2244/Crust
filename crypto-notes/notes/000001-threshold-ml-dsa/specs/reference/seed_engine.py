#!/usr/bin/env python3
"""The engine on seeds in Python: a second program, written from the specifications and the vectors alone.
It covers sections 1 to 7 and 9 to 13 of seed-engine.md and section 1 of serac.md, frazil.md and moulin-on-coverings.md.
It plays all holders and the coordinator on points, with a coordinator that follows the rules, and it tests the rules by
which a party refuses terms, a family or a program. It leaves out firm programs, refusals (of requests, salts, stored
forms, dealt strings and messages out of turn), the duties of callers and signing layers, and erasure. It is slow and
not constant-time.
  python3 seed_engine.py VECTORS [LABEL ...] [--count]
forms each output line again (of these cases only, if labels follow), and --count shows how often each rare branch ran."""
import itertools, multiprocessing, os, sys, time, traceback
from seed_engine_rings import *
from seed_engine_keys import *
from seed_engine_calls import Engine, each, ints, letters, short, sized, traffic, word

def commas(xs): return ",".join(map(str, xs))

class Case:
    def __init__(s, kind, label, words, cases):
        s.kind, s.label, s.calls, s.expected, s.made, s.hashed = kind, label, [], [], None, "hashed" in words
        s.arg = dict(zip(words[::2], words[1::2]))
        read = [s.arg[k] for k in ("on", "family", "beside", "of") if k in s.arg] + [a.split("/")[0] for a in s.arg.get("attempts", "").split(",") if a]
        if kind == "terms": read = [c.label for c in cases if c.kind == "family"]
        s.needs = {c.label: c for c in cases if c.label in read}  # the latest earlier case under each label that it reads
    def closure(s): return {s}.union(*(c.closure() for c in s.needs.values()))

def keys_lines(s):
    yield "terms", s.terms[:19].hex()
    if s.covers: yield "covers", commas(s.covers)
    yield "name", s.name[:16].hex()
    yield "stored", each(k.stored for k in s.keys)
PROCESSES = {}
def sealing(a, N):
    if "lasting" not in a: return None, None
    return [word(a["lasting"], 32, j) for j in range(N)], [PROCESSES.setdefault((a["build"], j), Process(word(a["build"]))) for j in range(N)]
def terms(a, holders): return terms_of(int(a["N"]), int(a["f"]), int(a["slots"]), a["form"], holders)

def family_of(a):
    N, f, d = (int(a[k]) for k in ("N", "f", "d"))
    return covering(N, f, d, ints(a["members"])) if "members" in a else family_for_signers(N, f, d, ints(a["signers"]))
def serves(words, made):  # tests terms or a family, and builds no set-up
    a = dict(zip(words[::2], words[1::2]))
    try: family_of(a) if "d" in a else test_terms(int(a["N"]), int(a["f"]), int(a["slots"]), made.get(a.get("family")))
    except Stop as stop: return str(stop).split(":")[0]
    return "serves"

def run_case(c):  # yields the names and values of the output lines
    a, made = c.arg, {label: x.made for label, x in c.needs.items()}
    on = made.get(a.get("on"))
    if c.kind == "family":
        s = c.made = family_of(a)
        if s.signers: yield from (("members", commas(s.members)), ("signed", commas(s.signed)))
        yield "digest", s.digest[:16].hex()
    elif c.kind == "deal":
        s = c.made = deal(terms(a, word(a["holders"])), letters(a["dealer"]), word(a["seed"]), made.get(a.get("family")))
        yield from (("origin", s.origin[:17].hex()), ("strings", each(k.string for k in s.keys)))
        yield "receipts", short(b"".join(digest("dealt-report", k.string) for k in s.keys))
        yield from keys_lines(s)
    elif c.kind == "seal":
        s = c.made = seal_dealt(made[a["of"]], *sealing(a, made[a["of"]].N))
        yield from keys_lines(s)
    elif c.kind == "set-up":
        first = made.get(a.get("beside"))
        N = first.N if first else int(a["N"])
        kem = None if first else [word(a["kem"], 64, j) for j in range(N)]
        t = first.terms if first else terms(a, digest("holders", b"".join(kem_keys(d)[0] for d in kem)))
        s = c.made = set_up(t, [word(a["fresh"], 64, j) for j in range(N)], kem, made.get(a.get("family")), first, *sealing(a, N))
        for r in sorted(s.log): yield f"message {r}", traffic(*s.log[r])
        yield from keys_lines(s)
    elif c.kind == "holder":
        j, shares = int(a["holder"]), origin_of(letters(a["dealer"]) if "dealer" in a else None)
        yield "report", sized(word(a["kid"]) + word(a["tr"]) + on.holders + on.name + on.origin + shares + letters(a["profile"]))
        yield "pair", on.pair(j, int(a["other"]), a["label"], letters(a["input"])).read(16).hex()
        if "share" in a:
            yield "own", F(on.keys[j].kept, "own", le(1, j) + on.name + word(a["share"])).read(16).hex()
            yield "private", F(on.keys[j].kept, "private", le(1, j) + on.name + word(a["rid"]) + letters(a["place"])).read(16).hex()
    elif c.kind == "pieces":
        seeds, pairs = on.keys[int(a["holder"])].seed, lambda w: [map(int, x.split("/")) for x in w.split(",")]
        st = [long_stream(seeds[V], "release", on.name, V, word(a["name"]), "Keccak" if c.hashed else on.form) for V in sorted(seeds)]
        yield "blocks", each(b"".join(x.blocks(first, n) for first, n in pairs(a["blocks"])) for x in st)
        yield "spares", commas(x.spare(at, Q) for x in st for at in ints(a["spares"]))
        yield "modulo", commas(x.spare(at, m) for x in st for m, at in pairs(a["modulo"]))
    elif c.kind == "terms":
        yield "ends", " ".join(serves(line.split(), made) for _, line in c.calls)
    elif c.kind == "programs":
        yield "ends", " ".join(Engine.starts(c, on, program) for _, program in c.calls)
    else:
        c.made = Engine(c, on, made)
        yield from c.made.lines_out()

def form_lines(group):  # runs cases in order, and gives the lines that each one formed
    out = []
    COUNT.clear()
    for i in group:
        c, lines, t = CASES[i], [], time.time()
        try:
            for name, value in run_case(c): lines.append(f"{c.label} {name} = {value}")
        except Exception:
            lines.append(f"{c.label} stopped = " + traceback.format_exc(-2))
        out.append((i, lines, time.time() - t))
    return out, dict(COUNT)

CASES = []
def main(path, *rest):
    for line in open(path):
        head, _, tail = line.rstrip("\n").partition(" = ")
        if line.startswith("#") or head.startswith("about "): continue
        if line.startswith("call "): CASES[-1].calls.append((head.split()[1:], tail))
        elif head[0].islower(): CASES.append(Case(*head.split(), tail.split(), CASES))
        else: CASES[-1].expected.append(line.rstrip("\n"))
    wanted, late = set(rest) - {"--count"}, ("draw", "batch", "run")
    if unknown := wanted - {c.label for c in CASES}: sys.exit("no case is named " + " ".join(sorted(unknown)))
    chosen = set().union(*(c.closure() for c in CASES if not wanted or c.label in wanted or "lasting" in c.arg))
    results, count = form_lines([i for i, c in enumerate(CASES) if c in chosen and c.kind not in late])
    groups = []
    for i, c in enumerate(CASES):  # salts are drawn in the order of the file, and a run follows its batches in one process
        if c.kind == "batch" and c.needs[c.arg["on"]].made: c.salts = Engine.salts(c.arg, c.needs[c.arg["on"]].made)
        if c in chosen and c.kind in late:
            read = [g for g in groups if any(CASES[k] in c.needs.values() for k in g)]
            groups = [g for g in groups if g not in read] + [sorted(sum(read, [])) + [i]]
    total = collections.Counter(count)
    with multiprocessing.get_context("fork").Pool(min(4, os.cpu_count())) as pool:
        for out, count in pool.imap_unordered(form_lines, groups):
            results += out
            total.update(count)
    bad = 0
    for i, lines, t in sorted(results):
        c = CASES[i]
        differ = [(a, b) for a, b in itertools.zip_longest(c.expected, lines) if a != b]
        bad += bool(differ) or not lines
        print(f"{c.kind} {c.label}: {len(c.expected)} lines, {f'{len(differ)} differ' if differ else 'all agree'} ({t:.1f} s)")
        for a, b in differ[:2]: print(f"  file:   {a}\n  formed: {b}")
        if len(differ) > 2 and " stopped = " in lines[-1]: print(lines[-1])
    if "--count" in rest: print(*(f"{n:9} {k}" for k, n in sorted(total.items())), sep="\n")
    print(f"{bad} cases differ" if bad else "all lines agree", f"({len(results)} of {len(CASES)} cases)")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
