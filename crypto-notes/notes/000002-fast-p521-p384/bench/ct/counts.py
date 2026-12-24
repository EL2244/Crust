#!/usr/bin/env python3
"""counts.py > results/counts.txt: the counts and ranges that README.md and chapter 13 quote, from the files of results/."""
import collections, csv, math, os, statistics

R = os.path.dirname(os.path.abspath(__file__)) + "/results/"
read = lambda f: list(csv.DictReader(l for l in open(R + f) if l[0] != "#"))
verdicts = lambda rows: dict(sorted(collections.Counter(r["verdict"].split(",")[0] for r in rows).items()))
two = lambda x: f"{float(f'{x:.2g}'):g}"
span = lambda v: f"{two(min(v))} to {two(max(v))}" if v else "-"
limits = lambda rows, ops, key="operation", at="limit_shift": [float(r[at]) for r in rows if r[key] in ops and r[at] not in ("", "inf")]
KEYED = ("ecdh_key", "ecdh_fixed_key")
flagged = lambda rows: f"{sum('finer test flagged' in r['note'] for r in rows)} of {sum(bool(r['finer_limit']) for r in rows)} series flagged"
def best(rows):  # a build that ran twice counts with its smaller limit
    b = {}
    for r in rows:
        k = tuple(r.get(c) for c in "processor compiler setting field level curve operation switch".split())
        if r["limit_shift"] and (k not in b or float(r["limit_shift"]) < float(b[k]["limit_shift"])):
            b[k] = r
    return list(b.values())
cores = lambda rows: {(p, " and ".join(sorted({r["host"] for r in rows if r["processor"] == p}))): 0 for p in (r["processor"] for r in rows)}

print("# C and Rust: rows, verdicts, series of the finer test")
small = read("small.csv")
kinds = {"assembly": [r for r in small if r["field"] != "portable"], "with a routine": [r for r in small if r["routine"]], "portable": [r for r in small if r["field"] == "portable"]}
for name, x in {"all": small, **kinds}.items():
    print(" ", name, len(x), verdicts(x), flagged(x), "| by switch", dict(collections.Counter(r["switch"] for r in x)))
print("routines timed:", *sorted({r["routine"] for r in small} - {""}))
print("passes without a limit for late calls or a scatter:", sum(r["verdict"].startswith("pass,") for r in small), "; of these ECDH on random points:", sum(r["verdict"].startswith("pass,") and r["operation"] in ("ecdh", "ecdh_key") for r in small))
print("# by core, limits without a switch for signing / ECDH from the first use of the key: selected backend | other assembly | portable; then all calls in all builds, the inversions alone aside")
for p in [*cores(small), None]:
    x = [r for r in best(small) if r["switch"] == "none" and (not p or p[0] == r["processor"])]
    parts = [r for r in x if r["setting"] == "selected"], [r for r in x if r["setting"] not in ("selected", "portable")], [r for r in x if r["setting"] == "portable"]
    print(" ", *p or ["all"], *(f"| {span(limits(y, ('ecdsa_sign',)))} / {span(limits(y, KEYED))}" for y in parts), "| all", span([float(r["limit_shift"]) for r in x if r["operation"][-4:] != "_inv"]))
print("# the same by operation, over all cores: assembly | portable")
for op in sorted({r["operation"] for r in small}):
    print(" ", op, *(f"| {len([r for r in kinds[k] if r['operation'] == op])} rows, {span(limits([r for r in best(kinds[k]) if r['switch'] == 'none'], (op,)))}" for k in ("assembly", "portable")))
x = [r for r in kinds["assembly"] if r["processor"] in ("Zen 3", "Zen 4")]
print("Zen 3 and 4, assembly:", flagged(x), "limits", span(limits(x, [r["operation"] for r in x], at="finer_limit")))
for r in small:
    if not r["verdict"].startswith("pass") or "finer test flagged" in r["note"]:
        print("   ", *r.values())

print("\n# Go: rows, controls, verdicts; by core, limits for signing, key generation, ECDH with stored tables, ECDH from the pin on: the field in use without a switch, under the hook, the portable field")
go = [r for r in read("go.csv") if r["field"] != "control"]
print(len(go), len(read("go.csv")) - len(go), verdicts(go), flagged(go))
four = lambda y: " / ".join(span(limits(y, o)) for o in (("sign", "ecdsa_sign"), ("key_draw", "mul_base"), ("ecdh_with",), KEYED))
for p in [*cores(go), None]:
    x = [r for r in best(go) if (not p or p[0] == r["processor"])]
    print(" ", *p or ["all"], "|", four([r for r in x if r["switch"] == "none" and r["field"] != "portable"]), "|", four([r for r in x if r["switch"] != "none" and r["field"] != "portable"]),
          "|", four([r for r in x if r["field"] == "portable" and r["switch"] == "none"]), "| whole", span(limits(x, ("ecdh",))))
for r in go:
    if not r["verdict"].startswith("pass") or "finer test flagged" in r["note"]:
        print("   ", *r.values())

print("passes without a limit for late calls or a scatter:", sum(r["verdict"].startswith("pass,") for r in go), "; of these ECDH on random points:", sum(r["verdict"].startswith("pass,") and r["operation"] in ("ecdh", "ecdh_key", "ecdh_peer") for r in go))
print("cores with a build for x86-64-v3:", len({r["processor"] for r in go if r["level"] == "v3"}), "; all calls in all builds without a switch:", *(f"{p} {span([float(r['limit_shift']) for r in best(go) if r['processor'] == p and r['switch'] == 'none' and not r['operation'].endswith(('_inv', '_mul'))])};" for p, _ in cores(go)))
print("ecdh_peer:", verdicts(x := [r for r in go if r["operation"] == "ecdh_peer"]), span(limits(x, ("ecdh_peer",))))
print("\n# Zen 5 by two clocks (clocks-zen-5.csv): verdicts, limits")
for k in dict.fromkeys((r["backend"][:2], r["operation"][-3:], r["processor"], r["run"]) for r in read("clocks-zen-5.csv")):
    x = [r for r in read("clocks-zen-5.csv") if (r["backend"][:2], r["operation"][-3:], r["processor"], r["run"]) == k]
    print(" ", *k, verdicts(x), span([float(r["limit_shift"]) for r in x]))
print("controls.csv, clean:", verdicts([r for r in read("controls.csv") if r["control"] == "clean"]))
for c in ("reload_plain", "reload_indexed"):
    print(" ", c, *(f"| {p}: {verdicts(x)}" for p in ("Ice Lake", "Zen 4", "Zen 5") for x in [[r for r in read("controls.csv") if (r["control"], r["processor"]) == (c, p)]]))
print("# plain loads on Ice Lake (no-index.csv): rows, verdicts, limits")
for k in dict.fromkeys((r["build"], r["adapter"][:3], r["run"]) for r in read("no-index.csv")):
    x = [r for r in read("no-index.csv") if (r["build"], r["adapter"][:3], r["run"]) == k]
    print(" ", *k, len(x), verdicts(x), span([float(r["limit_shift"]) for r in x]))

print("\n# long series (stale.csv): series that differ of all, processes, wide, following a byte of the input; limits; largest difference; the steps of those that follow; their number by chance")
# For normal times unrelated to the 256 inputs, a test of stale.py exceeds 5 when a correlation exceeds 5/16; it makes 17 tests on each byte.
density = lambda a: sum((1 - r * r) ** 126 for r in (a + (1 - a) * (i + 0.5) / 1e5 for i in range(10**5))) * (1 - a)
tail = density(5 / 16) / density(-1)
chance = lambda x: sum(int(r["processes"]) * 17 * (3 if "sign" in r["op"] else 1) * (66 if r["curve"] == "P-521" else 48) * tail for r in x)
groups = collections.defaultdict(list)
for r in read("stale.csv"):
    kind = r["backend"].split("-")[0] + (" portable" if "portable" in r["backend"] else " assembly")
    groups[r["processor"], kind, r["build"], r["switch"]].append(r)
for k, x in sorted(groups.items()):
    d = [r for r in x if float(r["z"]) > 4.5]
    calls = lambda y: len({(r["curve"], r["op"]) for r in y})
    print(" ", *k, "|", len(d), "of", len(x), f"({calls(d)} of {calls(x)} calls) |", *(sum(int(r[c]) for r in x) for c in ("processes", "wide", "follow")), "|", span([float(r["limit"]) for r in x]), "|",
          span([float(r["differ"]) for r in d]), "|", span([float(r[c]) for r in x for c in ("smallest", "largest") if r[c]]), "|", two(chance(x)))

print("processes", sum(int(r["processes"]) for r in read("stale.csv")), "following a byte", sum(int(r["follow"]) for r in read("stale.csv")), "most in a series", max(int(r["follow"]) for r in read("stale.csv")),
      "by chance", two(chance(read("stale.csv"))))
kept = [r for r in read("stale.csv") if r["build"] == "unchanged"]
for name, x in (("Go with IFMA on Zen 4", [r for r in kept if (r["processor"][:5], r["backend"]) == ("Zen 4", "go-ifma")]),
                ("Go elsewhere", [r for r in kept if r["backend"][:2] == "go" and (r["processor"][:5], r["backend"]) != ("Zen 4", "go-ifma")]),
                ("C and Rust, with no-rule.csv", [r for r in kept + read("no-rule.csv") if r["backend"][:2] != "go" and r["build"] == "unchanged"])):
    n, m = sum(int(r["follow"]) for r in x), chance(x)
    print(" ", name, sum(int(r["processes"]) for r in x), n, "by chance", two(m), "; so many or more with probability", two(1 - sum(math.exp(-m) * m**i / math.factorial(i) for i in range(n))))

go_series = [r for r in kept if r["backend"][:2] == "go"]
print("# Go by core, backend and switch, builds and hosts joined: series that differ of all; limits; differences; processes, those that follow a byte, in signing, by chance, sizes; those that vary, sizes, median limits")
print("  all", sum(float(r["z"]) > 4.5 for r in go_series), "of", len(go_series))
for k in sorted({(r["processor"].split(" (")[0], r["backend"], r["switch"]) for r in go_series}):
    x, y = ([r for r in rows if (r["processor"].split(" (")[0], r["backend"], r["switch"]) == k and "key first" not in r["processor"]] for rows in (go_series, read("within.csv")))
    d, sizes = [r for r in x if float(r["z"]) > 4.5], lambda rows: span([float(r[c]) for r in rows for c in ("smallest", "largest") if r[c]])
    print(" ", *k, "|", len(d), "of", len(x), "|", span([float(r["limit"]) for r in x]), "|", span([float(r["differ"]) for r in d]), "|", sum(int(r["processes"]) for r in x), sum(int(r["follow"]) for r in x),
          sum(int(r["follow"]) for r in x if "sign" in r["op"]), two(chance(x)), sizes(x), "|", sum(int(r["vary"]) for r in y), sizes(y), span([float(r["median_limit"]) for r in y]))

print("# a byte of the finished signature (stale-signature.txt): processes, those that follow, by chance (both directions)")
for s in ("none", "hook", "SSBD"):
    x = [l.split() for l in open(R + "stale-signature.txt") if f".{s}." in l]
    print(" ", s, sum(int(w[1]) for w in x), sum(int(w[2]) for w in x), two(sum(int(w[1]) * 17 * 2 * 2 * (66 if "P-521" in w[0] else 48) * tail for w in x)))

print("\n# the shared assembly with and without the rule on loaded words (no-rule.csv): series that differ of all, processes; limits; differences")
groups = collections.defaultdict(list)
for r in read("no-rule.csv"):
    core = r["processor"][:5]
    by = r["backend"].endswith("selected") and (core, r["curve"], r["op"][:4] == "ecdh") in (("Zen 3", "P-521", True), ("Zen 4", "P-384", False), ("Zen 5", "P-521", False)) and r["op"] != "ecdh_with"
    groups[core, "ECDH" if r["op"][:4] == "ecdh" else "key generation, signing", "routine" if by else "programs", r["build"], r["switch"]].append(r)
for k, x in sorted(groups.items()):
    d = [r for r in x if float(r["z"]) > 4.5]
    print(" ", *k, "|", len(d), "of", len(x), "|", sum(int(r["processes"]) for r in x), "|", span([float(r["limit"]) for r in x]), "|", span([float(r["differ"]) for r in d]))

print("\n# single processes (within.csv): series, processes, those that vary, reverse; median limits; sizes; shares by series, in percent; pooled where over its limit, limits of the others")
groups = collections.defaultdict(list)
for r in read("within.csv"):
    groups[r["processor"], r["backend"], r["switch"]].append(r)
for k, x in sorted(groups.items()):
    over = [r for r in x if float(r["pooled"]) > float(r["pooled_limit"])]
    print(" ", *k, "|", len(x), *(sum(int(r[c]) for r in x) for c in ("processes", "vary", "reverse")), "|", span([float(r["median_limit"]) for r in x]), "|",
          span([float(r[c]) for r in x for c in ("smallest", "largest") if r[c]]), "|", *(two(100 * int(r["vary"]) / int(r["processes"])) for r in x), "|",
          len(over), span([float(r["pooled"]) for r in over]), "|", span([float(r["pooled_limit"]) for r in x if r not in over]))

print("\n# marked-apple.txt: fast loads / calls for a key that does not store the word, and for one that does; by core, seed and DIT")
sums, part, core = collections.defaultdict(lambda: [0, 0, 0, 0]), "", ""
for line in open(R + "marked-apple.txt"):
    w = line.split()
    part, core = line[2:].strip() if line[0] == "#" else part, w[2] if line.startswith("cpu") else core
    for cell in line.split("|")[1:] if part and w and w[0] in ("n", "go") and "i=1" not in w else ():
        *how, a, b = cell.split()
        kind = {"marked": "C" + " portable" * part.endswith(" p"), "marked-rust": "Rust" + " portable" * part.endswith(" p"), "marked-go": "Go"}.get(part.split()[0], "Go without the tag") + " digits" * part.endswith(" d")
        seed = "" if part.endswith(" d") else "foreseen" if "i=0" in w or "A0" in how else "fresh"
        joined = kind[0] != "G"
        for s in [sums[core, k, seed, how[-1]] for k in [kind] + ["C and Rust"] * joined]:
            s[:] = [x + int(y) for x, y in zip(s, a.split("/") + b.split("/"))]
for k, s in sorted(sums.items()):
    print(*k, f"{s[0]}/{s[1]} {s[2]}/{s[3]}")

field = lambda b: {"1026": "mulx", "8194": "mulx"}.get(s := b.split("-")[1], s if s in ("mulx", "avx2", "portable") else "ifma")
for core in ("Granite Rapids", "Emerald Rapids", "Sapphire Rapids"):
    print(f"\n# pointer probe on {core}: links, runs, runs followed, calls with one, calls; strides with one; largest share; runs with a share over 20%")
    probe = collections.defaultdict(list)
    for r in read(f"aim-{core.lower().replace(' ', '-')}.csv"):
        how = "sweep" if r["stride"].startswith("sweep") else "trained" if r["stride"] else "untrained"
        probe[r["backend"], r["switch"], how].append(r)
        if r["backend"].startswith(("gcc", "clang", "rustc")):
            probe["all " + field(r["backend"]), r["switch"], how].append(r)
    for k, x in sorted(probe.items()):
        hit, calls = [r for r in x if int(r["followed"])], lambda rows: len({(r["backend"], r["curve"], r["operation"]) for r in rows})
        print(" ", *k, "|", x[0]["links"], sum(int(r["runs"]) for r in x), sum(int(r["followed"]) for r in x), calls(hit), calls(x), "|", *sorted({r["stride"] for r in hit}, key=lambda s: int(s) if s.strip("-").isdigit() else 0), "|", max(r["largest"] for r in x), "|", sum(int(r["often"] or 0) for r in x) if k[2] == "untrained" else "-")

print("\n# deeper sweeps on Granite Rapids (aim-places-granite-rapids.csv): processes, those with a run followed, largest share")
places = collections.defaultdict(list)
for r in read("aim-places-granite-rapids.csv"):
    places["Rust" if r["backend"][0] == "r" else "C", field(r["backend"]), r["switch"], r["stride"]].append(r)
for k, x in sorted(places.items()):
    print(" ", *k, "|", sum(int(r["links"]) for r in x), sum(int(r["often"]) for r in x), max(r["largest"] for r in x), "|", *(f"{r['often']}/{r['links']}" for r in x if int(r["often"])))

for core in ("Granite Rapids", "Emerald Rapids"):
    print(f"\n# longer trained runs on {core} (aim-longer-*.csv): processes, runs, runs followed, calls with one, calls; strides tried; with one; largest share, for random secrets")
    longer = collections.defaultdict(list)
    for r in read(f"aim-longer-{core.lower().replace(' ', '-')}.csv"):
        longer[r["calls"], r["backend"] if r["backend"] == "control" else field(r["backend"]), r["switch"]].append(r)
    for k, x in sorted(longer.items()):
        hit, calls, strides = [r for r in x if int(r["followed"])], lambda rows: len({(r["backend"], r["curve"], r["operation"]) for r in rows}), lambda rows: sorted({int(r["stride"]) for r in rows})
        print(" ", *k, "|", *(sum(int(r[c]) for r in x) for c in ("links", "runs", "followed")), calls(hit), calls(x), "|", *strides(x), "|", *strides(hit), "|", max(r["largest"] for r in x), max(r["largest_random"] for r in x))

for what, name in (("signing in longer processes", "longer-signing.csv"), ("the same without drainSlowly", "longer-signing-no-loops.csv"), ("signing with the same random bytes", "same-bytes.csv"), ("the same without drainSlowly", "same-bytes-no-loops.csv"), ("deterministic signing", "deterministic.csv"), ("the same without drainSlowly", "deterministic-no-loops.csv")):
    print(f"\n# {what} ({name}): series, those that differ, limits; processes, those that vary, limits; those that follow a byte, by chance")
    for k in sorted({(r["switch"], r["seconds"]) for r in read(name)}):
        x = [r for r in read(name) if (r["switch"], r["seconds"]) == k]
        print(" ", *k, "|", len(x), sum(float(r["z"]) > 4.5 for r in x), span([float(r["limit"]) for r in x]), "|", *(sum(int(r[c]) for r in x) for c in ("processes", "vary")),
              span([float(r["median_limit"]) for r in x]), "|", sum(int(r["follow"]) for r in x), two(chance(x) * 2 / 3))
print("# by classes, and the cycles of deterministic signing above those of signing with random bytes (deterministic-classes.csv)")
x = {tuple(r[c] for c in ("processor", "field", "level", "curve", "switch", "operation")): r for r in read("deterministic-classes.csv")}
for k, r in x.items():
    if k[-1] == "sign_nil":
        a, b = int(r["cycles"]), int(x[*k[:-1], "sign"]["cycles"])
        print(" ", *k[:-1], "|", r["verdict"], r["limit_shift"], "|", a, b, a - b, f"{100 * (a / b - 1):.1f}%")
