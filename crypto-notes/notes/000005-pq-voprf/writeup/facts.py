"""The numbers, formulas and tables of the paper and the documents, from lean.json, params/, bench/, results/ and the tree."""
import json, re, runpy, subprocess, sys
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from math import ceil, floor, inf, log2, pi
from lean import J, NS, SUITE, Rec, find, missing, reach, tex, value
from repo import CLAIMS, HERE, LEAN, PAR, ROOT, S, decls, expand, numerals, quoted, resolve

values, tables = {}, {}
down = lambda x: f"{floor(x * 10 + 1e-9) / 10:.1f}"

# Formulas: f.NAME is the right-hand side of a definition, or a bound or condition of a claim.
n = dict(zip("hash key upkeep eval value check session close load start finish".split(),
             r"\qH u q_{\mathsf{U}} \qE q_{\mathsf{D}} \qV q_{\mathsf{W}} q_{\mathsf{C}} q_{\mathsf{L}} \qS \qF".split()))
sym = {f"n.{k}": v for k, v in n.items()} | {"k.K": r"\Kl", "1 / 2 ** k.b": r"\eps{ses}", "1 / 2 ** k.e": r"\pmax", "adv": r"\Adv{hard}",
    "T": "T", "u": "u", "q": "n'", "h": r"\hat T", "s": r"\hat T'", "w": "j", "e": r"\bar q", "a": r"\Adv{hard}", "a1": r"\Adv{hard}_1", "a2": r"\Adv{hard}_2",
    "p": r"\varpi", "g": r"c_{\mathrm{sq}}", "R": r"\rej", "N": r"\Tphi", "m": r"\nout", "S.Params_nMain": r"\nout", "S.Params_nChk": r"\nchk",
    "1 / 2 ** f": r"\eps{B}", "1 / 2 ** t": r"\eps{tag}", "1 / 2 ** S.blindBits": r"\eps{B}", "1 / 2 ** S.tagBits": r"\eps{tag}",
    "1 / 2 ** S.runBits": r"\eps{K}", "1 / 2 ** S.QRow_wrongBits": r"\eps{K}"}
call = {k: rf"\Tn{{{k}}}" for k in "sharp few proved loud heard aim ops".split()} | {"light": r"\Tn{light}^{(#1)}", "qsessions": r"\epsq{cl}(#1, #2)",
    "qmade": r"\epsq{made}(#1, #2)", "extracting": r"\amp{wit}(#0)", "rekeying": r"\amp{key}(#1)", "guessed": r"\epsq{gss}(#0, #1)", "derived": r"\epsq{der}"}
def formula(key, e, **local): values["f." + key] = tex(e, sym | local, call)
body = lambda d: J["defs"][d][2]
for d in "work client server slack failBound tags light sharp few proved loud heard ops qsessions qmade qtries qserver qfind qseen qvictim extracting rekeying derived".split():
    formula(d, body(d))
formula("qfailBound", body("qfailBound"), h=r"T_{\tg}"); formula("guessed", body("guessed"), T=r"\hat T")
formula("aim", body("aim"), q=r"q_{\mathsf{A}}"); formula("qaim", body("qaim"), a=r"\bar a")
formula("timed", body("Cost_server")[4:], adv=r"\Adv{hard}(i)")
formula("strings", body("strings")); formula("overhead", body("overhead"), l="l'")
formula("ucWork", body("ucWork").replace("n.hash + g", "g"), g=r"\qH'", m="j"); [formula(e, body(e), T="{T'}", q="j") for e in ("romErr", "qromErr", "argErr")]
formula("symbols", find("qprf/GuessingOne/GuessingOneG", "Frugal")[0].split(", ")[-1][:-1]); formula("qomu.T", find("qomu")[1][-1].split(" <= ")[0])
for i, k in enumerate(("run", "blind", "qrun", "qblind")):
    b, (g,) = find("live", nth=i); formula(k, b.replace("* (1 / 2 ** S.tagBits)", "/ 2 ** S.tagBits"), q=r"\qH"); formula(k + ".T", g.split(" <= ")[0], q=r"\qH")
trace = re.search(r"told\(n, (.*?)\)", find("traced/SecureT.omu")[1][-1])[1]
formula("told", re.search(r"hash=(.*)\)", body("told"))[1].replace("c *", trace + " *"))

# Constants, by constants.txt.
def source(name):
    if name[0] == "@":
        path, _, i = name[1:].partition("#")
        return [body(path) if path in J["defs"] and not i else " ".join((b := [x for x in J["bounds"] if x[0] == path][int(i or 0)])[2:3] + b[3])]
    if "/" in name: return [numerals((ROOT / name).read_text())]
    missing.extend(f"{n} is not in quoted() of repo.py" for n in expand(name) if not set(resolve(n)) <= quoted())
    found = [numerals(" ".join(decls()[resolve(n)[0]][2].split())) for n in expand(name) if len(resolve(n)) == 1]
    at = lambda t, s: re.sub(r"\bs\.(\w+)", lambda m: str(PAR.get(f"{m[1]}_{s}", m[0])), t)  # a theorem over all suites, at each
    return [at(t, s) for t in found for s in S] if name.startswith("SuiteId.") else found
for line in (HERE / "constants.txt").read_text().splitlines():
    if line[0] != "#":
        keys, name, pattern = line.split(" | ", 2)
        try: (found,) = {re.search(pattern, t, re.S).groups() for t in source(name)}
        except (ValueError, AttributeError, IndexError, OSError): missing.append(f"constants.txt: no single match in {name}"); continue
        values |= zip(keys.split(), found)
I = lambda k: int(values.get(k, 1))  # a missing constant is a listed fault

# Recorded estimates; params/check.out has the costs of Module-LWE by suite.
grab = lambda path, regex: re.search(regex, numerals((ROOT / path).read_text()), re.S)[1]
lit = lambda path, regex: int(grab("lean/Sylvanite/" + path, regex))
sys.path.append(str(ROOT / "params"))
import recorded  # figures of other papers
values |= {"out." + k: recorded.shown(k) for k in recorded.FIGURES}
missing += [f"params/recorded.json: {f['cite']} is not in refs.bib" for f in recorded.FIGURES.values() if "{%s," % f["cite"] not in (HERE / "refs.bib").read_text()]
cat3c, cat3q, deep, shallow = map(recorded.number, ("cat3.gates", "cat3.qgates", "depth.max", "depth.min"))
keccak = recorded.number("sha3.gates") - recorded.number("sha3.calls")  # log2 gates for one call
qgate, qdepth = (floor(10 * log2(recorded.number("oracle." + k))) / 10 for k in ("gates", "depth"))
values |= {"cat3.call": keccak, "cat3.shallow": cat3q - shallow, "cat3.grover": recorded.number("cat3.key") // 2}
rec = {}
rec["prf.q"] = values["spec.lifetime"]  # the attacks on the PRF are costed at the key lifetime that SPEC.md sets
def lean(path, regex, **env):  # an expression of the Lean text, evaluated
    return eval(grab("lean/Sylvanite/" + path, regex).replace("^", "**"), env)
head = re.findall(r"\w+", (ROOT / "params/check.out").read_text().split("\n")[0])
mlwe = dict(zip(head, (c.replace(";", "").split() for c in grab("params/check.out", r"MLWE \(S,E\)[^|]*\| (.*?) \|\n").split(" | "))))
cells = lambda f: [l.split(" | ") for l in (ROOT / "params/evidence" / f).read_text().splitlines()]
est = cells("mlwe/estimator.out")
shen = [m.groups() for m in re.finditer(r"(?m)^(\w+) +CC .*\| +([\d.]+) +[\d.]+ \| +(\d+\.\d)\d$", (ROOT / "params/evidence/mlwe/dual_quantum.out").read_text())]
if est[0][1:1 + len(S)] != [f"{s} (N {z['deg']}, n {z['n']}, q {z['q']}, samples {z['n'] + z['m']})" for s, z in S.items()]: missing.append("params/evidence/mlwe is for other parameters")
cost = lambda col, model, attack="": min(float(r[col].split()[0]) for r in est[1:] if r[0].startswith(f"{model} gsa {attack}") and r[col] != "-")
weakest = lambda model: min(cost(c, model) for c in range(1, 1 + len(S)))
gate, kem_col = "MATZOV:list_decoding-", [c.split()[0] for c in est[0]].index("ML-KEM-768")
main = lambda c, model: min(cost(c, model, a) for a in ("usvp", "bdd", "dual_hybrid"))
models = {r[0].split()[0] for r in est[1:]}
low = min(shen, key=lambda r: float(r[2]))
rec |= {"memory": round(float(low[1])),
    "margin": floor(min(weakest(m) - cost(kem_col, m) for m in models) - .1), "models": len(models),  # each cost is printed to a tenth
    "lower": round(weakest(gate + "classical") - weakest(gate + "naive_classical")),
    "qgates": floor(weakest(gate + "g"))}
apart = round(max(abs(float(mlwe[s][i]) - main(c, m)) for c, s in enumerate(S, 1) for i, m in ((2, "ADPS16:classical"), (3, "ADPS16:quantum"), (4, gate + "classical"))), 1)  # both print tenths
if apart > .1 or rec["margin"] <= 0: missing.append("levels.out and estimator.out disagree, or a suite is below ML-KEM-768")
rec["least"] = min(float(low[2]), float(values["lwe.cmst"]), min(float(mlwe[s][4]) for s in S))
rec["gate"] = min(float(mlwe[s][4]) for s in S)
more_, wide = {r[0]: r for r in cells("sizes/unstructured.out")[1:]}, {r[0]: r for r in cells("sizes/slots.out")[1:]}
if any(int(r[1].split()[0]) != S[r[0]]["sizes"]["request_mean"] for r in more_.values()):
    missing.append("params/evidence has outputs for other parameters")
rec |= {"alt.hi": floor(max(float(r[4]) for r in more_.values())), "alt.lo": floor(min(float(r[4]) for r in more_.values())), **{f"alt.beta{S[s]['d']}": r[3] for s, r in more_.items()},
    "pmax.e": min((r[2] for r in wide.values()), key=float),
    "pmax.wide.key": round(int(wide['ten columns'][4]) / 1e3), "pmax.two.req": f"{int(wide['two ciphertexts'][3]) / 1e3:.1f}", "pmax.wide.req": f"{int(wide['ten columns'][3]) / 1e3:.1f}"}
F = json.loads((ROOT / "params/suites.json").read_text())["field"]; p, l, g = int(F["p"]), int(F["l"]), int(F["g"])
with redirect_stdout(printed := StringIO()): costs_py = runpy.run_path(str(ROOT / "params/evidence/prf/costs.py"))
prf, least, least_qram = printed.getvalue(), costs_py["least"], costs_py["least_qram"]  # log2 of the lowest cost at log2 of the points, as costs.py counts
if prf != (ROOT / "params/evidence/prf/costs.out").read_text(): missing.append("params/evidence/prf/costs.out is stale")
row = re.search(rf"^Q {rec['prf.q']} .*g/Q ([\d.]+), with divisors ([\d.]+).*QRAM [\d.]+, with divisors ([\d.]+).*?CNS17 ([\d.]+), on k\^\w+ ([\d.]+)", prf, re.M).groups()
top = re.search(r"unbounded Q: classical [\d.]+ -> ([\d.]+)[^,]*, quantum [\d.]+ -> ([\d.]+)", prf).groups()
rec |= {"prf.table": row[0]} | {"prf." + k: str(floor(float(x))) for k, x in {"cl": row[1], "qram": row[2], "noqram": min(row[3:], key=float), "cl.inf": top[0], "qu.inf": top[1]}.items()}
pub = grab("params/evidence/prf/published.out", rf"p of {p.bit_length()} bits.*?Q = 2\^{rec['prf.q']}\n.*?Table 1\): ([\d.]+)")
gain, many = 2 * costs_py["d"], re.search(r"all keys, Q = 2\^\d+: ([\d.]+); one of 2\^(\d+) keys with 2\^\d+ queries each: ([\d.]+)", prf)
rec |= {"prf.pub": floor(float(pub)), "prf.gain": gain, "prf.gain.bits": f"{log2(gain):.1f}", "prf.pre": many[1], "prf.many.keys": many[2], "prf.many": many[3]}
toy = re.search(r"log2 p ([\d.]+).*gain ([\d.]+) \(predicted (\d+)\)", (ROOT / "params/evidence/prf/divisor_toy.out").read_text(), re.S)
values |= {"toy.bits": ceil(float(toy[1])), "toy.gain": toy[2], "toy.pred": toy[3], "toy.n": grab("params/evidence/prf/divisor_toy.py", r"runs = (\d+)"), "toy.keys": grab("params/evidence/prf/divisor_toy.py", r"else (\d+)")}
if float(values.get("inv.bound", 0)) <= float(row[1]) or I("inv.inf") < float(top[0]) or I("inv.false.floor") <= float(values.get("prf.plain.inf", inf)):
    missing.append("the attack with involutions is below a figure of the table for the PRF")
if [floor(f(Q)) for f in (least, least_qram) for Q in (int(rec["prf.q"]), inf)] != [int(rec["prf." + k]) for k in ("cl", "cl.inf", "qram", "qu.inf")]:
    missing.append("least and least_qram of params/evidence/prf/costs.py differ from the table for the PRF")
cof = costs_py["C"]  # g without its prime factors below 2^20
if int(json.loads((ROOT / "params/evidence/prf/field.json").read_text())[str(p.bit_length())]["p"]) != p: missing.append("params/evidence/prf/field.json is for another prime")
par = {s: Rec(P=Rec(m=S[s]["m"], e=S[s]["tau"] - 1, nMain=x.Params_nMain, nChk=x.Params_nChk)) for s, x in SUITE.items()}
hyb = {s: sum(lean("Spec/Cost/Claims.lean", rf"def {k} \(\w : Fin (.*?)\)\s+\(A", Z=par[s]) for k in ("onB", "onUV")) for s in S}  # one reduction for each column
# log2 word operations per Keccak-f, rounded down (a round: theta 55, rho 24, chi 75, iota 1); a hash query is one block; the example p = 2^-20
word, block, lgp = floor(log2(I("keccak.rounds") * (55 + 24 + 75 + 1))), I("spec.block_bytes"), 20

# Where the bounds end. A row is a bound with the counts of one key and x calls of one kind: H queries, E requests, errors or
# checks, W sessions or steps, K keys. classical gives the advantage against A2 and A3 at the work of the reduction. A reduction runs the
# adversary, so its work includes own, what the adversary computes besides its calls: gates in the ROM, units of lists in the QROM.
per_call, calls = 2 ** lit("Spec/Sponge/Claims.lean", r"2 \^ (\d+) \* \(c q\).length"), 2 ** lit("Spec/Cost/Sharp.lean", r"counted \(2 \^ (\d+)\)")
def srv(H=0, E=0, W=0, K=1, U=0, L=0):  # U reloads, L sessions that the adversary carries (start, request and finish)
    return dict(n=Rec(hash=H, eval=E + L, session=W + L, close=L, key=K, upkeep=U), q=H, p=2.0 ** -lgp, N=H + per_call * (E + W + 3 * L + K + U))
def cli(H=0, E=0, W=0): return dict(n=Rec(hash=H, load=W, start=W, finish=W), R=E)
asks = compile(grab("lean/Sylvanite/Spec/Final/Claims.lean", r"redPrf\.QBound (.*?)\n"), "points", "eval")
points = lambda s, e, v: eval(asks, dict(Z=par[s], e=e, v=v))  # queries to the PRF for e requests and v tests
classical = lambda s, gates, e, v, tests=0: hyb[s] * gates / 2 ** rec["least"] + max(points(s, e, v) / 2 ** floor(least(inf)),
    tests / 2 ** floor(least(inf if points(s, e, v) > 2 ** int(rec["prf.q"]) else int(rec["prf.q"]))))
def untimed(bound, uses, counts, spent=lambda **c: c):  # no steps are proved: the reduction is charged its T hash calls
    def f(s, own=0, **c):
        T, e, v = value(uses, s, **counts(**spent(**c)))
        return value(bound, s, classical(s, own + T * 2 ** keccak, e, v), **counts(**c))
    return f
def timed(bound, tests, costs=True):  # costs: without them, the bound of time with the terms for A2 and A3 zero
    fast = find(bound + ("/QuickP/CheapP" if "P." in bound else "/Quick/Cheap"), "Run")
    def f(s, own=0, **c):
        e = srv(**c); n = e["n"]; l = (block + 1) * n.hash
        e |= dict(x=Rec(tests=tests * n.hash, bytes=tests * l), l=l, m=S[s]["sizes"]["request_max"] * n.eval, t=2 ** word * n.hash + own / 2 ** (keccak - word), i=0)
        steps = value(fast, s, **e, s=0)
        hard = classical(s, steps[0] * 2 ** (keccak - word), n.eval, tests * n.hash, steps[0] / PAR["stepsTest" + "T" * (S[s]["tau"] > 1)]) if steps != inf else inf
        return value(find(bound), s, hard if costs else 0, **e) if n.session < calls else inf
    return f
entries = lit("Spec/QuantumExp.lean", r"\(2 \* V \+ 1\) \((\d+) \* V \+ 1\)")
on_lists = lambda k, a, ops: eval(find("time." + k, "Cost")[0])[0]  # the operations of a program on lists, for a instruments of the adversary
# Quantum costs: for Module-LWE the lower of the two core-SVP figures; for the PRF the least cost in costs.py at the number of points.
dual = {m[1]: float(m[2]) for m in re.finditer(r"(?m)^(\w+) +Q0 +quantum .*\| +(\d+\.\d)\d$", (ROOT / "params/evidence/mlwe/dual_quantum.out").read_text())}
qlwe = {s: min(float(mlwe[s][3]), dual[s]) for s in S}
grover = lambda Q: least_qram(log2(max(Q, 1)))
values |= {"q.cost.lwe": f"{min(qlwe.values()):.1f}", "q.cost.lwe.max": f"{max(qlwe.values()):.1f}", "q.cost.prf.few": down(grover(1)),
    "q.cost.cross": floor(reach(lambda Q: hyb["P192T"] ** -1 * 2 ** (qlwe["P192T"] - grover(Q))))}
stop_points = grab("lean/Sylvanite/Spec/Claims/Lists.lean", r"two m\)\)\)\.QBound\s+\((.*?)\)\n").replace("P.n", "S.Params_n").replace("e *", "n.eval *")
def lists(bound, scan=1, unit=1):
    """The work of a reduction on lists, which need room for the adversary's superposition queries only. An operation takes one unit, and
    with scan also one for each entry of a list and, in a superposition query, of a table. A measurement scans the first list once for each
    level of the Merkle tree; with scan it also scans the table, and otherwise (trees) it looks up each node there."""
    stop, omu = bound[0].count("dist(") > 0, bound[0].startswith("qserver")
    path = next(x[0] for x in J["bounds"] if x[2] == bound[0])
    asked = (stop_points, bound[1]) if stop else (find(path, "Uses" if omu else "Frugal")[0] + "[-1]", bound[1])
    def f(s, own=0, **c):
        e = srv(**c); n = e["n"]
        ops = value(find("time/QBriskT/Brisk", "Cost"), s, **e)[0] if omu else NS["ops"](NS["told"](n, eval(trace)))
        work = (on_lists("searches" if stop else "runs", own, unit * (ops + scan * (ops * (entries if stop else 2) * n.hash + n.hash * (2 ** I("q.red.start") + ops))))
                + unit * (n.eval + stop) * ((d := S[s]["client"]["log_d"] + 1) * (2 * n.hash + 1) + (d * ops if scan else 2 ** d)))
        return value(bound, s, work * (hyb[s] / 2 ** qlwe[s] + 2 ** -grover(value(asked, s, **e))), **e)
    return f
# The least game of a row comes with the counts: the password is drawn and enrolled, and guesses are made as logins. An enrolment or
# a login is a step and its answer. m: the hash queries of Yard.Op.fee, for keys, answers and logins with another password.
def yard(H=0, E=0, K=1, g=1, online=True):  # E further logins; g guesses, offline after a theft and a corruption unless online
    logins = E + (g if online else 0); own = 2 * (1 + logins)
    m = 2 ** I("pw.yard.key") * K + (2 ** I("run.a") + I("run.b")) * logins + 2 ** I("pw.yard.ans") * (1 + logins)
    return dict(b=Rec(hash=H, keys=K, calls=K + 1 + own + 2 * (not online), own=own), m=m, p=2.0 ** -lgp, g=g, t0=0)
burst, every = (int(x.replace("_", "")) for x in re.search(r"PER_SERVER: Rate = Rate \{ burst: (\d+), every_ms: ([\d_]+)", (ROOT / "code/sylvanite/src/passwords/limit.rs").read_text()).groups())
counted = lambda U=1, **c: yard(**c) | dict(r=Rec(burst=burst, every=every), u=U, t1=365 * 86400 * 1000)  # U web servers, a year at the default rate
def service(H=0, E=0, w=1, names=0):  # every call counts w: a load, names, an enrolment, and one login more than E
    return dict(b=Rec(hash=H, keys=1, calls=(own := w * (1 + names + 2 * (2 + E))), own=own))
accounts = lambda **c: service(**c, w=I("pw.ind.w"), names=2)
uses = lambda kind: find("harden/Spares/FrugalAt/" + kind, "Uses")
fees = lambda H=0, E=0, K=1: dict(H=H + yard(H, E, K)["m"], E=E, K=K)  # online, the fee counts as hash queries
costed = lambda kind, spent=lambda **c: c: lambda s, **c: points(s, *value(uses(kind), s, **yard(**spent(**c)))[1:]) / 2 ** int(rec["prf.q"])
def tok(H=0, E=0, W=0):  # two stores, each with a MAC key
    return dict(n=H, m=W, t=W, l=Rec(stores=2, failures=E / 2, windows=1), slack=0, adv_card=2)
ship = lambda H=0, E=0, W=0: dict(x=Rec(fst=cli(H, 0, W)["n"], snd=Rec()), g=Rec(limit=1), u=E, W=0, shows=1)
desk = lambda H=0, E=0, W=0: tok(H, E, W) | dict(x=Rec(fst=H, snd=Rec(fst=W)), o=0)
V, PW, twice = [s for s in S if S[s]["mode"]], ["P192T", "V192T"], 2 ** (lgp - 1)
end = lambda f, a, suites=S, scale=1, **c: min(reach(lambda x: scale * f(s, **{a: x}, **c)) for s in suites)
life = [I("spec.lifetime") - log2(z["slots"] + z["n_main"]) for z in S.values()]
# Keys in use: log2 of the number of keys, each with the requests of its lifetime or with 2^each requests, which are the adversary's own (E)
# or those of relayed sessions (L). The bounds count calls over all keys.
busy = lambda f, suites=S, scale=1, each=None, by="E": min(reach(lambda K: scale * f(s, K=K, **{by: K * 2 ** (each or x)})) for s, x in zip(S, life) if s in suites)
at = lambda bound, counts, **more: lambda s, **c: value(bound, s, **counts(**c) | more)
env = lambda H=0, E=0, W=0, K=1, R=0, L=0: dict(n=Rec(hash=H, eval=E + L, load=W + L, start=W + L, finish=W + L, key=K), g=0, m=0, R=R)
def row(key, claim, text, bound, counts, axes, paid=None, suites=S, scale=1, mark="", tree=None):  # tree: a second line, with lists kept as trees
    if not bound: return
    cells = []
    if paid: own_end[key] = end(paid, "own", suites, scale)
    if paid and "K" in axes: own_keys[key] = own_end[key] - end(paid, "own", suites, scale, K=2 ** 20)
    for w, f in (("free", at(bound, counts)), ("paid", paid), *[("tree", tree)] * bool(tree)):
        if f and {"E", "K"} <= set(axes):
            for a in "E" + "L" * ("W" in axes and counts in (srv, env)):
                used[key, w, a] = busy(f, suites, scale, by=a)
                if any(busy(f, [s], scale, by=a) > max(0, end(f, a, [s], scale) - x) + 1e-6 for s, x in zip(S, life) if s in suites): missing.append(f"{key}: keys in use last longer than their requests")
        for a in "HEWK":
            if not (f and a in axes): cells.append("–"); continue
            x = end(f, a, suites, scale); values[f"end.{key}.{a}.{w}"] = down(x)
            cells.append(down(x) + ("*" if all(f(s, **{a: 2 ** (x + .01)}) == inf for s in suites) else mark * (w == "paid")))
    rows.append((claim, text, cells[:8]))
    if tree: rows.append((claim, "lists kept as trees", 4 * [""] + cells[8:]))
rows, T, own_end, own_keys, used = [], "traced/", {}, {}, {}
group = lambda text, *heads: rows.append((None, text, heads))
group("Against servers", "rejected", "sessions")
row("req", "priv traced", "privacy of requests; traces", find(T + "SecureT.priv"), cli, "HW")
row("qreq", "qpriv traced", "QROM", find(T + "QSecureT.priv"), cli, "HW")
row("priv", "ver traced", "POPRIV2, batches, VER, UNIQ; traces", find(T + "VerifiableT.popriv2"), cli, "HEW", suites=V)
row("qpriv", "qpriv traced", "QROM", find(T + "QVerifiableT.popriv2"), cli, "HEW", suites=V)
group("Against clients", "requests", "sessions")
row("omu", "omu time", "forgery", find("omu"), srv, "HEK", timed("time/Sharp.omu", 0))
row("prf", "prf time", "forgery with all calls, POPRF", find("prf", nth=1), srv, "HEWK", timed("time/Sharp.poprf", 1))
row("pw", "prf time", "passwords", find("prf", "pw"), srv, "HEWK", timed("time/Sharp.password", 1), scale=twice)
row("prf.tr", "traced", "POPRF with traces (no steps proved)", find(T + "SecureT.poprf"), srv, "HEWK")
row("perm.omu", "perm time", "Keccak-f: forgery", find("perm/SecureP.omu"), srv, "HEK", timed("time/SharpP.omu", 0))
row("perm.prf", "perm time", "Keccak-f: POPRF", find("perm/SecureP.poprf"), srv, "HEWK", timed("time/SharpP.poprf", 1))
qo, qa, qp, qw = find(T + "QSecureT/QUnforgeableAt"), find(T + "QSeekT/UnforgeableAllAt"), find(T + "QStopT/PseudorandomAt", "gap"), find(T + "QStopT/GuessingAt")
row("qomu", "qomu traced time", "QROM, traces: forgery", qo, srv, "HEK", lists(qo), tree=lists(qo, 0))
row("qall", "qomu traced time", "QROM, traces: forgery with all calls", qa, srv, "HEWK", lists(qa), tree=lists(qa, 0))
row("qprf", "qprf traced time", "QROM, traces: POPRF", qp, srv, "HEWK", lists(qp), tree=lists(qp, 0))
row("qpw", "qprf traced time", "QROM, traces: passwords", qw, srv, "HEWK", lists(qw), scale=twice, tree=lists(qw, 0))
uc, ONE = lambda k, of=None: find("uc" + 3 * ("/" + k), of), [s for s in S if S[s]["n_main"] == 1]
row("uc.seal", "uc", "simulation, responses authenticated", uc("SimulatesSealed"), env, "HEWK", untimed(uc("SimulatesSealed"), uc("SimulatesSealed", "Uses"), env), S, 1, "†")
mixH = 40
beside = lambda **c: env(**c, W=2 ** mixH)
row("uc.any", "uc", f"any responses, beside 2^{mixH} sessions", uc("Simulates"), beside, "HEK", untimed(uc("Simulates"), uc("Simulates", "Uses"), beside), ONE, 1, "†")
inner = grab("lean/Sylvanite/Spec/Uc/JkxClaims.lean", r"\(⨆ b, (bound) C k \(F b\) n\.count T\)")  # the term that lean.json leaves closed
fig3 = (find("uc/Fig3")[0].replace("adv('iSup')", inner + "(S.plain, count(n), T)"), find("uc/Fig3")[1])
jkx = lambda H=0, E=0, W=2 ** mixH: dict(n=Rec(hash=H, req=E, key=W, resp=W))
row("uc.jkx", "uc", "the same for Fig. 3 of JKX18", fig3, jkx, "HE", untimed(fig3, find("uc/Fig3", "Uses"), jkx), ONE, 1, "†")
group("Failures in the real server games", "requests", "sessions")
row("live", "live", "with traces", find("live/DefinedT.real"), srv, "HEWK")
row("qlive", "live", "QROM, with traces", find("live/QDefinedT.real"), srv, "HEWK")
group("Clients and tokens", "allowed", "steps")
ind = "".join((LEAN / f"Spec/{x}.lean").read_text() for x in ("Ind/Claims", "Traced/Final/IndDefs"))  # lean.json has the terms of ind under traced
if not all(x in ind for x in ("work x.1 + R ≤ x.2.2 ∧ Stops P R)\n    fun x => tries R x.2.2 + ε x.1.start x.1 x.2.2 + ε 0 x.1 x.2.2 + slack", "2 * (ε n + δ m)",
        "(fun q _ T => n.client q T) (fun _ => 0) verifiable fun R _ => R / 2 ^ n.e", "(fun q a T => n.qsessions q ((a.told c).light w) T) (fun _ => 0) verifiable fun R _ => n.qtries R")):
    missing.append("the bound of ind has another form")
for q, text in (("", "programs: exchange, outputs revealed"), ("Q", "QROM")):
    b, given = find(f"{T}{q}VerifiableT.exact")
    row(q.lower() + "ind", "ind", text, (f"2 * ({b} + {find(f'{T}{q}SecureT.key')[0]})", given), cli, "HEW", suites=V)
row("client", "client", "library client: exchange, outputs revealed", find("client/ShipsRom/Ships/Hides", nth=1), ship, "HEW", suites=V)
row("qclient", "client", "QROM", find("client/ShipsQrom/Ships/Hides", nth=1), ship, "HEW", suites=V)
row("tok", "tok", "tokens: unlinking a pair", find("tok.clients/ClientsShip", nth=1), tok, "HEW", suites=V)
row("qtok", "tok", "QROM", find("tok.clients/ClientsShip", nth=3), tok, "HEW", suites=V)
row("desk", "desk", "token client: exchange", find("desk/TokensInd/DeskShip.swap"), desk, "HEW", suites=V)
row("qdesk", "desk", "QROM", find("desk/TokensQInd/DeskShip.swap"), desk, "HEW", suites=V)
group("Hardening", "logins", "")
for key, text, bound, kind, spent, suites, scale in (
        ("yard", "guessing, by part (i)", find("harden.guessing", "wins"), "plainUses", fees, PW, twice), ("yard.off", "by part (ii)", find("harden.guessing", "wins", nth=1), "plainUses", dict, PW, twice),
        ("yard.ver", "open channel (V192T), by part (i)", find("harden.guessing", "wins", nth=2), "verUses", fees, ["V192T"], twice),
        ("yard.cap", "open channel, capped, by part (ii)", find("harden.guessing", "wins", nth=4), "capUses", dict, ["V192T"], twice), ("door", "verdicts", find("harden.heeded"), "plainUses", dict, PW, 1),
        ("door.ver", "verdicts, verifiable (V192T)", find("harden.heeded", nth=1), "verUses", dict, ["V192T"], 1)):
    counts = counted if kind == "capUses" else yard
    row(key, "harden", text, bound, counts, "HEK", untimed(bound, uses(kind), counts, spent), suites, scale, "†")
row("hidden", "hidden", "accounts: exchange", find("hidden.swap"), accounts, "HE", suites=PW)
row("qhidden", "hidden", "QROM", find("hidden.swap", nth=1), accounts, "HE", suites=PW)
row("svc", "hidden", "a malicious service alone", find("hidden/Blinds.oblivious"), service, "HE", suites=PW)
row("qsvc", "hidden", "QROM", find("hidden/Blinds.oblivious", nth=1), service, "HE", suites=PW)

# Further ends: a grid for the QROM with traces, and single figures.
grid, mixQ, mixE, mixO = [], 32, 24, 128
def line(key, text, a, free=0, **c):  # two cells for each bound: scans and trees
    grid.append([text])
    for k, b in zip(("omu", "all", "prf", "pw"), (qo, qa, qp, qw)):
        for scan, tail in ((1, ""), (0, ".tree")):
            if k == "omu" and c.get("by", a) in "WL": grid[-1].append("–"); continue
            f, z = at(b, srv) if free else lists(b, scan), twice if k == "pw" else 1
            x = end(f, a, scale=z, **c) if a != "B" else busy(f, scale=z, **c)  # B: keys in use
            values[f"end.{key}.{k}{tail}"] = x = down(x) if x else "–"; grid[-1].append(x)
line("login0", "relayed sessions, terms for A2, A3 zero", "L", 1); line("login", "the same, with estimated costs", "L")
line("reload", "reloads of a key", "U")
line("mixL", f"relayed sessions beside 2^{mixQ} queries", "L", H=2 ** mixQ); line("mixE", f"requests beside 2^{mixQ} queries", "E", H=2 ** mixQ); line("mixH", f"queries beside 2^{mixE} requests", "H", E=2 ** mixE)
for a, text in (("E", "requests"), ("L", "relayed sessions")):
    line("used0" + a, f"keys used up by {text}, A2, A3 zero", "B", 1, by=a); line("used" + a, "the same, with estimated costs", "B", by=a); line("each" + a, f"keys with 2^{mixE} {text} each", "B", each=mixE, by=a)
line("own", "own work, beside no call", "own")
for key, text, a in (("ownH", "queries", "H"), ("ownE", "requests", "E"), ("ownL", "relayed sessions", "L")): line(key, f"{text} beside 2^{mixO} units of own work", a, own=2 ** mixO)
# The least own work that takes one bit from a count for POPRF or passwords in queries or relayed sessions, and the ends in own work in the ROM.
bit = lambda scan: min(end(lists(b, scan), "own", scale=z, **{a: 2 ** (end(lists(b, scan), a, scale=z) - 1)}) for b, z in ((qp, 1), (qw, twice)) for a in "HL")
rom = lambda pw: min(x for k, x in own_end.items() if k[0] != "q" and pw == (k == "pw" or k.startswith("yard")))
values |= {"end.mix.O": mixO, "end.own.bit": floor(bit(1)), "end.own.bit.tree": floor(bit(0)), "end.own.rom": down(rom(False)), "end.own.rom.pw": down(rom(True)),
    "end.own.life": down(min(end(lists(b), "own", [s], E=2 ** x) for b in (qo, qa) for s, x in zip(S, life)))}
halves = [end(lists(b, scan), a, scale=z, own=2 ** mixO) - end(lists(b, scan), a, scale=z, own=2 ** (mixO + 2)) for b, z in ((qp, 1), (qw, twice)) for scan in (0, 1) for a in "HEL"]
if any(abs(x - 1) > .02 for x in halves) or any(values[f"end.own{a}.{k}"] != values[f"end.own{a}.{k}.tree"] for a in ("", "H", "E", "L") for k in ("prf", "pw"))         or any(values[f"end.own{a}.{k}{t}"] != values[f"end.q{k}.{a}.{w}"] for k in ("omu", "all") for a in "HE" for t, w in (("", "paid"), (".tree", "tree")))         or values["end.own.omu"] != values["end.own.all"] or any(abs(x - 20) > .02 for x in own_keys.values()) or not cat3c < rom(True) < rom(False) < rec["least"]:
    missing.append("the text on the adversary's own work does not fit the ends")
# The number of keys whose lifetimes use up the requests that time allows, and what the text says on keys in use.
fill = {s: ceil(2 ** (I("sec.sharp.req") - x) - 1e-9) for s, x in zip(S, life)}
values |= {"end.mix.E": mixE, **{"end.full." + s: x for s, x in fill.items()}}
cube = [busy(at(b, srv), each=e) - busy(at(b, srv), each=e + 3) for b in (qo, qa) for e in (mixE, max(life))]  # keys times the square of requests
stat = [at(b, srv)("P192T", K=(K := 2 ** busy(lists(b), by=a)), **{a: K * 2 ** max(life)}) for b, a in ((qo, "E"), (qa, "E"), (qa, "L"))]  # the share of the statistical terms under scans
if any((timed(f"time/Sharp{P}.{k}", k != "omu")(s, K=K, E=K * 2 ** (x + 1e-9)) == inf) != (K == fill[s]) for P in ("", "P") for k in ("omu", "omuAll", "poprf", "password") for s, x in zip(S, life) for K in (fill[s] - 1, fill[s])) \
        or fill["V192"] != fill["V192T"] or any(abs(x - 2) > .02 for x in cube) or max(stat) > .05 or any(values[f"end.used{k}.tree"] != values[f"end.used0{k}"] for k in ("E.omu", "E.all", "L.all")) \
        or {values[f"end.used{a}.{k}{t}"] for a in "EL" for k in ("prf", "pw") for t in ("", ".tree")} != {"–"} or values["end.usedE.omu"] != values["end.usedE.all"] \
        or any(busy(lists(b, scan), ["P192T"], by=a) > busy(lists(b, scan), by=a) for b, a in ((qo, "E"), (qa, "E"), (qa, "L")) for scan in (0, 1)) \
        or any(down(used[k, "paid", "E"]) != down(used[k, "free", "E"]) for k in ("yard", "yard.off")) or any(used[k, "free", "E"] for k in ("yard.ver", "door.ver")) \
        or any(used[k, w, "L"] > x for (k, w, a), x in used.items() if (k, w, "L") in used) or any(down(used["perm." + k, "free", a]) != down(used[k, "free", a]) for k, a in (("omu", "E"), ("prf", "E"), ("prf", "L"))) \
        or busy(y := at(find("harden.guessing", "wins", nth=1), yard), ["P192T"], twice) > busy(y, PW, twice) or end(y, "E", ["V192T"], twice) > end(y, "E", PW, twice) or values["end.pw.E.paid"] != down(I("sec.sharp.req")):
    missing.append("the text on keys in use does not fit the ends")
dearer = [end(lists(b, scan), a, scale=z) - end(lists(b, scan, 2 ** 10), a, scale=z) for b, z in ((qp, 1), (qw, twice)) for scan in (0, 1) for a in "HL"]
values |= {"q.unit": 10, "q.unit.lo": down(min(dearer)), "q.unit.hi": f"{ceil(10 * max(dearer)) / 10:.1f}"}
# Forgery under faults (app/code): the least number of loads of 2^lat requests at which the factors 2q + 1, or q + 1, make a bound vacuous, and the requests of one load.
lat, plain = 40, [find("qomu", nth=i) for i in (0, 1)]  # the argument is for the game without traces
halts = dict(rom=[at(find("omu"), srv), at(find("prf"), srv), timed("time/Sharp.omu", 0)], free=[at(b, srv) for b in plain], paid=[lists(b) for b in plain], tree=[lists(b, 0) for b in plain])
for k, fs in halts.items():
    loads = {next(j for j in range(1, 6) if (a * 2 ** lat + 1) ** j * f(s, E=j * 2 ** lat) >= 1) for f in fs for s in S for a in (1, 2)}
    if len(loads) != 1: missing.append(f"the number of loads under faults ({k}) depends on the suite or the bound")
    values |= {"fault.q": lat, "fault." + k: "one two three four five".split()[min(loads) - 1]}
    values |= {f"fault.one.{k}{x}": down(end(lambda s, E: (E + 1) * f(s, E=E), "E")) for x, f in zip(("", ".all"), fs)}
if float(values["fault.one.paid"]) >= min(life) or any(values[f"fault.{x}free{y}"] != values[f"fault.{x}tree{y}"] for x, y in (("", ""), ("one.", ""), ("one.", ".all"))) \
        or values["fault.one.paid"] != values["fault.one.paid.all"]: missing.append("the text on loads under faults in the QROM does not fit the counts")
# The factors multiply own work too: its end beside j loads of 2^lat requests, at q + 1 for one load and 2q + 1 for each of several.
mine = lambda f, j: end(lambda s, own: (min(j, 2) * 2 ** lat + 1) ** j * f(s, E=j * 2 ** lat, own=own), "own")
alone = [mine(f, 1) for f in halts["paid"] + halts["tree"]]
values |= {"fault.own.rom": down(mine(halts["rom"][2], 1)), "fault.own.rom.three": down(mine(halts["rom"][2], 3)), "fault.own.q": down(min(alone))}
if values["fault.rom"] != "four" or not own_end["omu"] - lat - .05 < mine(halts["rom"][2], 1) < cat3c or not own_end["qomu"] - lat - .05 < min(alone) <= max(alone) < own_end["qomu"] - lat:
    missing.append("the text on own work under faults does not fit the counts")
asked = lambda s, **c: points(s, *value(find(T + "SecureT.poprf", "Uses"), s, **srv(**c))[1:]) / 2 ** int(rec["prf.q"])
others = lambda O=0: cli(H=2 ** I("defs.crowd.S") * O)
def targets(q, priv, ver):  # the ends of the forms for target clients, in starts of other clients
    forms = [(f"{c}/{q}CrowdT/Crowded.{k}", Z) for c, ks, Z in ((priv, "priv sim key", S), (ver, "verif uniq exact popriv2 batch unlink", V)) for k in ks.split()]
    return [end(at(find(f), others, m=inf, b=0, b_=0), "O", [s]) for f, Z in forms + [(f"{ver}/CrowdUnlink{q or 'T'}/{q}UnlinkTight", V)] for s in Z]
for q in ("", "Q"):  # app/ends: simulation, verifiability and uniqueness last at least as long as POPRIV2
    for a in "HEW":
        if any(end(at(find(T + q + x), cli), a, V) < end(at(find(T + q + "VerifiableT.popriv2"), cli), a, V) for x in ("SecureT.sim", "VerifiableT.verif", "VerifiableT.uniq")):
            missing.append("a bound on simulation, VER or UNIQ ends before POPRIV2")
window = I("tok.day") - I("tok.skew")  # the limits of tokens count in windows of this many seconds
daily = {"sec.ship.dl": 1, "tok.fails": I("tok.day") / window}
days = lambda f, counts, k: down(end(at(f, counts), "E", V) - log2(I(k) * daily[k]))
edges = {"sec.ship.dl": 2, "tok.fails": 0}  # client: d days touch d + 1 periods, and the claim charges one more for a new record
crowd = lambda f, counts, k: down(-log2(value(f, "V192", **counts(E=10 ** 6 * (ceil(365 * daily[k]) + edges[k]) * I(k)))))
limited = [(find("client/ShipsRom/Ships/Hides", nth=1), ship, "sec.ship.dl"), (find("tok.clients/ClientsShip", nth=1), tok, "tok.fails"), (find("desk/TokensInd/DeskShip.swap"), desk, "tok.fails")]
if any(round((value(f, "V192", **c(E=2 ** 30)) - value(f, "V192", **c())) * 2 ** (SUITE["V192"].plain.e - 30), 6) != 2 for f, c, _ in limited):
    missing.append("app/ends says that R p_max occurs twice in each bound on exchange")
factor = [value(find("qprf/GuessingOne/GuessingOneG"), s, **srv()) * 2 ** lgp for s in S]
h, g_, so = (lambda n_=0: at(find("harden.guessing", "wins", nth=n_), yard)), "harden/GuardedOnCode", "harden/SealedOffOnCode"
more = dict(trE=end(asked, "E"), trW=end(asked, "W"), on=end(costed("plainUses", fees), "E", PW), open=end(costed("verUses", fees), "E", ["V192T"]), alone=end(costed("plainUses"), "E", PW),
    off=end(costed("plainUses"), "E", PW, H=2 ** mixH), oth=min(targets("", "priv", "ver")), qoth=min(qtargets := targets("Q", "qpriv", "qpriv")), qothL=max(qtargets), qsim=end(at(find(T + "QSecureT.sim"), cli), "W"),
    qothp=end(at(find("qpriv/QCrowdT/Crowded.popriv2"), others), "O", ["V192"], 2 ** SUITE["V192"].plain.e), qkey=end(at(find(T + "QSecureT.key"), cli), "H"),
    qpop=end(at(find(T + "QSecureT.popriv1"), srv), "W"), qunl=end(at(find(T + "QVerifiableT.unlink"), cli, m=inf), "W", V),
    idH=end(at(find("live/Defined/Defined.ideal"), srv), "H"), idK=end(at(find("live/Defined/Defined.ideal"), srv), "K"), run=end(at(find("live"), srv), "H"), qrun=end(at(find("live", nth=2), srv), "H"),
    arg=end(lambda s, H: at(find("harden.guessing", "winsBoth"), yard, k=H)(s, H=5 * H, g=H, online=False), "H", PW, twice), search=end(lambda s, H: h(1)(s, H=H, g=H, online=False), "H", PW, twice), g10=end(h(), "H", PW, twice, g=2 ** 10), g20=end(h(), "H", PW, twice, g=2 ** 20), dk=end(at(find(g_), yard), "E", PW, twice),
    dkOpen=end(at(find(g_, nth=1), yard), "E", ["V192T"], twice), dkOff=end(at(find(so), yard), "E", PW, twice), capU=end(at(find("harden.guessing", "wins", nth=4), counted), "U", ["V192T"], twice, E=2 ** mixH), dkCap=end(at(find("harden.sealed"), counted), "E", ["V192T"], twice),
    hidden=end(at(find("hidden.swap"), accounts), "H", PW, E=2 ** mixH), yardMix=end(h(1), "H", PW, twice, E=2 ** mixH), doorMix=end(at(find("harden.heeded"), yard), "H", PW, E=2 ** mixH),
    bind=end(at(find("hidden/Blinds/Bound", nth=1), service), "E", PW), probe=end(at(find("hidden/OnCode", nth=1), service, adv_wins=0), "E", PW))
more |= {f"u{a}" + k.replace(".", ""): x for (k, w, a), x in used.items() if w == "free" and k in "omu prf pw prf.tr uc.seal live yard yard.off yard.cap door".split()}
more |= dict(uEq=busy(at(find("qomu"), srv)), uEqall=busy(at(find("qomu", nth=1), srv)), uLqall=busy(at(find("qomu", nth=1), srv), by="L"))
more |= dict(ucL=min(end(at(uc("Simulates"), env), "H", [s], W=2 ** x) for s, x in zip(S, life) if s in ONE), jkx0=min(-log2(value(fig3, s, **jkx(W=0))) for s in ONE), ucR=end(at(uc("SimulatesVerifiable"), env), "R", V),
    ucQ=end(lambda s, **c: points(s, *value(uc("Simulates", "Uses"), s, **env(**c))[1:]) / 2 ** int(rec["prf.q"]), "H", ONE, W=2 ** mixH))
pairH, pairQ, pairW = 128, 72, 20  # two clients at the default limit; d days touch d + 1 periods
pair = lambda d: min(-log2(value(find(f"client/Ships{m}/Ships/Hides", nth=1), s, **ship(2 ** H, 0, 2 ** pairW) | dict(g=Rec(limit=I("sec.ship.dl")), u=2, W=d + 1))) for m, H in (("Rom", pairH), ("Qrom", pairQ)) for s in V)
more |= dict(pairDay=pair(1), pairYear=pair(365))
values |= {"end.pair.H": pairH, "end.pair.Q": pairQ, "end.pair.W": pairW, "end.clientDays": days(*limited[0])}
proved = re.findall(r"theorem pair_q?rom .*?\(counts (\d+)\).*?≤ 1 / 2 \^ (\d+)", kit := numerals((LEAN / "Witness/IndShippedDefaults.lean").read_text()), re.S)  # the exchange over a day in Lean, with fewer queries in the QROM
if len({x[1] for x in proved}) != 1 or int(proved[0][0]) != pairH or int(proved[1][0]) > pairQ or f"0, 2 ^ {pairW}, 2 ^ {pairW}, 2 ^ {pairW}⟩" not in kit or set(re.findall(r"strays 86400 2 w (\d+)\) 0", kit)) != {"2"} or I("ind.runs") != I("client.runs"): missing.append("pair_rom and pair_qrom are for other counts")
values |= {"end.pair.lean": proved[0][1], "end.pair.leanQ": proved[1][0]}
values |= {"end." + k: down(x) for k, x in more.items()} | {"end.mix.H": mixH, "end.mix.Q": mixQ}
single = [(c, x.format(q=rec["prf.q"], mixH=mixH, **{k: down(v) for k, v in more.items()})) for c, x in (
    ("traced", "ROM with traces: the reductions for POPRF, passwords and forgery with all calls query the PRF at 2^{q} points after 2^{trE} requests or 2^{trW} sessions"),
    ("harden", "the PRF is queried at 2^{q} points after 2^{on} logins of other users by part (i), where these and all logins multiply, and after 2^{open} on an open channel; by part (ii) and for verdicts after 2^{alone} logins, or 2^{off} beside 2^{mixH} queries"),
    ("harden", "guessing with 2^10 and 2^20 guesses made as logins: 2^{g10} and 2^{g20} queries; when every query is a guess: 2^{search} queries, or by part (v) 2^{arg} calls of Argon2id, each with the five queries that a test of one password takes; data keys: 2^{dk} logins, open channel 2^{dkOpen}, by part (ii) 2^{dkOff}"),
    ("harden", "open channel with the capped term at the default rate, by part (ii): guessing, 2^{capU} web servers for a year beside 2^{mixH} logins; data keys, 2^{dkCap} logins at one web server over a year"),
    ("hidden", "exchange beside 2^{mixH} logins: 2^{hidden} queries; QROM, binding 2^{bind} logins, records 2^{probe} (the term for a pass apart)"),
    ("omu prf qomu uc live", "keys, each used up by the adversary's requests (by relayed sessions), ROM: forgery 2^{uEomu}, POPRF and forgery with all calls 2^{uEprf} (2^{uLprf}), POPRF with traces 2^{uEprftr} (2^{uLprftr}), passwords without traces 2^{uEpw} (2^{uLpw}), "
        "simulation with authenticated responses 2^{uEucseal} (2^{uLucseal}), failures 2^{uElive} (2^{uLlive}); QROM without traces: forgery 2^{uEq}, with all calls 2^{uEqall} (2^{uLqall})"),
    ("harden", "keys, each used up by logins, authentic channel: guessing 2^{uEyard} by part (i) and 2^{uEyardoff} by part (ii), verdicts 2^{uEdoor}; open channel (V192T): guessing 2^{uEyardcap} with the capped term, at one web server over a year; without it, and for verdicts, vacuous with one key"),
    ("priv ver qpriv", "forms for target clients, the first to end: 2^{oth} starts of other clients; QROM 2^{qoth}, and in V192 the bound on POPRIV2 passes the error of one rejected response at 2^{qothp}"),
    ("qpriv traced", "QROM: keys 2^{qkey} queries; POPRIV1 2^{qpop}, simulation 2^{qsim} and UNLINK 2^{qunl} sessions"),
    ("uc", "any response (one input): queries and finishes multiply; 2^{ucL} queries beside as many sessions as a key serves; beside 2^{mixH} sessions, 2^{q} points of the PRF after 2^{ucQ} queries; the bound for Fig. 3 starts at 2^-{jkx0}; verifiable form: 2^{ucR} rejected responses"),
    ("qprf", f"passwords by a search under one key: {min(factor):.1f} to {max(factor):.0f} times the mass with no call, so above twice the mass from the start"),
    ("live", "one honest run: 2^{run} queries, QROM 2^{qrun}; ideal world of POPRF, ROM: 2^{idH} queries or 2^{idK} keys"),
    ("client", f"exchange within a pair of clients chosen in advance, at the default limit, beside 2^{pairH} queries (QROM 2^{pairQ}) and 2^{pairW} sessions: 2^-{{pairDay}} for records in use within the same 24 hours, 2^-{{pairYear}} within the same year"),
    ("client tok desk", f"at the default limits on rejected responses the bounds become vacuous after 2^{days(*limited[0])} client-days (every client counts for the whole run and two days more), 2^{days(*limited[1])} and 2^{days(*limited[2])} store-days; "
        f"a million clients for a year give 2^-{crowd(*limited[0])}, 2^-{crowd(*limited[1])} and 2^-{crowd(*limited[2])} in V192 (the claims on tokens renew the limit every {window // 3600} hours)"))]
if lost := set(CLAIMS) - {re.split("[./]", b[0])[0] for b in J["bounds"]} - {"fips", "correct", "ct", "fault", "ind"}: missing.append(f"lean.json has no bound of {lost}")
values["q.pw.p"] = lgp
# What the text says on category 3: which ends in hash queries lie beyond the classical gates of the category, or its quantum gates at the largest depth.
H_ = lambda ks, w="free": [float(values[f"end.{k}.H.{w}"]) + keccak for k in ks.split()]
cat3 = dict(free=min(H_("req priv omu prf prf.tr perm.omu perm.prf ind client tok desk")), paid=min(H_("omu prf perm.omu perm.prf", "paid")))
if cat3["free"] < cat3c or max(H_("pw uc.seal uc.any uc.jkx yard yard.off yard.ver yard.cap door hidden svc live")) >= cat3c or max(H_("qreq qpriv qomu qall qprf qpw qlive qind qclient qtok qdesk qhidden qsvc")) - keccak + qgate >= cat3q - deep:
    missing.append("the text on category 3 does not fit the ends")
paid = lambda ks: [float(values["end." + k]) for k in ks.split()]
if min(paid("qomu.E.paid qall.E.paid login.all")) <= max(life) or max(paid("login.prf login.pw qprf.E.paid")) >= min(life) or max(paid("login.prf.tree login.pw.tree")) >= min(life) \
        or min(qlwe, key=qlwe.get) != "P192T" or len(set(qlwe.values())) != 2 or any(end(lists(b), a, ["P192T"], z) > end(lists(b), a, S, z) for b, z in ((qp, 1), (qw, twice)) for a in "HL") \
        or any(not I("q.cost.inv.lo") < min((x_ := end(lists(b), "E", [s]), log2(points(s, 2 ** x_, 0))) for s in S)[1] < I("q.cost.inv.hi") for b in (qo, qa)):
    missing.append("the text on the QROM with estimated costs does not fit the ends")
if more["oth"] <= max(life) or [s for s, x in zip(S, life) if x > more["qoth"]] != ["P192T"] or more["qothL"] >= max(life) \
        or down(end(at(find("qpriv/QCrowdT/Crowded.priv"), others), "O", ["P192T"])) != values["end.qoth"]:
    missing.append("the text on target clients does not fit the ends")
ends_of_time = lambda costs: min(end(timed(f"time/Sharp{P}.{k}", k == "poprf", costs), "H") for P in ("", "P") for k in ("omu", "poprf")) + keccak
if not 0 <= ends_of_time(False) - ends_of_time(True) < .05: missing.append("the estimated costs are no longer negligible in cat3.paid, as sec/ends says")
values |= {"cat3.free": down(cat3["free"]), "cat3.paid": down(cat3["paid"]), "cat3.w.time": max(SUITE[s].rates.weight for s in S)}

if int(rec["prf.pub"]) <= int(rec["prf.cl"]) or int(rec["prf.noqram"]) < int(rec["prf.qram"]) or min(rec["qgates"], float(values["lwe.as.qn.guess"])) <= cat3q - shallow or float(rec["prf.cl.inf"]) <= log2(l):
    missing.append("the text on the assumptions does not fit params/recorded.json")
notes = ("On the left, rows with traces become vacuous no later than the forms without, failures apart, and forgery of tokens has the counts of forgery with all calls, a post counting as {post} requests. "
    "Rejected: rejected responses of all clients. Sessions against clients are watched by the adversary. Any responses: suites with one input for each request. "
    "Allowed: the rejected responses that the limits of all clients allow, which time alone uses up. The rows for programs include traces, take an exact tie and count the rejected responses after which all clients stop; the rows for tokens have two stores. "
    "Hardening: one guess and no exposed key corrupt (after a corruption each hash query is a guess, and each answer to any user two). A login is two calls, by part (i) those of another user. Every entry includes one key, one enrolment and one login (the guess), and for accounts two names; the entries for guessing are where the bound reaches 2p. "
    "Capped: behind the honest failure count of one web server, at the default rate for a year. "
    "Keys: generated, with no further requests. * The limit of the claim, counted over the calls of the whole game; a single key retires before the limit on requests, after 2^{lo} to 2^{hi} requests. "
    "† No steps are proved, and Module-LWE is charged the T hash calls of the reduction, less than it is known to cost.").format(lo=floor(min(life)), hi=floor(max(life)), post=values["tok.batch"])
values |= {"end.pw.checks": values["end.yard.E.paid"], "end.pw.range": values["end.on"],
    "ex.clients.adv": down(SUITE["V192"].plain.e - log2(10 ** 6 * 366 * I("sec.ship.dl")))}
num = lambda cs: ", ".join(f"C{CLAIMS[c]['n']}" for c in cs.split())
heads = lambda x: 2 * ["queries", *x, "keys"]
ends_md = ("| Claim | Bound | A2, A3 zero | | | | estimated costs | | | |\n|" + "---|" * 10 + "\n" + "".join(f"| {num(c)} | {t} | {' | '.join(x).replace('*', chr(92) + '*')} |\n" if c else
    f"| | **{t}** | {' | '.join(heads(x))} |\n" for c, t, x in rows) + "\n" + notes.replace("* The", r"\* The"))
sup = lambda t: re.sub(r"2\^(-?[\d.]*\d)", r"$2^{\1}$", t).replace("*", "$^*$").replace("†", r"$^\dagger$").replace("2p.", r"$2\pG$.").replace("–", "--").replace("Keccak-f", "Keccak-$f$").replace(" T ", " $T$ ")
refs = lambda c: ", ".join(rf"\ref{{thm:{k}}}" for k in c.split())
trees = "lists kept as trees"
under = lambda c, t: t in ("QROM", trees) or c == "harden" and t.split()[0] in ("by", "open") or c == "uc" and t[0] != "s"  # a form of the row above
tables["ends"] = (r"\setlength{\tabcolsep}{4pt}\begin{tabularx}{\textwidth}{@{}l >{\raggedright}X rrrr rrrr@{}}\toprule & & \multicolumn{4}{c}{terms for A2, A3 zero} & \multicolumn{4}{c}{estimated costs inserted}\\ \cmidrule(lr){3-6}\cmidrule(l){7-10}" "\n"
    + "".join(refs(c) * (t != trees) + " & " + re.sub(r"\$\^(\*|\\dagger)\$", r"\\rlap{\g<0>}", sup(r"\quad " * under(c, t) + " & ".join([t, *x]))) + "\\\\\n" if c else
              r"\addlinespace\multicolumn{2}{@{}l}{\emph{%s}} & " % t + " & ".join(rf"\emph{{{h}}}" for h in heads(x)) + "\\\\\n" for c, t, x in rows)
    + r"\bottomrule\end{tabularx}\par\smallskip\parbox{\textwidth}{" + sup(notes) + "}\n")
tables["ends-grid"] = (r"\begin{tabular}{@{}l rr rr rr rr@{}}\toprule" + "".join(r" & \multicolumn{2}{c}{%s}" % x for x in ("forgery", "all calls", "POPRF", "passwords")) + r"\\" "\n" + " & scans & trees" * 4 + r"\\\midrule" "\n" + "".join(
    sup(r"\quad " * (x[0].split()[0] == "the") + " & ".join(x)) + "\\\\\n" for x in grid) + r"\bottomrule\end{tabular}" "\n")
tables["ends-more"] = r"\begin{tabularx}{\textwidth}{@{}l >{\raggedright\arraybackslash}X@{}}\toprule" "\n" + "".join(f"{refs(c)} & {sup(x + ' ')}\\\\\n" for c, x in single) + r"\bottomrule\end{tabularx}" "\n"

for k, c in CLAIMS.items():
    values[f"claim.{k}"] = rf"\mathrm{{C{c['n']}}}"
    values[f"claim.{k}.lines"] = f"{c['lines']:,} + {c['gen']:,} in Gen/" if "lines" in c else "not counted"
values["claims.n"] = len(CLAIMS)

# Suites, field and derived figures.
def sig(x, n=3): return f"{x:.{max(0, n - 1 - floor(log2(abs(x)) / log2(10) + 1e-12))}f}"
def span(xs): a, b = min(xs), max(xs); return str(a) if a == b else rf"{a}\text{{ to }}{b}"
big = lambda x: f"{x:,}".replace(",", "{,}")
brk = lambda x: r"\allowbreak ".join(str(x)[i:i + 4] for i in range(0, len(str(x)), 4))
kB = lambda s, *k: sum(S[s]["sizes"][x] for x in k) / 1e3
for s, z in S.items():
    values |= {f"{s}.{k}": z[k] for k in ("n_main", "n_dummy", "reps", "fold", "deg", "m", "s", "slots", "qb") if k in z} | {f"{s}.kB.{k}": sig(kB(s, k)) for k in z["sizes"]}
    values |= {s + ".checks": z["slots"] - z["n_main"], s + ".kB.total": sig(kB(s, "request_mean", "response")), s + ".kB.key": sig(kB(s, "pk", "pi_pk_mean") + .002),
               s + ".kB.per_output": sig(kB(s, "request_mean", "response") / z["n_main"], 2), "intro.resp." + s: f"{kB(s, 'response'):.3f}", "intro.e." + s: SUITE[s].plain.e}
for d, r in F["rings"].items():
    values |= {f"t{d}.nsq": r["l2sq"], f"t{d}.d": d, f"t{d}.digit": sum(map(abs, r["t"])) // 2, f"t{d}": "".join(("+" if c > 0 and i else "-" if c < 0 else "") + (str(abs(c)) if abs(c) != 1 or i == 0 else "")
               + (f"Y^{{{i}}}" if i > 1 else "Y" * i) for i, c in enumerate(r["t"]) if c)}
K, one = {s: SUITE[s].plain.K for s in S}, S["V192"]
loss = {s: ceil(10 * log2(K[s] * hyb[s])) / 10 for s in S}
gal = {x.split(":")[0]: re.findall(r"ineqs (\w+) +9.1 failure bound 2\^ *(\S+) +C\(a\) unique failure 2\^ *(\S+) .*rank > 2\^(\d+)", x) for x in (ROOT / "params/evidence/mlwe/quasipoly.out").read_text().split("== ")[1:]}
if any(r[0] == "True" for k in gal if "ML-KEM" in k for r in gal[k]) or any(not any(r[0] == "True" for r in gal[s]) or any(r[0] == "True" and not float(r[2]) < 0 < float(r[1]) for r in gal[s]) for s in S):
    missing.append("the text on the quasi-polynomial algorithm does not fit quasipoly.out")
jl = [int(J) * int(b) / int(a) for J, a, b in re.findall(r"Valid (\d+) \d+ \(\d+\) \((\d+) / (\d+)\)", numerals((LEAN / "Spec/Lemmas/Math/Projection/Certs.lean").read_text()))]
values |= {"proj.lo": round(max(jl)), "proj.hi": round(min(jl))}  # J is divided by these, so the larger gives the low end
leo_key, leo = recorded.kB("leo.key"), recorded.kB("leo.req", "leo.resp")
rivals = [recorded.kB(k + ".req", k + ".resp") for k in ("leo", "tleo", "ag.lo", "ag.hi")]  # the rows of figures/cost.png
values |= {"out.evals.lo": recorded.cut(min(rivals)), "out.evals.hi": recorded.cut(max(rivals)), "out.p384.bytes": recorded.number("p384.key"),
    **{f"out.{k}": f"{recorded.kB(k):.3f}" for k in ("p384.key", "r255.key")}, "out.r255.eval": f"{recorded.kB('r255.eval'):.2f}", "out.addg.big.MB": recorded.cut(recorded.kB("addg.big.key") / 1e3)}
if kB("V192", "request_mean", "response") >= leo: missing.append("V192 is no longer smaller than LeOPaRd, as sec/related says")
cv = [lean("Spec/Math/Nizk/Client.lean", r"def cv : ℕ := (.*?)\n", c=Rec(μ=z["client"]["mu"], l=z["client"]["ell"], logN=z["client"]["log_d"])) for z in S.values()]
kv = [lean("Spec/Math/Nizk/Key.lean", r"theorem sys_costs .*?\n(.*?) :=", c=Rec(l=z["pk"]["ell"], logD=z["pk"]["log_d"])) for z in S.values()]
gap = [floor(z["pk"]["lad_g"]["log2_s"] - log2(z["pk"]["jg"] * z["tau"] * (z["deg"] * z["m"] * (2 * z["n"] + z["m"]) + z["accept"]["lift_mean"]) / 2) / 2) for z in S.values()]
last = lambda name: max(eval(re.findall(r"\(([\d -]+)\)", t.split(":=")[0])[-1]) for t in source(name))
few = [eval(x.replace("^", "**")) for x in re.findall(r"Separates A .*?\(few (\([^=]*?\)|\d+) [(\d]", numerals((LEAN / "Witness/ServerRefuted.lean").read_text()))]
rate = lambda r: "(" + ", ".join((f"{x // (x & -x)} \\cdot " if x & (x - 1) else "") + f"2^{{{(x & -x).bit_length() - 1}}}" for x in (r.test, r.byte)) + ", %d)" * (r is not long) % ((r.weight,) * (r is not long)) + ")" * (r is long)
long = SUITE["V192"].Rates_long
values |= {"rec." + k: v for k, v in rec.items()} | {
    "p": brk(p), "p.bits": p.bit_length(), "l": r"\cdot\allowbreak ".join(F["l_factors"]), "l.log2": f"{log2(l):.1f}", "g.log2": f"{log2(g):.1f}", "l.near": round(log2(l)), "g.near": round(log2(g)),
    "l.factor_bits.min": int(F["l_factors"][0]).bit_length(), "l.factor_bits.max": int(F["l_factors"][-1]).bit_length(), "g.cof": brk(cof), "g.cof.bits": cof.bit_length(),
    "spec.digest_bits": 8 * I("spec.digest_bytes"), "spec.wide_bytes": 8 * I("spec.wide_words"), "spec.kref_bytes": 1 + I("spec.digest_bytes"),
    "span.bses": span([SUITE[s].plain.b for s in S]), "span.K": span(list(K.values())), "as.loss.max": max(loss.values()), "span.qb": span([z["qb"] for z in S.values()]), "span.client.grind": span([z["client"]["grind"] for z in S.values()]), "span.pk.grind": span([z["pk"]["grind"] for z in S.values()]),
    "proj.c": one["c"], "eps_bits": one["eps_bits"], "nizk.kappa": json.loads((ROOT / "params/suites.json").read_text())["kappa"], "nizk.tt2": 2 * I("nizk.tt"),
    "nizk.min.zk": min(int(re.search(r"\^ (\d+)\)⁻¹ \+ \(4", source(f"cl_{s}_zk")[0])[1]) for s in S), "nizk.max.cv": max(cv),
    "nizk.max.kv": max(kv), "nizk.min.gap": min(gap), "nizk.max.gap": max(gap),
    "smp.pool": I("smp.pool1") - 1, "smp.step": f"{I('step.a')}/{I('step.b')}",
    "intro.gain": span([round((z["t_s1sq"][0] / z["t_s1sq"][1] * z["pk"]["groups"][0]["f2"] * z["deg"] / 2 / int(z["sigma1_sq"])) ** .5) for z in S.values()]),
    "intro.first.V192": round(kB("V192", "pk", "pi_pk_mean", "request_mean", "response")), "intro.leopard.first": floor(leo_key + leo),
    **{"intro.even." + s: floor((kB(s, "pk", "pi_pk_mean") - leo_key) / (leo - kB(s, "request_mean", "response"))) + 1 for s in ("V192", "V192T")},
    "intro.rfc.kB": f"{recorded.kB('p384.eval'):.2f}", "intro.rfc.ratio": round(kB("V192", "request_mean", "response") / recorded.kB("p384.eval")),
    "as.answers": ceil(log2(p) / log2(l)), "as.g.small": g // cof, "g.smooth": g // cof, "as.g.big_bits": cof.bit_length(), "as.g.forced": 2 * max(z["d"] for z in S.values()),
    "as.l.factors": len(F["l_factors"]), "as.l.half": f"{log2(l) / 2:.1f}", "as.life.min": floor(min(life)), "as.life.max": floor(max(life)),
    "as.gal.cost": min(int(r[3]) for s in S for r in gal[s] if r[0] == "True"), "as.after.min": floor(rec["least"] - max(loss.values())),
    "as.loss.leak": ceil(10 * max(log2(SUITE[s].traced.K / K[s]) for s in S)) / 10, "as.prf.margin": round(float(rec["prf.cl.inf"]) - log2(l)),
    "as.prfloss.min": ceil(10 * log2(min(K.values()))) / 10, "as.prfloss.max": ceil(10 * log2(max(K.values()))) / 10, "as.step.gates": keccak - word, "as.step.word": word,
    "as.repair.lo": I("repair.lo") / 10, "as.search": floor(I("repair.lo") / 10 + keccak), "as.grover": floor(I("repair.lo") / 10 + qgate + qdepth + 2 * log2(pi / 4)),
    "sec.coins": I("coins.b") - I("coins.a"), "sec.trace.key": I("sec.trace.c") + int(log2(NS["told"](Rec(load=1), 1).hash)), "sec.final.qb": SUITE["V192"].plain.b - SUITE["V192"].qtraced.b,
    "sec.sharp.plain": rate(SUITE["V192"].rates), "sec.sharp.tagged": rate(SUITE["V192T"].rates), "sec.sharp.long": rate(long), "sec.ship.margin": I("sec.ship.dl") - I("sec.ship.db"),
    "sponge.t0": big(I("sponge.t0")), "q.stop.short": ceil(log2(I("short"))), "q.stop.entryT": ceil(log2(2 * 8 * I("short"))), "defs.unl": rf"\tfrac{{{I('unl.a')}}}{{{I('unl.b')}}}", "defs.P192T.probes": big(I("probes") - 1),
    "defs.limit.B": 2 ** I("limit.B"), "defs.sep.T": ceil(log2(max(few))), "defs.grind.max": last("SuiteId.keyNoGrind"), "defs.tight.max": last("SuiteId.keyTight"),
    "defs.grind.bound": floor(-log2(NS["client"](SUITE["V192"].plain, 0, 2 ** I("defs.grind.T")))), "pw.yard.run": f"2^{{{I('run.a')}}}+{I('run.b')}",
    "tok.input": I("tok.kind") // 8 + I("tok.nonce") + I("tok.digest") + I("tok.keyid"), "tok.tail": I("tail") // 86400, "tok.horizon": I("horizon") // 86400, "tok.live.min": min(SUITE[s].blindBits for s in V) - 1}
if not float(values.get("inv.cheap.add", inf)) < log2(max(K.values()) * l) < float(rec["prf.cl.inf"]): missing.append("the text on unbounded queries does not fit the margins of the PRF")
if min(values["as.search"] - cat3c, values["as.grover"] - cat3q) <= 0: missing.append("the attacks on the proofs do not reach category 3")
values["cat3.margin"] = span([values["as.search"] - cat3c, values["as.grover"] - cat3q])
values["desk.rounds"] = I("desk.asks") - 1
values["tok.bytes"] = values["tok.input"] + I("tok.auth")
if "desk.lead1" in values: values["desk.lead"] = I("desk.lead1") - 1
swap = (LEAN / "Spec/Tokens/DeskSwap.lean").read_text()  # Turn and Gate, counted over the seconds of a day
day, lead, gates = I("tok.day"), I("desk.lead"), eval(re.search(r"def Gate .*? ∈ (\[.*?\])", swap)[1], {"P": I("tok.day")})
(first, before), near = map(int, re.search(r"def Turn .*? < (\d+) ∨ P ≤ t % P \+ D \+ (\d+)", swap).groups()), int(re.search(r"b ≤ t % P \+ D \+ (\d+)", swap)[1])
kinds = lambda regex: lean("Spec/Tokens/DeskKinds.lean", r"def Crowds .*?T\.card ≤ " + regex + r" \* \(T\.filter", z=1, b=S["B192"]["n_main"])  # one cell
values |= {"desk.edges": sum(t < first or day <= t + lead + before or any(t < b <= t + lead + near for b in gates) for t in range(day)),
    "desk.class.now": S["B192"]["n_main"] + kinds(r"\(min \(batch k c\) q \+ (\d+)\) \^ z"), "desk.class.rest": kinds(r"([\d *]+ \^ z)")}
# An exchange between unequal offsets: periods until the browser's timer begins a pass in a span of a minute, and visits at uniform times for one at a turn.
pause = int(grab("code/wasm/js/src/client.ts", r"a % (\d+)e3"))
values |= {"desk.cover.minute": round(1 / (1 - (1 - 60 / pause) ** 2)), "desk.turn": first + before, "desk.turn.far": day // (lead + first + before), "desk.turn.near": day // (first + before)}
# Full use of a store in a day, in counted steps: every token shown, and a pass every half hour that takes each cell through all steps of a refill.
refill = len(grab("lean/Sylvanite/Spec/Tokens/DeskIdeal.lean", r"\n  (\| marks .*?)\n").split("|")) - 1
full = I("tok.fails") // 2 * (S["B192"]["n_main"] * (1 + 2 * I("desk.go")) + 2 * day // pause * (1 + refill * I("desk.go")))
room = 2 ** (I("tok.year.steps") - I("tok.year.stores")) // 366
if full > room: missing.append("the steps of desk_year do not cover full use of the stores for a year")
values |= {"desk.year.room": floor(room / full)}

# Tables by suite. shown: logarithms in tenths of a bit, as Lean checks them.
def table(first, rows): return (r"\begin{tabular}{@{}l" + "r" * len(S) + r"@{}}\toprule " + " & ".join([first] + [rf"\suite{{{s}}}" for s in S]) + r"\\ \midrule" "\n"
    + "".join(r"\midrule" "\n" if r is None else " & ".join([r[0]] + ["$" + r",\ ".join(str(f(s)) for f in r[1:]) + "$" for s in S]) + "\\\\\n" for r in rows) + r"\bottomrule\end{tabular}" "\n")
def at(path, form="{}"):
    def f(s):
        x = S[s]
        for k in path.split("."): x = x[int(k) if k.isdigit() else k]
        zeros = len(str(x)) - len(str(x).rstrip("0"))
        return rf"{str(x).rstrip('0')}\cdot 10^{{{zeros}}}" if zeros > 5 else form.format(x)
    return f
ats = lambda title, paths, form="{}": (title, *(at(k, form) for k in paths.split()))
shown = lambda k, unit=10, form="-{:.1f}": lambda s: (lambda x: r"\text{--}" if x == "none" else form.format(int(x) / unit))(re.search(rf" {k} := (?:some )?(\w+)", source("shown_" + s)[0])[1])
of = lambda name, pattern, form="{}": lambda s: form.format(re.search(pattern, source(name.replace("<S>", s))[0])[1])
two = lambda f: lambda s: f"2^{{-{f(s)}}}" if f(s) else r"\text{--}"
tables["suites"] = table("", [("mode", lambda s: r"\text{%s}" % (("plain", "verifiable", "batch")[S[s]["mode"]] + ", tags" * (S[s]["tau"] == 2))),
    (r"outputs $\nout$, check slots $\nchk$", at("n_main"), lambda s: values[s + ".checks"]), ats(r"$N,\ d,\ n$", "deg d n"), ats(r"$m,\ \tau,\ \nct$", "m tau cts"),
    ats(r"$\lceil\log_2 q\rceil,\ d_u,\ d_v$", "qb du dv"), None, ats(r"ciphertext $\ct$", "sizes.ct"), ats("client proof, mean and maximum", "sizes.proof_mean sizes.proof_max"),
    ats("request, mean and maximum", "sizes.request_mean sizes.request_max"), ats("response", "sizes.response"), ats(r"key $\body$", "sizes.pk"),
    ats("key proof, mean and maximum", "sizes.pi_pk_mean sizes.pi_pk_max"), ("public key, maximum", of("size_<S>", r"⟨(?:\d+, ){9}(\d+)"))])
tables["bounds"] = table("", [(r"$\eps{att}$: one attempt of \Blind", shown("leanAtt", 1, "2^{{-{:.0f}}}")), (r"$\eps{ses}$: one session", two(lambda s: SUITE[s].plain.b)),
    (r"$\pmax$: one rejected response (a guess of the check slots)", two(lambda s: SUITE[s].plain.e)), (r"$\Kl$: loss on the assumptions", K.get),
    (r"$\ns + \nout$: PRF queries per request", lambda s: S[s]["slots"] + S[s]["n_main"]), (r"$(1 + \tau) m$: Module-LWE hybrids", hyb.get), (r"$c_{\mathrm{sq}}$ (QROM)", lambda s: SUITE[s].QRow_g)])
tables["errors"] = table(r"Upper block: $\log_2$; lower: plain values", [(r"projections $\eps{prj}$", shown("prj", 1, "-{:.0f}")), ("client proof: degree test", shown("clDeg")), (r"\quad sumcheck round", shown("clSum")),
    (r"\quad queries", shown("clQry")), ("key proof: degree test", shown("pkDeg")), (r"\quad batching", shown("pkBatch")), (r"\quad queries", shown("pkQry")), (r"rank $\eps{rank}$", shown("rank")),
    (r"smoothing $4 n_\beta\, \varepsilon_1(\eta)$", shown("smooth")), (r"norm tails $\varepsilon_{\mat R_0},\ \varepsilon_{\mat R_1}$", shown("d0"), shown("d1")), (r"samplers $\eps{smp}$", shown("smp")),
    (r"error probability $\pmax$", shown("pmax")), None, (r"$(\CL\Bd/L + \Wd)/(q/2)$", shown("ratio", 1000, "{:.3f}")), (r"R\'enyi loss (bits), order", shown("loss", 100, "{:.2f}"), shown("order", 1, "{:.0f}")),
    (r"$\alpha$: a \KeyGen attempt succeeds", of("<S>_keyRate", r"\((\d+) : ℕ\) / 1000", "0.{:0>3}")), (r"$\phi$: a \Blind attempt fails", of("<S>_blindFails", r"\((\d+) : ℕ\) / 1000", "0.{:0>3}")),
    *((rf"$\eps{{{e}}}$", two(lambda s, k=k: getattr(SUITE[s], k))) for e, k in (("K", "runBits"), ("B", "blindBits"), ("tag", "tagBits"))),
    ats(r"estimated: attempts of \KeyGen, \Blind succeed", "accept.keygen accept.blind"), (r"\quad one try of $\alg{TagHash}$ succeeds", lambda s: S[s]["accept"]["tag"] if S[s]["tau"] == 2 else r"\text{--}")])
priv = lambda k: of("Privacy.c<S>", rf" {k} := (\d+)")
tables["params"] = table("", [ats("identifier", "id"), ats("$q$", "q"), ats("primitive root", "gen"), ats(r"$e,\ b_{\mathrm{ext}}$", "e beta"), ats(r"$\ns,\ r_{\mathrm{b}},\ \nfold$", "slots reps fold"), None,
    ats("$L$", "weight"), ats(r"$J_0,\ J_1$", "j1 j2"), ats(r"$\pb{0}^2$", "t1_sq"), ats(r"$\pb{1}^2$", "t2_sq"), ats(r"bits of $\prj_0,\ \prj_1$", "zb1 zb2"), ats(r"$\Bd$", "B"), ats(r"$\Wd$", "W"),
    ats(r"$\CL$", "CL"), ats("$F_h^2$", "fh_sq"), None, ats(r"$\log_2 s_r,\ \log_2 s_w$", "lad_r.log2_s lad_w.log2_s", "{:.2f}"), ats(r"$\log_2 \smk{0},\ \log_2 \smk{1}$", "lad_y1.log2_s lad_y2.log2_s", "{:.2f}"),
    (r"$s_\beta,\ b_\beta$", lambda s: f"{2 ** (S[s]['lad_beta']['log2_s'] - S[s]['kappa_beta']):.1f}", at("kappa_beta")), ats(r"$\log_2 \smkk$", "pk.lad_g.log2_s", "{:.2f}"), None,
    ats(r"client: $\log_2 \nlf,\ \ncol,\ \nrow$", "client.log_d client.k client.rows"), ats(r"\quad $\nu,\ \nopen,\ \nmk$", "client.mu client.ell client.eta"), ats(r"\quad $\grind,\ \thr$", "client.grind client.a"), None,
    ats(r"key: $\log_2 \nlf,\ \ncol,\ \nrow$", "pk.log_d pk.k pk.rows"), ats(r"\quad $\nopen,\ \nmk,\ \nrep$", "pk.ell pk.eta pk.rho"), ats(r"\quad $\grind,\ \thr$", "pk.grind pk.a"),
    ats(r"\quad $\Jk$, bits of $\prj_0$", "pk.jg pk.zbg"), ats(r"\quad $\pbk^2$", "pk.tg2"), ats(r"\quad $\Bk^2$", "pk.B2"), ats(r"\quad $F_P^2$, bits, bits", "pk.groups.0.f2 pk.groups.0.fb pk.groups.0.nb"),
    ats(r"\quad $F_v^2$, bits", "pk.groups.1.f2 pk.groups.1.fb"), ats(r"\quad $F_k^2$, bits", "pk.groups.2.f2 pk.groups.2.fb"), None, ats(r"$\sigma_1^2$", "sigma1_sq"), ats(r"$\sigma_v$", "sigma_v"),
    (r"$\upsilon_0,\ k$ for $\varepsilon_{\mat R_0}$", priv("u1"), priv("k1")), (r"$\upsilon_1,\ k$ for $\varepsilon_{\mat R_1}$", priv("u2"), priv("k2"))])
kem = re.findall(r"[\d.]+", grab("params/check.out", r"ML-KEM-768([^\n]*)"))
tables["as-mlwe"] = (r"\begin{tabular}{@{}lccccccccc@{}}\toprule & $N$ & $n$ & $n+m$ & $\lceil\log_2 q\rceil$ & block & classical & quantum & gates & loss \\\midrule" "\n"
    + "".join(rf"\suite{{{s}}} & {z['deg']} & {z['n']} & {z['n'] + z['m']} & {z['qb']} & {' & '.join(mlwe[s][i] for i in (0, 2, 3, 4))} & {loss[s]} \\" "\n" for s, z in S.items())
    + rf"\midrule ML-KEM-768 & 256 & 3 & & 12 & {' & '.join(kem[i] for i in (0, 2, 3, 4))} & \\\bottomrule\end{{tabular}}" "\n")

# Times (medians, ms), lines, planted faults and runs.
# The quantum bound on the sponge that note 000012 proves, at the counts where the QROM bound on privacy ends. A session is three calls, and a block counts at most twice.
qsp = recorded.number("qsponge.a") * 2.0 ** (-I("sponge.cap") / 2) + recorded.number("qsponge.b") * 2.0 ** (-I("sponge.width") / 2)
values |= {"qsponge.end": floor(-log2(qsp) / 1.5), "qsponge.H": floor(-log2(qsp) - 1.5 * float(values["end.qreq.H.free"])),
    "qsponge.W": floor(-log2(qsp) - 1.5 * (float(values["end.qreq.W.free"]) + log2(3) + I("sponge.call") + 1))}
B, shown = json.loads((ROOT / "bench/results.json").read_text()), ("base", "v3", "a64", "chrome")
ms = lambda r, c: sig(x := B["times"][r][c]["median"] / 1e3, 3 if x >= 1 else 2) if c in B["times"].get(r, {}) else "–"
code = subprocess.run("find code/*/src -name '*.rs' ! -path '*/re*/src/*' | LC_ALL=C sort | xargs sed -s '/^#\\[cfg(test)\\]$/,$d' | sed 's|//.*||; /^ *$/d' | sha256sum | cut -c1-16", shell=True, cwd=ROOT, capture_output=True, text=True).stdout.strip()
if B["code"] != code: missing.append("bench/results.json is for other sources")
values |= {f"bench.{c}.{re.sub('[ ,]+', '.', r)}": ms(r, c) for r in B["times"] for c in B["times"][r]} | {"bench.code": B["code"], "bench.versions": "; ".join(B["versions"]),
    "perf.cpu.x86": r"\text{%s}" % B["cpu"]["x86"]["Model name"], "perf.cpu.arm": r"\text{%s}" % B["cpu"]["a64"]["Model name"].replace("-", " "),
    "perf.spread": ceil(100 * max(B["noise"][c]["pass spread"] for c in shown)), "perf.worst": ceil(100 * max(max(p := x[c]["pass medians"]) / min(p) - 1 for r, x in B["times"].items() for c in shown if c in x and "pass medians" in x[c] and (r == "Argon2id" or set(r.replace(",", "").split()) & set(S)))),
    "perf.samples": ", ".join(f"{B['times']['V192 ' + o]['v3']['samples']} ({o})" for o in ("keygen", "validate", "blind", "blind_evaluate", "finalize", "evaluate")),
    "wasm.client.kB": round(B["wasm_files"]["client.wasm"]["bytes"] / 1e3), "wasm.client.brotli": round(B["wasm_files"]["client.wasm"]["brotli"] / 1e3),
    **{f"perf.B192.{k}_per": sig(sum(B["times"]["B192 " + o]["v3"]["median"] for o in ops) / 1e3 / S["B192"]["n_main"], 2) for k, ops in (("client", ("blind", "finalize")), ("server", ("blind_evaluate",)))}}
values |= {"perf.p384." + k: round(B["times"]["P-384 VOPRF keygen"]["v3"]["median"] / recorded.number("p384." + k)) for k in ("awslc", "fast")}
if not all(1.7 < B["times"]["V192 " + o][c]["median"] / B["times"]["V192 " + o]["v3"]["median"] < 2.5 for o in ("blind", "blind_evaluate", "validate") for c in ("a64", "chrome")):
    missing.append("the times on Arm and in Chrome are no longer about twice those with AVX2")
(values["perf.keys"],) = {m[1] for r in B["times"] if (m := re.search(r"keygen, (\d+) keys", r))}
ops, ref = {"blind": r"\Blind", "blind_evaluate": r"\BlindEval", "finalize": r"\Finalize", "validate": r"\Validate"}, ["P-384 VOPRF", "ristretto255 VOPRF"]
tables["perf-time"] = (r"\setlength{\tabcolsep}{2.6pt}\begin{tabular}{@{}l" + "rrr" * 4 + r"rr@{}}\toprule" + "".join(rf" & \multicolumn{{3}}{{c}}{{{o}}}" for o in ops.values()) + r" & \KeyGen & heap\\" "\n" + " & AVX2 & Arm & wasm" * 4 + r" & AVX2 & MB\\\midrule" "\n"
    + "".join(r"\midrule " * (r == ref[0]) + (rf"\suite{{{r}}}" if r in S else r) + "".join(" & " + ms(f"{r} {o}", c).replace("–", "--") for o in ops for c in ("v3", "a64", "chrome"))
        + (f" & {ms(r + ' keygen, 150 keys', 'v3')} & {sig(max(B['peak_heap'][f'{r} {o}']['base'] for o in ops) / 1e6, 2)}" if r in S else f" & {ms(r + ' keygen', 'v3')} & --") + "\\\\\n" for r in [*S, *ref]) + r"\bottomrule\end{tabular}" "\n")
cols = {"base": "x86-64", "v3": "AVX2", "a64": "aarch64", "chrome": "Chrome"}
md = lambda head, rows: "| " + " | ".join(head) + " |\n|" + "---|" * len(head) + "\n" + "\n".join("| " + " | ".join(r) + " |" for r in rows)
times = lambda keep: md(["", *cols.values()], [[r, *(ms(r, c) for c in cols)] for r in B["times"] if "+" not in r and keep(r)])
steps_ = "keygen validate blind blind_evaluate finalize evaluate".split()
blocks = {"ends": ends_md, "times": md(["", *(f"{o}" for o in steps_)], [[f"{r}, {cols[c]}", *(ms(f"{r} {o}", c) for o in steps_)] for r in [*S, *ref] for c in cols]),
    "times-apps": times(lambda r: r.split()[0] in ("tokens", "passwords", "Argon2id") and not re.search("V192T|load|ciphertext|random", r)),
    "memory": md(["", *S], [["keygen on 150 keys, AVX2: median; mean (ms)", *(f"{ms(s + ' keygen, 150 keys', 'v3')}; {sig(B['times'][s + ' keygen, 150 keys']['v3']['mean'] / 1e3)}" for s in S)],
        ["blind, AVX2: p10; p90 (ms)", *("; ".join(sig(B["times"][s + " blind"]["v3"][k] / 1e3) for k in ("p10", "p90")) for s in S)],
        *([f"peak heap of {o} (MB)", *(sig(B["peak_heap"][f"{s} {o}"]["base"] / 1e6, 2) for s in S)] for o in ("validate", "blind", "blind_evaluate")), ["wasm memory (MB)", *(sig(B["sizes"][s]["wasm memory"] / 1e6, 2) for s in S)]])}
lines = lambda *globs: sum(len(f.read_text().split("#[cfg(test)]\nmod ")[0].splitlines()) for x in globs for f in ROOT.glob(x))
crates = lambda f: [f"code/{c}/src/**/*.rs" for c in (ROOT / f).read_text().split()]
values |= {"loc." + k: big(lines(*x)) for k, x in {"extract": ["tools/extract.py", "tools/subset.rs"], "raw": ["tools/raw.py", "tools/Raw.lean"], "second": ["tools/second/*.*", "lean/Second/Ref.lean", "lean/Second/Elab.lean"],
    "meta": ["lean/Meta/Instrument.lean", "lean/Meta/Simulate.lean", "lean/Meta/Calls.lean", "lean/Meta/Num.lean"], "instrument": ["lean/Meta/Instrument.lean", "lean/Meta/Simulate.lean", "lean/Meta/Calls.lean"], "prim": ["lean/**/Ct/Prim.lean"], "rust.translated": crates("tools/verified-crates"),
    "rust.proof": crates("tools/proof-crates"), "rust.core": ["code/core/src/**/*.rs"]}.items()}
kept = {Path(x).name: (ROOT / x).read_text() for x in subprocess.run(["git", "ls-files", "results"], cwd=ROOT, capture_output=True, text=True).stdout.split()}
values["headers.chrome"] = re.match(r"\D*(\d+)", head_ := (ROOT / "results/headers.txt").read_text())[1]
if head_.count("\nok ") != 5: missing.append("results/headers.txt does not show what USE.md says")
values["read.all"] = big(int(re.search(r"together: (\d+)", kept["reading.md"])[1]))
pairs = [c for l_ in (ROOT / "results/mutate/items.tsv").read_text().splitlines() if l_[0] != "#" and [*ROOT.glob("*/%s/src/%s*" % tuple(l_.split("::")[:2]))] for c in l_.split("\t")[2].split() if c[1] != "X"]
codes = [c[0] for c in pairs]
muts = {m.split(" |")[0] for f in ROOT.glob("tools/mutate-spec/*.mut") if f.stem != "control" for m in re.split(r"^## ", f.read_text(), flags=re.M)[1:]}
spec = [r for r in ((l_ + "\t").split("\t") for l_ in (ROOT / "results/mutate-spec.tsv").read_text().splitlines()[1:]) if r[0] in muts]
ran, bare = [r[3] == "killed" for r in spec], [f"C{c['n']}" for n_, c in CLAIMS.items() if not any(n_ in re.findall(r"\w+", r[4]) for r in spec)]
weak = [r for r in spec if r[2] == "weaker"]
values |= {"mut.weak.cases": len(weak), "mut.weak.control": sum(r[8] != "" for r in weak), "mut.weak.rest": sum(r[8] == "" for r in weak)}
read_ = set(re.findall(r"\b(Spec\.[\w.]+) \d", kept["reading.md"]))
hit = {x.replace("/", ".") for f in ROOT.glob("tools/mutate-spec/*.mut") for x in re.findall(r"^@\*? (\S+)\.lean", f.read_text(), re.M)}
values |= {"mut.spec.files": len(read_ & hit), "read.files": len(read_)}
values["mut.spec.all"] = big(len(muts))
if "without a mutant: 0\n" not in kept["mutants-code.txt"]: missing.append("SOUNDNESS.md says that every function has a mutant")
values |= {"mut.code.untranslated": big(codes.count("R")), "mut.code.same": big(codes.count("="))}
plants = int((ROOT / "tools/selftest/planted").read_text())  # the gate fails if it accepts a planted fault or counts another number
sets = [kept[f"mutants-{s}.txt"] for s in re.findall(r"^\[(\w+)\]", (ROOT / "mutants.toml").read_text(), re.M)]
ran_ = sum(int(r[1]) - int(r[2]) - int(r[3]) for t_ in sets for r in (l_.split("\t") for l_ in t_.split("\n\n")[1].splitlines()[1:]))  # less those that do not build or give the same program
hand = "".join(kept[f"mutants-hand-{s}.txt"] for s in ("hosts", "tokens"))
values["mut.host.timeout"] = sum(t_.count("\ntimeout\t") for t_ in sets)
for k, (n_, no) in dict(hand=(hand.count("\nrefused\t") + hand.count("\nmissed\t"), hand.count("\nrefused\t")), tests=(codes.count("K"), sum(c[0] == "K" and c[1] in "ECT" for c in pairs)), host=(ran_, ran_ - sum(t_.count("\nsurvived\t") for t_ in sets)), code=(len(codes), sum(c in "KR" for c in codes)), spec=(len(ran), sum(ran)), gate=(plants, plants)).items():
    values |= {f"mut.{k}.cases": big(n_), f"mut.{k}.refused": big(no), f"mut.{k}.accepted": big(n_ - no)}
