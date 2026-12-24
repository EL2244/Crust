#!/usr/bin/env python3
"""parts.py CHAIN..: writes SmallBase/Math/Parts<Chain>.lean: the parts of a chain play the formulas that gen/chains/chains.txt names."""
import glob, os, random, re, sys
os.chdir(os.path.dirname(os.path.abspath(__file__))); code = "../../../../code/small/"
P = 2 ** 127 - 1
other = {"seam-scaled-9r2": "madd-ready-to-ahead-11m7s"}      # the same results, from a state that need not be a double
h = open(code + "c/chains.h").read()
steps = [(c, *map(int, r)) for c, *r in re.findall(r"\{([A-Z]+), (\d+), (\d+), (\d+), (\d+)\}", h)]
rows = {n: [int(x) for x in l.split(",")] for l, n in re.findall(r"\{\{(.*?)\}\}, /\* (\w+)", h)}
py = lambda e: e.replace("^", "**").replace("'", "_")
names = lambda e: re.findall(r"[A-Za-z_][\w']*", e)
def lean(e):      # products are written by juxtaposition
    t = re.findall(r"[A-Za-z_][\w']*|\d+|\^2|\S", e); o = []
    for a in t:
        if o and re.match(r"[\w(]", a) and re.match(r"[\w)]|\^2", o[-1]): o.append("*")
        o.append(a)
    return " ".join(o).replace("^2", "^ 2").replace("( ", "(").replace(" )", ")").replace("- ", "-", 1) if o[0] == "-" else " ".join(o).replace("^2", "^ 2").replace("( ", "(").replace(" )", ")")
def catalogue(f):
    f = other.get(f, f); m = "".join(w.capitalize() for w in f.split("-")); p, = [x for x in glob.glob(f"../../Formulas/*/{m}.lean")]
    t = re.search(r"(?s)theorem lines .*?prog.eval \[(.*?)\] = \[(.*?)\].*?\(κ : (?:∀ (.*?),)?(.*?)Γ\) : Γ", open(p).read())
    return p[6:-5].replace("/", "."), f.replace("-", "_"), t[1].split(", "), t[2].split(", "), (t[3] or "").split(), [l.strip().split(" = ") for l in t[4].split("→") if l.strip()]
def show(L):
    s = " + ".join((a if c == 1 else f"({c})" if a == "1" else f"({c}) * {a}") for a, c in L.items() if c)
    return f"({s})" if s else "0"
def solve(atoms, samples, target):      # target as a sum of atoms with small whole coefficients, if it is one
    M = [[s[a] for a in atoms] + [t] for s, t in zip(samples, target)]; piv = []
    for c in range(len(atoms)):
        r = next((i for i in range(len(piv), len(M)) if M[i][c]), None)
        if r is None: continue
        k = len(piv); M[k], M[r] = M[r], M[k]; v = pow(M[k][c], -1, P); M[k] = [x * v % P for x in M[k]]
        for i in range(len(M)):
            if i != k and M[i][c]: f = M[i][c]; M[i] = [(x - f * y) % P for x, y in zip(M[i], M[k])]
        piv.append(c)
    if any(r[-1] for r in M[len(piv):]): return None
    L = {atoms[c]: (M[i][-1] + P // 2) % P - P // 2 for i, c in enumerate(piv)}
    return {a: c for a, c in L.items() if c} if all(abs(c) < 10 ** 9 for c in L.values()) else None
def part(chain, k, title, state, text):
    v = rows[chain]; n = v[8]; low = chain.lower().replace("_f", "F"); room = {i: f"g{i}" for i in range(n)} | {254: "0", 255: "1"}
    lin = {x: {x: 1} for x in room.values()} | {"0": {}}; defs, binders, intro = {}, [], []
    for c, m, d, a, b in steps[v[9 + k]:v[10 + k]]:
        new = []
        for j in range(m):
            x, y = room[a + j], room[a + j if c == "SQR" else b + j] if c != "FILL" else None
            if c == "FILL": new.append(x); continue
            w = f"v{len(binders)}"; binders.append(f"∀ {w} : K, {w} = {x} {dict(ADD='+', SUB='-').get(c, '*')} {y} →"); new.append(w)
            if c in ("MUL", "SQR"): defs[w] = (lin[x], lin[y]); lin[w] = {w: 1}; intro += [w, "h" + w]
            else: s = 1 if c == "ADD" else -1; lin[w] = {t: lin[x].get(t, 0) + s * lin[y].get(t, 0) for t in {**lin[x], **lin[y]}}; intro += ["_", "rfl"]
        room.update({d + j: w for j, w in enumerate(new)})
    atoms = ["1"] + [f"g{i}" for i in range(11)] + list(defs)
    val = lambda L, s: sum(c * s[a] for a, c in L.items()) % P
    def sample(free=()):
        s = {a: random.randrange(P) for a in atoms} | {"1": 1}
        for w, (a, b) in defs.items():
            if w not in free: s[w] = val(a, s) * val(b, s) % P
        return s
    samples = [sample() for _ in range(len(atoms) + 3)]
    forms, proof = {}, [f"have n{w} : {w} = {show(a)} * {show(b)} := h{w}.trans (by ring)" for w, (a, b) in defs.items()]      # names of the catalogue as sums of atoms
    def value(e, s):
        return eval(py(e), {}, {py(x): (val(forms[x], s) if type(forms[x]) is dict else value(forms[x], s)) if x in forms else s[x] for x in names(e)}) % P
    def below(e): return [y for x in names(e) if x in forms for y in [x] + (below(forms[x]) if type(forms[x]) is str else [])]
    def close(e, L):      # the products to open, so that e = L is an identity
        old = {a for x in below(e) if type(forms[x]) is dict for a in forms[x]}
        while True:
            opened, todo = [], [a for a in L if a in defs and a not in old]
            while todo:
                if (w := todo.pop()) not in opened: opened.append(w); todo += [a for f in defs[w] for a in f if a in defs and a not in old]
            s = sample(set(defs) - set(opened))
            if value(e, s) == val(L, s): break
            old.remove(max((a for a in old if a in defs), key=lambda a: int(a[1:]))); L = {a: 0 for a in defs if a not in old} | L
        rules = list(dict.fromkeys("a" + x for x in below(e))) + ["n" + w for w in opened]
        return f"simp only [{', '.join(rules)}] <;> ring" if rules else "ring"
    env = dict(zip(state, (f"g{i}" for i in range(6)))) | dict(zip("x n x2 n2 ff".split(), (f"g{i}" for i in range(6, 11))))
    mids, evals, imports = [], [], []
    for line in [x.strip() for l in text for x in l.split(";")]:
        left, right = line.split(" = "); head = right.split()
        if not os.path.exists(code + f"gen/chains/{head[0]}.formula"):
            env[left] = "(" + re.sub(r"[A-Za-z_][\w']*", lambda m: env[m[0]], lean(right)) + ")"; continue
        mod, ns, ins, outs, inner, lines = catalogue(head[0]); i = len(evals); imports.append(mod)
        local = {x: env[a] for x, a in zip(ins, head[1:])} | {x: f"{x.replace(chr(39), '')}_{'o' * (x in outs)}{i}" for x in outs + inner}
        o = [local[x] for x in outs]; mids += o; evals.append(f"Formulas.{ns}.prog.eval [{', '.join(local[x] for x in ins)}] = [{', '.join(o)}]")
        proof.append(f"obtain ⟨{', '.join(o)}, ε{i}⟩ := Formulas.{ns}.shape {' '.join('(' + local[x] + ')' for x in ins)}")
        proof.append(f"refine Formulas.{ns}.lines ε{i} fun {' '.join([local[x] for x in inner] + ['e' + local[x] for x, _ in lines])} => ?_")
        for x, e in lines:
            e = re.sub(r"[A-Za-z_][\w']*", lambda m: local[m[0]], e); L = solve(atoms, samples, [value(e, s) for s in samples])
            proof.append(f"have a{local[x]} : {local[x]} = {show(L)} := by rw [e{local[x]}] <;> ({close(e, L)})" if L is not None else f"have a{local[x]} := e{local[x]}")
            forms[local[x]] = L if L is not None else e
        env.update({a: x for a, x in zip(left.split(), o) if a != "_"})
    places, want = (list(range(12, 16)), ("X ZZ X2 ZZ2" if v[7] else "X N ZZ ZZZ").split()) if k == 3 else (list(range(len(state))), state)
    proof.append(f"refine ⟨l, {''.join(m + ', ' for m in mids)}{''.join(f'ε{i}, ' for i in range(len(evals)))}e.trans {'(congrArg₂ _ ?_ ' * len(want)}rfl{')' * len(want)}⟩")
    proof += ["· " + close(env[x], lin[room[p]]) for p, x in zip(places, want)]
    o = f"(ringOps K).play Chain.{low}.{title} ((List.range {n}).map g)"
    g = lambda t: re.sub(r"\bg(\d+)\b", r"(g \1)", t)
    name = low + title.capitalize()
    return imports, g(f"def {name} (g : ℕ → K) (o : List K) : Prop := o.length = {n} ∧ {'∃ ' + ' '.join(mids) + ', ' if mids else ''}" + "".join(e + " ∧\n  " for e in evals) +
        f"read o {places} = [{', '.join(env[x] for x in want)}]\n"
        f"theorem {low}_{title} {{r : List K}} (hr : r.length = {n}) : {name} (r.getD · 0) ((ringOps K).play Chain.{low}.{title} r) := room (P := {name}) (fun g => by\n"
        f"  have κ {{Γ : Prop}} (κ : {' '.join(binders)}\n      ({o}).length = {n} → read ({o}) {places} = [{', '.join(room[p] for p in places)}] → Γ) : Γ :=\n"
        f"    κ {'_ rfl ' * len(binders)}(by kernel_exact (Eq.refl {n})) (by kernel_exact (Eq.refl (read ({o}) {places})))\n"
        f"  refine κ ?_\n  rintro {' '.join(intro)} l e\n" + "".join(f"  {l}\n" for l in proof)[:-1] + ") hr\n\n")
text = open(code + "gen/chains/chains.txt").read()
for chain in sys.argv[1:] or rows:
    random.seed(1)
    m = re.search(rf"(?s)chain {chain} .*?\nstate (.*?)\nenter\n(.*?)twice\n(.*?)seam\n(.*?)leave\n(.*?)(\n\n|$)", text)
    l = [part(chain, k, t, m[1].split(), m[2 + k].strip().split("\n")) for k, t in enumerate(("enter", "twice", "seam", "leave")) if m[2 + k]]
    open(f"../../SmallBase/Math/Parts{chain.title().replace("_", "")}.lean", "w").write("-- Generated by Small/Methods/parts.py. Do not edit.\nimport NistP.SmallBase.Math.ChainRoom\n" +
        "".join(f"import NistP.{i}\n" for i in dict.fromkeys(i for x in l for i in x[0])) + f"/-! # The parts of the chain {chain} play formulas of the catalogue -/\n"
        "namespace NistP.SmallBase\nvariable {K : Type} [Field K]\nset_option maxRecDepth 100000\nset_option maxHeartbeats 2000000\nset_option linter.all false\n\n" + "".join(x[1] for x in l) + "end NistP.SmallBase\n")
