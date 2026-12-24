"""The bounds of the claims as Lean states them (lean.json, from Export.lean): as functions and as TeX."""
import ast, json, re, subprocess
from math import inf, isqrt, log2
from types import SimpleNamespace
from repo import HERE, ROOT


class Tidy(ast.NodeTransformer):
    """Reduces sums and products with 0, products with 1, decided branches and fields of records that are written out."""
    def visit_BinOp(self, e):
        a, b = (self.generic_visit(e).left, e.right)
        c = lambda x, v: isinstance(x, ast.Constant) and x.value == v
        if isinstance(e.op, ast.Mult): return a if c(a, 0) or c(b, 1) else b if c(b, 0) or c(a, 1) else e
        return a if isinstance(e.op, ast.Add) and c(b, 0) else b if isinstance(e.op, ast.Add) and c(a, 0) else e
    def visit_IfExp(self, e):
        return (e.body if e.test.value else e.orelse) if isinstance(self.generic_visit(e).test, ast.Constant) else e
    def visit_Attribute(self, e):
        v = self.generic_visit(e).value
        if not (isinstance(v, ast.Call) and v.func.id in ("rec", "but")): return e
        return next((k.value for k in v.keywords if k.arg == e.attr), ast.Attribute(v.args[0], e.attr) if v.args else e)
    def visit_Call(self, e):  # but(x, f=..): x with some fields changed
        if self.generic_visit(e).func.id != "rec": return e
        same = [k for k in e.keywords if isinstance(k.value, ast.Attribute) and k.value.attr == k.arg]
        if len(same) < 4 or len({ast.unparse(k.value.value) for k in same}) > 1: return e
        return ast.Call(ast.Name("but"), [same[0].value.value], [k for k in e.keywords if k not in same])


def export():
    """The text of lean.json, from the built tree."""
    subprocess.run([ROOT / "tools/lk", "build", "Challenge"], capture_output=True, check=True)
    out = subprocess.run([ROOT / "tools/lk", "env", "lean", "-DmaxHeartbeats=0", "-DmaxRecDepth=8000", HERE / "Export.lean"], capture_output=True, text=True)
    j, tidy = json.loads(out.stdout), lambda s: ast.unparse(Tidy().visit(ast.parse(s)))
    line = lambda x: json.dumps(x, ensure_ascii=False)
    bounds = dict.fromkeys(line([p, of, tidy(b), [tidy(g) for g in given]]) for p, of, b, given in j["bounds"])
    used = {m for x in bounds for m in re.findall(r"\bS\.(\w+)", x)}
    return ('{"defs": {\n' + ",\n".join(f"{line(k)}: {line([n, ps, tidy(b)])}" for k, (n, ps, b) in sorted(j["defs"].items())) + '},\n"suite": {\n'
            + ",\n".join(f"{line(k)}: {line({s: tidy(x) for s, x in v.items()})}" for k, v in j["suite"].items() if k in used) + '},\n"bounds": [\n' + ",\n".join(bounds) + "]}\n")


class Rec(SimpleNamespace):
    def __getattr__(self, k): return 0  # counts that are not named are zero


J = json.loads((HERE / "lean.json").read_text()) if (HERE / "lean.json").exists() else {"defs": {}, "suite": {}, "bounds": []}
NS = dict(rec=Rec, but=lambda x, **k: Rec(**vars(x) | k), rt=lambda x: x ** .5, isqrt=lambda x: x if x == inf else isqrt(int(x)), sub=lambda a, b: max(a - b, 0), inf=inf)
for k, (_, ps, b) in J["defs"].items(): NS[k] = eval(f"lambda {', '.join(ps)}: {b}", NS)
SUITE = {s: Rec(**{k: eval(v[s], NS) for k, v in J["suite"].items() if s in v}) for s in J["suite"].get("plain", {})}


missing, HARD = [], ("assumed", "hardSum", "solves", "mlweAdv", "prfAdv")  # the terms for A2 and A3


def find(path, of=None, nth=0):
    """A bound: (expression, conditions)."""
    found = [(b, g) for p, o, b, g in J["bounds"] if p == path and (o == of if of else o not in ("Uses", "Frugal", "FrugalM", "Run", "Cost"))]
    return found[nth] if nth < len(found) else missing.append(f"lean.json: no bound {path}")


def value(bound, suite, hard=0.0, **env):
    """Its value in a suite, with the variables that conditions bound from below at their least values; inf outside its limits.
    A bound for verifiable suites has no value in another suite."""
    NS["adv"] = lambda a: env["adv_" + a] if "adv_" + a in env or a not in HARD else hard  # any other term must be given
    env = NS | dict(S=SUITE[suite]) | env
    for g in bound[1]:
        l, op, r = re.split(r" (<=|<|==) ", g)
        if op == "==" and r == "u + 1": env["u"] = eval(l, env) - 1
        elif op == "==" and l.isidentifier(): env[l] = eval(r, env)
        elif op == "<=" and r.isidentifier(): env[r] = max(env.get(r, 1), eval(l, env))
        elif op == "<=" and r == "x.snd.snd": env["x"].snd.snd = eval(l, env)
        elif op == "<=" and l.isidentifier() and l in env and re.fullmatch(r"[\d *]+", r) and not eval(g, env): return inf
        elif op == "<" and l.startswith(("n.", "x.")) and not eval(g, env): return inf
        elif g == "S.verifiable == 1" and not eval(g, env): raise ValueError(f"the bound is for verifiable suites, not {suite}")
    return eval(bound[0], env)


def reach(f):
    """log2 of the x at which f(x) reaches 1."""
    lo, hi = 0.0, 255.0
    for _ in range(50): lo, hi = ((lo + hi) / 2, hi) if f(2 ** ((lo + hi) / 2)) < 1 else (lo, (lo + hi) / 2)
    return lo


def tex(e, sym, call, outer=0):
    """TeX for an expression, with sym for names and fields and call for definitions."""
    if isinstance(e, str): e = ast.parse(e).body[0].value
    go = lambda x, o=0: tex(x, sym, call, o)
    par = lambda s, level: rf"({s})" if outer > level else s
    match e:
        case ast.Constant(value=v): return f"2^{{{v.bit_length() - 1}}}" if v > 999 and v & (v - 1) == 0 else str(v)
        case ast.Name() | ast.Attribute(): return sym[ast.unparse(e)]
        case ast.BinOp(a, ast.Add(), b): return par(f"{go(a, 1)} + {go(b, 1)}", 1)
        case ast.BinOp(a, ast.Mult(), b): return par(go(a, 2) + (r" \cdot " if go(b, 2)[0].isdigit() else r"\,") + go(b, 2), 2)
        case ast.BinOp(a, ast.Pow(), b): return par(f"{go(a, 4)}^{{{go(b)}}}", 3)
        case ast.BinOp(a, ast.Div(), ast.BinOp(ast.Constant(2), ast.Pow(), b) as d):
            small = sym.get("1 / " + ast.unparse(d)) or f"2^{{-{go(b, 2)}}}"
            return small if ast.unparse(a) == "1" else par(go(a, 2) + (r" \cdot " if go(a, 2)[-1].isdigit() else r"\,") + small, 2)
        case ast.BinOp(a, ast.Div(), b): return rf"\tfrac{{{go(a)}}}{{{go(b)}}}"
        case ast.Call(ast.Name("rt"), [a]): return rf"\sqrt{{{go(a)}}}"
        case ast.Call(ast.Name("isqrt"), [a]): return rf"\lfloor\sqrt{{{go(a)}}}\rfloor"
        case ast.Call(ast.Name("adv"), _): return sym["adv"]
        case ast.Call(ast.Name("max" | "min" as f), xs): return rf"\{f}({', '.join(map(go, xs))})"
        case ast.Call(ast.Name(f), xs): return re.sub(r"#(\d)", lambda m: go(xs[int(m[1])]), call[f])
