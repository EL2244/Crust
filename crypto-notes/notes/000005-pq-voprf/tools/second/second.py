"""A second translation of a Rust crate to Lean, from rustc's THIR (thir.rs), sharing no code with
Charon or Aeneas. For each function or constant f it writes a definition Twin.f, whose calls go to Aeneas's definitions,
and the claim that whatever Aeneas's f returns, Twin.f returns. It uses the same models of Rust's library.

Meaning. References are erased. A variable is a sequence of let-bound values. A function also returns the final values of
its &mut parameters. A &mut borrow copies the value out and writes it back when the borrow ends: after the call that takes
it, or, for a borrow held in a variable, before the lender is next used. The borrow checker makes this exact, and the
program refuses if a borrower is used after that point or if the lender changed in between.
"""
import sys
from collections import defaultdict

sys.setrecursionlimit(100000)


class Refuse(Exception):
    pass


INT = {f"{s}{n}": f"{s.upper()}{n}" for s in "ui" for n in ("8", "16", "32", "64", "128", "size")}
UNIT = {"k": "tuple", "ts": []}
VEC, OPTION, BOX = ["alloc", "vec", "Vec"], ["core", "option", "Option"], ["alloc", "boxed", "Box"]
NAMES, IMPLS, ASSOC = set(), [], {}  # Aeneas's names; impls and associated types of the translated crates
esc = lambda s: f"«{s}»"
par = lambda s: esc(s + "''g")  # a generic parameter; its own name could hide a Lean name such as true
strip = lambda t: strip(t["t"]) if t["k"] in ("ref", "mut") else t
library = lambda p: p[0] in ("core", "alloc", "std")
dotted = lambda p: ".".join(p) if library(p) else "_root_." + ".".join(p)


def has_mut(t):
    return t["k"] == "mut" or any(has_mut(x) for x in [t.get("t")] + t.get("ts", []) + t.get("args", []) if x and x["k"] != "const")


def lit(t, v):
    if t["k"] == "bool":
        return "true" if v else "false"
    if t["k"] not in INT:
        raise Refuse(f"literal of type {t}")
    return f"closed% ({v})#{t['k']}" if v < 0 else f"closed% {v}#{t['k']}"


def const(c):
    if c["k"] == "param":
        return par(c["name"])
    if c["k"] == "lit":
        return lit(c["ty"], c["v"])
    raise Refuse(f"constant {c}")


def arg(a):
    return f"({const(a['c'])})" if a["k"] == "const" else ty(a)


def args(xs):
    """Types, then constants."""
    return " ".join(map(arg, sorted(xs, key=lambda a: a["k"] == "const")))


def assoc(tr, name):
    if tr["args"][0]["k"] != "param":
        raise Refuse("associated type")
    return esc(f"{tr['args'][0]['name']}'{tr['path'][-1]}'{name}")


def ctor(a, n):
    name = a["variants"][n]
    return name.lower() if a["path"] == OPTION else esc(name)


def ty(t):
    k = t["k"]
    if k == "assoc":
        return assoc(t["of"], t["name"])
    if t.get("path") == BOX:
        return ty(t["args"][0])
    if k in INT:
        return "Std." + INT[k]
    if k in ("ref", "mut"):
        return ty(t["t"])
    if k == "tuple":
        return "(" + " × ".join(map(ty, t["ts"])) + ")" if t["ts"] else "Unit"
    if k == "adt":
        return f"({'Option' if t['path'] == OPTION else dotted(t['path'])} {args(t['args'][:1] if t['path'] == VEC else t['args'])})"
    if k == "array":
        return f"(Std.Array {ty(t['t'])} ({const(t['n'])}))"
    if k == "slice":
        return f"(Slice {ty(t['t'])})"
    if k in ("bool", "param", "str", "!"):
        return {"bool": "Bool", "str": "Str", "!": "Unit"}.get(k) or par(t["name"])
    raise Refuse(f"type {t}")


def tup(xs):
    return xs[0] if len(xs) == 1 else "(" + ", ".join(xs) + ")"


def proj(x, i, n):
    """Component i of the n-tuple x."""
    return x + ".2" * i + (".1" if i < n - 1 else "")


def prod(ts):
    return "(" + " × ".join(ts) + ")" if ts else "Unit"


def impl_name(self_ty, trait):
    """Aeneas's name for the impl of a trait for a type of a translated crate: type, trait, and more that is looked up."""
    p = trait["path"][:2] + trait["path"][-1:] if library(trait["path"]) else trait["path"]
    start = dotted(self_ty["path"]) + ".Insts." + "".join(x[:1].upper() + x[1:] for x in p)
    found = [n for n in NAMES if n.startswith(start) and "." not in n[len(start):]]
    if len(found) != 1:
        raise Refuse(f"no single name {start}")
    return found[0]


def subst(x, env):
    if isinstance(x, dict) and x.get("k") == "param" and x["name"] in env:
        return env[x["name"]]
    return {k: subst(v, env) for k, v in x.items()} if isinstance(x, dict) else [subst(v, env) for v in x] if isinstance(x, list) else x


def item_name(i):
    if i["impl_trait"]:
        return impl_name(i["impl_ty"], i["impl_trait"]) + "." + i["path"][-1]
    if i["impl_ty"] and i["impl_ty"]["k"] in INT:
        return f"{'Std' if i['path'][-1].startswith('checked_') else 'core.num'}.{INT[i['impl_ty']['k']]}.{i['path'][-1]}"
    if i["impl_ty"]:
        return dotted(i["impl_ty"]["path"] + i["path"][-1:])
    return dotted(i["path"])


MARKERS = ("Allocator", "Destruct")
RANGES = {"Range": "RangeUsize", "RangeTo": "RangeToUsize", "RangeFrom": "RangeFromUsize"}


def inst(tr, bounds):
    """The record of the impl that meets the bound tr; bounds are those of the function being translated."""
    if tr in bounds:
        return f"inst''{bounds.index(tr)}"
    name, t = tr["path"][-1], tr["args"][0]
    sub = lambda x: inst({"path": tr["path"], "args": [x]}, bounds)
    if t["k"] == "adt" and not library(t["path"]) and not (name == "From" and t == tr["args"][1]):
        i = next((i for i in IMPLS if i["tr"]["path"] == tr["path"] and i["ty"]["path"] == t["path"]), None)
        if i is None:
            raise Refuse(f"no impl known for {tr}")
        env = {(a.get("c") or a).get("name"): b.get("c") or b for a, b in zip(i["ty"]["args"] + i["tr"]["args"][1:], t["args"] + tr["args"][1:])}
        if subst(i["tr"], env) != tr:
            raise Refuse("impl")
        ps = [env[p["name"]] if p["k"] == "type" else {"k": "const", "c": env[p["name"]]} for p in i["generics"]["params"]]
        return f"(gen% {impl_name(t, tr)} {args(ps)} {' '.join(inst(subst(b, env), bounds) for b in i['generics']['bounds'])})"
    if name == "Copy" and t["k"] in INT:
        return "core.marker.Copy" + INT[t["k"]]
    if name == "Copy" and t["k"] == "array":
        return f"(Std.Array.Insts.CoreMarkerCopy ({const(t['n'])}) {sub(t['t'])})"
    if name == "From" and t == tr["args"][1]:
        return f"(core.convert.FromSame {ty(t)})"
    if name == "Clone" and t["k"] in (*INT, "bool"):
        return "core.clone.Clone" + INT.get(t["k"], "Bool")
    if name == "Clone" and t["k"] == "array":
        return f"(core.clone.CloneArray ({const(t['n'])}) {sub(t['t'])})"
    if name == "Clone" and t.get("path") == VEC:
        return f"(core.clone.CloneallocvecVec {sub(t['args'][0])})"
    if name == "Clone" and t["k"] == "tuple" and all(x["k"] in INT for x in t["ts"]):
        return f"(BuiltinClone {ty(t)})"
    if name == "SliceIndex" and (t["k"] == "usize" or t["k"] == "adt" and t["path"][-1] in RANGES):
        return f"(core.slice.index.SliceIndex{'Usize' if t['k'] == 'usize' else RANGES[t['path'][-1]]}Slice {ty(tr['args'][1]['t'])})"
    if name in ("Index", "IndexMut") and t["k"] == "slice":
        return f"(core.ops.index.{name}Slice {inst({'path': ['core', 'SliceIndex'], 'args': tr['args'][::-1]}, bounds)})"
    raise Refuse(f"no impl known for {tr}")


# Rust's library: (kind of Self, trait, function) -> the model, and whether it takes the element type.
LIB = {
    ("Vec", None, "new"): "alloc.vec.Vec.new {T}", ("Vec", None, "with_capacity"): "alloc.vec.Vec.with_capacity {T}",
    **{("Vec", None, f): "alloc.vec.Vec." + f for f in ("len", "push", "resize", "extend_from_slice")},
    ("Vec", "Deref", "deref"): "alloc.vec.Vec.deref", ("Vec", "DerefMut", "deref_mut"): "alloc.vec.Vec.deref_mut",
    ("Vec", "Index", "index"): "alloc.vec.Vec.index", ("Vec", "IndexMut", "index_mut"): "alloc.vec.Vec.index_mut",
    ("Vec", "Clone", "clone"): "alloc.vec.CloneVec.clone", (None, None, "from_elem"): "alloc.vec.from_elem",
    ("slice", None, "len"): "Slice.len", ("slice", None, "to_vec"): "alloc.slice.Slice.to_vec",
    **{("slice", None, f): "core.slice.Slice." + f for f in ("split_at", "split_at_mut", "is_empty", "copy_from_slice", "swap", "fill", "reverse")},
    **{("Option", None, f): "core.option.Option." + f for f in ("is_some", "is_none")},
    ("Result", None, "is_ok"): "core.result.Result.is_ok", ("Result", "Try", "branch"): "core.result.Result.Insts.CoreOpsTry.branch",
    ("Result", "FromResidual", "from_residual"): "core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual {T}",
    ("Box", None, "new"): "id", (None, None, "replace"): "core.mem.replace", (None, None, "swap"): "core.mem.swap",
    **{(k, "Clone", "clone"): f"core.clone.impls.Clone{v}.clone" for k, v in INT.items()},
    ("slice", "Index", "index"): "core.slice.index.Slice.index", ("slice", "IndexMut", "index_mut"): "core.slice.index.Slice.index_mut",
    ("array", "Index", "index"): "core.array.Array.index", ("array", "IndexMut", "index_mut"): "core.array.Array.index_mut",
    ("array", "Clone", "clone"): "core.array.CloneArray.clone",
}


def callee(f, bounds):
    r, i = f["resolved"], f["item"]
    if i["path"] == ["core", "intrinsics", "discriminant_value"]:
        return dotted(f["args"][0]["path"]) + ".read_discriminant"
    if r is None or r["item"]["in_trait"]:
        if f["provided"]:
            raise Refuse("provided method of a trait")
        return f"{inst({'path': i['in_trait'], 'args': f['args']}, bounds)}.{esc(i['path'][-1])}"
    i = r["item"]
    if i["impl_trait"] and i["path"] == ["core", "cmp", "impls", "{impl}", "eq"] and all(strip(a)["k"] in INT for a in f["args"]):
        return f"core.cmp.impls.PartialEq{INT[strip(f['args'][0])['k']]}.eq"
    insts = [inst(b, bounds) for b in r["bounds"] if b["path"][-1] not in MARKERS and b["args"][0].get("path", [""])[-1] != "Global"]
    if not library(i["path"]):
        return " ".join(["gen% " + item_name(i), args(r["args"]), *insts])
    s = i["impl_ty"]
    if s and s["k"] in INT and not i["impl_trait"]:
        return item_name(i)
    key = (s and (s["path"][-1] if s["k"] == "adt" else s["k"]), i["impl_trait"] and i["impl_trait"]["path"][-1], i["path"][-1])
    if key not in LIB:
        raise Refuse(f"library function {key}")
    return " ".join([LIB[key].format(T=r["args"] and ty(r["args"][0])), *insts])


overlap = lambda p, q: p[0] == q[0] and all(a == b for a, b in zip(p[1], q[1]))


class Place:
    """A variable (or a value, if var is None), then fields, then steps (back, value, fields) made by index_mut and the like."""

    def __init__(self, var, value=None, fields=(), steps=(), time=0):
        self.var, self.value, self.fields, self.steps, self.time = var, value, tuple(fields), tuple(steps), time

    def field(self, f):
        if not self.steps:
            return Place(self.var, self.value, self.fields + (f,))
        b, v, fs = self.steps[-1]
        return Place(self.var, self.value, self.fields, self.steps[:-1] + ((b, v, fs + (f,)),), self.time)

    def step(self, back, value, now):
        return Place(self.var, self.value, self.fields, self.steps + ((back, value, ()),), self.time if self.steps else now)


def get(x, fields):
    for f in fields:
        x = proj(x, f[0], f[1]) if f[2] is None else f"{x}.{esc(f[2])}"
    return x


def put(x, fields, new):
    if not fields:
        return new
    (i, n, name, _), inner = fields[0], put(get(x, fields[:1]), fields[1:], new)
    return f"{{ {x} with {esc(name)} := {inner} }}" if name else tup([inner if j == i else proj(x, j, n) for j in range(n)])


def field_of(e):
    a = e["e"]["adt"]
    if a and (a["is_enum"] or a["fields"][0] == "0"):
        raise Refuse("field of an enum or tuple struct")
    i = e["e"]["index"]
    return (i, len(a["fields"]), a["fields"][i], ty(e["ty"])) if a else (i, len(e["e"]["e"]["ty"]["ts"]), None, ty(e["ty"]))


def path(e):
    """The variable and fields that a place starts with, and whether the place is just that."""
    k = e["e"]["k"]
    if k == "var":
        return (e["e"]["id"], ()), True
    if k in ("field", "index", "deref", "borrowmut", "borrow"):
        p, exact = path(e["e"]["e"])
        if p and exact and k == "field":
            return (p[0], p[1] + (field_of(e),)), True
        return p, exact and k != "index"
    return None, False


def walk(x, parent=None):
    """All expressions inside x, each with the kind of the one above it."""
    if isinstance(x, list):
        for y in x:
            yield from walk(y, parent)
    elif isinstance(x, dict):
        if isinstance(x.get("e"), dict) and "ty" in x and "k" in x["e"] and "k" not in x:
            yield x, parent
            parent, x = x["e"]["k"], x["e"]
        for k, y in x.items():
            if k not in ("ty", "f", "adt", "item"):
                yield from walk(y, parent)


def written(x):
    """Paths that x may write."""
    for e, parent in walk(x):
        k = e["e"]["k"]
        if k in ("assign", "assignop", "borrowmut"):
            yield path(e["e"]["a" if k != "borrowmut" else "e"])[0]
        elif k == "match" and any(lends(a["pat"]) for a in e["e"]["arms"]):
            yield path(e["e"]["e"])[0]
        elif k == "var" and has_mut(e["ty"]) and parent != "deref":
            yield e["e"]["id"], ()


def lends(pat):
    return {q["p"]["id"] for q in pats(pat) if q["p"].get("by") == "mut"}


def mentioned(x):
    for e, parent in walk(x):
        if e["e"]["k"] in ("var", "field", "deref") and parent not in ("field", "deref"):
            yield path(e)[0]


def escapes(x, inner=()):
    """Whether x can leave by return, or by break or continue of a loop around it."""
    labels = {e["e"]["label"] for e, _ in walk(x) if e["e"]["k"] == "loop"}
    return any(e["e"]["k"] == "return" or e["e"]["k"] in ("break", "continue") and e["e"]["label"] not in labels for e, _ in walk(x))


class Dead(Exception):
    """Control does not reach this point; text is the end of the block."""

    def __init__(self, text):
        self.text = text


class Env:
    def __init__(self, fn):
        self.fn, self.vars, self.loans, self.writes, self.out = fn, {}, [], [], []
        self.loop, self.parts_of = None, {}

    def branch(self):
        e = Env(self.fn)
        e.vars, e.loans, e.writes, e.loop, e.res = dict(self.vars), list(self.loans), list(self.writes), self.loop, self.res
        e.parts_of = dict(self.parts_of)
        return e

    def finish(self, text):
        for item in reversed(self.out):
            text = item + text if isinstance(item, str) else f"{item[0]}({text});\n{item[1]}"
        return text

    def run(self, body):
        """The text of a branch; body returns its last line."""
        e = self.branch()
        try:
            return "(" + e.finish(body(e)) + ")"
        except Dead as d:
            return "(" + e.finish(d.text) + ")"

    def fresh(self, name="t"):
        self.fn["n"] += 1
        return esc(f"{name}'{self.fn['n']}")

    def let(self, t, term, name="t"):
        x = self.fresh(name)
        self.out.append(f"let {x}{' : ' + t if t else ''} := {term};\n")
        return x

    def bind(self, t, term, name="t"):
        x = self.fresh(name)
        self.out.append(f"Bind.bind (m := Result) (call% {term}) fun ({x}{' : ' + t if t else ''}) =>\n")
        return x

    # Variables and borrows

    def end_loan(self, loan):
        for other in [l for l in self.loans if l is not loan and l[0].var in loan[1]]:
            self.end_loan(other)
        self.loans.remove(loan)
        place, ids, value = loan
        new = value(self)
        for i in ids:
            self.vars[i] = self.vars[i][:2] + ("ended",)
        self.write(place, new)

    def touch(self, p):
        for loan in [l for l in self.loans if overlap((l[0].var, l[0].fields), p)]:
            if loan in self.loans:
                self.end_loan(loan)

    def root(self, p):
        if p.var is None:
            return p.value
        self.touch((p.var, p.fields))
        if self.vars[p.var][2] in (None, "ended"):
            raise Refuse(f"{self.vars[p.var][0]} is used without a value")
        return self.vars[p.var][2]

    def read(self, p):
        return get(p.steps[-1][1], p.steps[-1][2]) if p.steps else get(self.root(p), p.fields)

    def write(self, p, new):
        if p.var is None:
            return
        for back, value, fields in reversed(p.steps):
            new = self.let(None, f"{back} ({put(value, fields, new)})")
        self.touch((p.var, p.fields))
        if p.steps and any(overlap(w, (p.var, p.fields)) for w in self.writes[p.time:]):
            raise Refuse("the lender changed during a borrow")
        name, t, old = self.vars[p.var]
        if old == "ended":
            raise Refuse(f"{name} is written after its borrow ended")
        self.vars[p.var] = (name, t, self.let(t, put(self.root(p), p.fields, new) if p.fields else new, name))
        self.writes.append((p.var, p.fields))

    def place(self, e, mut):
        x, k = e["e"], e["e"]["k"]
        if k == "var":
            return Place(x["id"])
        if k == "field":
            return self.place(x["e"], mut).field(field_of(e))
        if k == "index":
            if any(written(x["i"])):
                raise Refuse("write inside an index")
            p, i = self.place(x["e"], mut), self.expr(x["i"])
            m = "Std.Array" if x["e"]["ty"]["k"] == "array" else "Slice"
            if not mut:
                return Place(None, self.bind(ty(e["ty"]), f"{m}.index_usize {self.read(p)} {i}"))
            r = self.bind(None, f"{m}.index_mut_usize {self.read(p)} {i}")
            return p.step(r + ".2", r + ".1", len(self.writes))
        if k == "deref" and x["e"]["ty"]["k"] == "mut":
            return self.lent(x["e"], mut)
        if k == "deref" and x["e"]["ty"]["k"] == "ref":
            return self.place(x["e"], False) if x["e"]["e"]["k"] in ("var", "field", "deref") else Place(None, self.expr(x["e"]))
        if k == "deref" and x["e"]["ty"].get("path") == BOX:
            return self.place(x["e"], mut)
        if k == "deref":
            raise Refuse("deref of something that is no reference or box")
        return Place(None, self.expr(e))

    def lent(self, e, mut=True):
        """The place that e, whose type holds &mut, refers to."""
        x, k = e["e"], e["e"]["k"]
        if k == "var" and e["ty"]["k"] == "mut" and not has_mut(e["ty"]["t"]):
            return Place(x["id"])
        if k == "borrowmut" and not has_mut(x["e"]["ty"]):
            return self.place(x["e"], mut)
        if k == "call":
            return self.call(e)
        if k == "coerce" and x["how"] == "Unsize" and strip(x["e"]["ty"])["k"] == "array":
            p = self.lent(x["e"])
            r = self.bind(None, f"Std.Array.to_slice_mut {self.read(p)}")
            return p.step(r + ".2", r + ".1", len(self.writes))
        raise Refuse(f"&mut made by {k}")

    def call(self, e):
        x = e["e"]
        if x["f"]["item"]["path"][:2] == ["core", "panicking"] and not escapes(x["args"]):
            raise Dead("fail Error.panic")
        args, lent = [], []
        for a, formal in zip(x["args"], x["f"]["formals"]):
            if has_mut(a["ty"]) != (formal["k"] == "mut") or has_mut(strip(formal)):
                raise Refuse("&mut inside an argument")
            if formal["k"] == "mut":
                lent.append(self.lent(a))
                args.append(self.let(ty(a["ty"]), self.read(lent[-1])))
                lent[-1] = (lent[-1], len(self.writes))
            else:
                args.append(self.expr(a))
        if any(overlap(w, (p.var, p.fields)) for p, t in lent for w in self.writes[t:]):
            raise Refuse("the lender changed during a borrow")
        term = " ".join([callee(x["f"], self.fn["bounds"]), *args])
        if has_mut(e["ty"]):
            if len(lent) != 1:
                raise Refuse("a function returns &mut from several arguments")
            r = self.bind(None, term)
            return lent[0][0].step(r + ".2", r + ".1", len(self.writes))
        if e["ty"]["k"] == "!":
            raise Refuse("call that does not return")
        ret = [] if e["ty"] == UNIT and lent else [ty(e["ty"])]
        ts = ret + [ty(a["ty"]) for a, f in zip(x["args"], x["f"]["formals"]) if f["k"] == "mut"]
        r = self.bind(prod(ts), term)
        for j, (p, _) in enumerate(lent):
            self.write(p, proj(r, len(ret) + j, len(ts)))
        return proj(r, 0, len(ts)) if ret else "()"

    def ret(self, v):
        while self.loans:
            self.end_loan(self.loans[-1])
        muts = [self.read(Place(i)) for i in self.fn["muts"]]
        return "ok " + tup(([] if self.fn["ret"] == UNIT and muts else [v]) + muts)

    # Control

    def state(self, x):
        """The paths, among the variables in scope, that x may write; ends the borrows whose lender x mentions and none of whose holders it does."""
        seen = [p for p in mentioned(x) if p]
        for loan in list(self.loans):
            if loan in self.loans and any(overlap(p, (loan[0].var, loan[0].fields)) for p in seen) and not {p[0] for p in seen} & loan[1]:
                self.end_loan(loan)
        ps = sorted({p for p in written(x) if p and p[0] in self.vars}, key=lambda p: (p[0], [f[0] for f in p[1]]))
        return [p for p in ps if not any(q != p and overlap(p, q) and len(q[1]) <= len(p[1]) for q in ps)]

    def types(self, st):
        return [fs[-1][3] if fs else self.vars[v][1] for v, fs in st]

    def pack(self, st, loans, more=()):
        text = tup([*more, *(self.read(Place(v, None, fs)) for v, fs in st)] or ["()"])
        if self.loans != loans:
            raise Refuse("a borrow ends on one path only")
        return text

    def unpack(self, st, s, skip=0):
        for j, (v, fs) in enumerate(st):
            self.write(Place(v, None, fs), proj(s, skip + j, skip + len(st)))

    def join(self, e, body):
        """A construct with several branches; body(env, end) gives its text, where end(env, value) ends a branch."""
        st, loans, val = self.state(e), list(self.loans), e["ty"] != UNIT and e["ty"]["k"] != "!"
        if has_mut(e["ty"]):
            raise Refuse("branches that give a &mut")
        t, s, ends = prod([ty(e["ty"])] * val + self.types(st)), self.fresh("s"), []
        k = self.fresh("k") if escapes(e) else "ok"

        def end(env, v):
            ends.append(1)
            return f"{k} {env.pack(st, loans, [v] * val)}"

        inner = self.branch()
        inner.res = self.res if k != "ok" else t
        text = inner.run(lambda env: body(env, end))
        if not ends and k != "ok":
            raise Dead(text)
        if k == "ok":
            self.out.append(f"Bind.bind (m := Result) {text} fun ({s} : {t}) =>\n")
        else:
            self.out.append((f"let {k} : {t} → Result {self.res} := fun {s} =>\n", text))
        self.unpack(st, s, val)
        return proj(s, 0, len(st) + 1) if val else "()"

    def cond(self, c, yes, no):
        x, k = c["e"], c["e"]["k"]
        if k == "logic":
            more = lambda env: env.cond(x["b"], yes, no)
            return self.cond(x["a"], more, no) if x["op"] == "And" else self.cond(x["a"], yes, more)
        if k == "unary" and x["op"] == "Not":
            return self.cond(x["e"], no, yes)
        if k == "iflet" and not has_mut(x["e"]["ty"]):
            if lends(x["pat"]):
                raise Refuse("ref mut in if let")
            v = self.read(self.place(x["e"], False))
            return self.match([([(v, x["pat"])], yes), ([], no)])
        return f"if {self.expr(c)} = true then {self.run(yes)}\nelse {self.run(no)}"

    def match(self, rows):
        """rows: (tests of a value against a pattern, body). The first row that matches runs."""
        if not rows:
            raise Refuse("match without a case")
        tests, body = rows[0]
        for j, (v, pat) in enumerate(tests):
            p, rest = pat["p"], tests[:j] + tests[j + 1:]
            if p["k"] == "or":
                return self.match([(rest + [(v, q)], body) for q in p["pats"]] + rows[1:])
            if p["k"] in ("leaf", "deref"):
                return self.match([(rest + self.parts(v, pat), body)] + rows[1:])
            on = lambda r: [t for t in r[0] if t[0] == v and t[1]["p"]["k"] == p["k"]]
            flat = [q for r in rows for q in self.flatten(r)]
            if p["k"] == "const":
                same = [([t for t in r[0] if t not in on(r)], *r[1:]) for r in flat if all(t[1]["p"]["c"] == p["c"] for t in on(r))]
                other = [r for r in flat if all(t[1]["p"]["c"] != p["c"] for t in on(r))]
                last = self.run(lambda env: env.match(other)) if other else "fail Error.panic"
                return f"if {v} = ({const(p['c'])}) then {self.run(lambda env: env.match(same))}\nelse {last}"
            if p["k"] == "variant":
                text = f"match ({v} : {ty(pat['ty'])}) with"
                for n in range(len(p["adt"]["variants"])):
                    xs = [self.fresh() for _ in range(p["adt"]["arity"][n])]
                    mine = [([t for t in r[0] if t not in on(r)] + [(xs[s["field"]], s["pat"]) for t in on(r) for s in t[1]["p"]["subs"]], *r[1:])
                            for r in flat if all(t[1]["p"]["adt"]["index"] == n for t in on(r))]
                    self.parts_of |= {id(t[1]): xs for r in flat for t in on(r)}
                    text += f"\n| .{ctor(p['adt'], n)} {' '.join(xs)} => {self.run(lambda env: env.match(mine))}"
                return text
        for v, pat in tests:
            self.bind_pat(v, pat, pat["p"].get("by") == "mut")
        return body(self)

    def parts(self, v, pat):
        p = pat["p"]
        if p["k"] == "deref":
            return [(v, p["pat"])]
        if p["adt"]:
            return [(f"{v}.{esc(p['adt']['fields'][s['field']])}", s["pat"]) for s in p["subs"]]
        return [(proj(v, s["field"], len(pat["ty"]["ts"])), s["pat"]) for s in p["subs"]]

    def flatten(self, row):
        tests, body = row
        for j, (v, pat) in enumerate(tests):
            rest = tests[:j] + tests[j + 1:]
            if pat["p"]["k"] == "or":
                return [r for q in pat["p"]["pats"] for r in self.flatten((rest + [(v, q)], body))]
            if pat["p"]["k"] in ("leaf", "deref"):
                return self.flatten((rest + self.parts(v, pat), body))
        return [row]

    def rebuild(self, v, pat):
        """The value that matched pat as v, with the present values of the variables that borrow from it."""
        p = pat["p"]
        if not lends(pat):
            return v
        if p["k"] == "bind":
            return self.vars[p["id"]][2]
        if p["k"] == "deref":
            return self.rebuild(v, p["pat"])
        if p["k"] == "variant":
            xs = list(self.parts_of[id(pat)])
            for s in p["subs"]:
                xs[s["field"]] = self.rebuild(xs[s["field"]], s["pat"])
            return f"(.{ctor(p['adt'], p['adt']['index'])} {' '.join(xs)} : {ty(pat['ty'])})"
        raise Refuse("ref mut in this pattern")

    def arm(self, a, p, v):
        loan = (p if p.steps else p.step("id", v, len(self.writes)), lends(a["pat"]), lambda env: env.rebuild(v, a["pat"]))
        if loan[1]:
            self.loans.append(loan)
        r = self.expr(a["body"])
        if loan in self.loans:
            self.end_loan(loan)
        return r

    def bind_pat(self, v, pat, lent=False):
        """Binds an irrefutable pattern; returns how to rebuild the value from the variables. lent: the caller records the borrow."""
        p = pat["p"]
        if p["k"] == "bind" and (has_mut(pat["ty"]) or p["by"] == "mut") and not lent:
            raise Refuse("pattern that binds a &mut")
        if p["k"] == "wild":
            return lambda env: v
        if p["k"] == "bind":
            self.vars[p["id"]] = (p["name"], ty(pat["ty"]), v and self.let(ty(pat["ty"]), v, p["name"]))
            return lambda env: env.vars[p["id"]][2]
        if p["k"] == "leaf" and not p["adt"]:
            n, got = len(pat["ty"]["ts"]), {s["field"]: self.bind_pat(x, s["pat"], lent and not lends(pat)) for (x, _), s in zip(self.parts(v, pat), p["subs"])}
            return lambda env: tup([got[j](env) if j in got else proj(v, j, n) for j in range(n)])
        if p["k"] in ("leaf", "deref") and not has_mut(pat["ty"]):
            for x, q in self.parts(v, pat):
                self.bind_pat(x, q)
            return lambda env: v
        raise Refuse(f"pattern {p['k']}")

    def block(self, x):
        before = set(self.vars)
        for s in x["stmts"]:
            if s["k"] == "expr":
                self.expr(s["e"])
            elif has_mut(s["pat"]["ty"]):
                if s["els"] or not s["init"]:
                    raise Refuse("let of a &mut without a value, or with else")
                p, known = self.lent(s["init"]), set(self.vars)
                v = self.let(ty(s["pat"]["ty"]), self.read(p))
                if not p.steps:
                    p = p.step("id", v, len(self.writes))
                value = self.bind_pat(v, s["pat"], not lends(s["pat"]))
                self.loans.append((p, set(self.vars) - known, value))
            elif lends(s["pat"]):
                raise Refuse("ref mut in let")
            elif s["els"]:
                v, ids = self.let(ty(s["pat"]["ty"]), self.read(self.place(s["init"], False))), []
                binds = [q for q in pats(s["pat"]) if q["p"]["k"] == "bind"]
                t, k, r = prod([ty(q["ty"]) for q in binds]), self.fresh("k"), self.fresh("s")
                yes = lambda env: f"{k} {tup([env.vars[q['p']['id']][2] for q in binds] or ['()'])}"
                text = self.run(lambda env: env.match([([(v, s["pat"])], yes), ([], lambda env: env.block(s["els"]) and 1 / 0)]))
                self.out.append((f"let {k} : {t} → Result {self.res} := fun {r} =>\n", text))
                for j, q in enumerate(binds):
                    self.bind_pat(proj(r, j, len(binds)), q)
            else:
                self.bind_pat(s["init"] and self.read(self.place(s["init"], False)), s["pat"])
        v = self.expr(x["e"]) if x["e"] else "()"
        for loan in reversed([l for l in self.loans if not l[1] <= before]):
            if loan in self.loans:
                self.end_loan(loan)
        self.vars = {i: y for i, y in self.vars.items() if i in before}
        return v

    def looping(self, e):
        x = e["e"]
        st, loans, returns = self.state(x["body"]), list(self.loans), any(y["e"]["k"] == "return" for y, _ in walk(x["body"]))
        t = prod(self.types(st))
        out = prod([f"(Option {ty(self.fn['ret'])})"] * returns + self.types(st))
        s = self.fresh(",".join(fs[-1][2] or "" if fs else self.vars[v][0] for v, fs in st))
        init, inner = self.pack(st, loans), self.branch()
        inner.res = f"(ControlFlow {t} {out})"
        inner.loop = (x["label"], lambda env: f"ok (cont {env.pack(st, loans)})",
                      lambda env, r="none": f"ok (done {env.pack(st, loans, [r] * returns)})")

        def body(env):
            env.unpack(st, s)
            env.expr(x["body"])
            return env.loop[1](env)

        r = self.bind(out, f"loop (α := {t}) (β := {out}) (fun {s} => {inner.run(body)}) {init}", "s")
        self.unpack(st, r, returns)
        if returns:
            k, v = self.fresh("k"), self.fresh()
            leave = self.run(lambda env: env.leave(v))
            self.out.append((f"let {k} : Unit → Result {self.res} := fun _ =>\n",
                             f"match {proj(r, 0, len(st) + 1)} with\n| .none => {k} ()\n| .some {v} => {leave}"))
        return "()"

    def leave(self, v):
        if not self.loop:
            return self.ret(v)
        return self.loop[2](self, f"(some {v})")

    def arith(self, op, t, a, b):
        rel = {"Lt": "<", "Le": "≤", "Gt": ">", "Ge": "≥", "Eq": "="}
        if op in rel:
            return f"(decide ({a} {rel[op]} {b}))"
        if op == "Ne":
            return f"({a} != {b})"
        if t["k"] == "bool":
            return f"({a} {dict(BitAnd='&&', BitOr='||', BitXor='^^')[op]} {b})"
        f = dict(Add="HAdd.hAdd", Sub="HSub.hSub", Mul="HMul.hMul", Div="HDiv.hDiv", Rem="HMod.hMod", Shl="HShiftLeft.hShiftLeft",
                 Shr="HShiftRight.hShiftRight", BitAnd="HAnd.hAnd", BitOr="HOr.hOr", BitXor="HXor.hXor")[op]
        return self.bind(ty(t), f"{f} {a} {b}")

    def expr(self, e):
        """Emits the evaluation of e and returns a term for its value."""
        x, k, t = e["e"], e["e"]["k"], e["ty"]
        if k in ("var", "field", "index", "deref"):
            return self.read(self.place(e, False))
        if k == "borrow":
            return self.read(self.place(x["e"], False))
        if k == "lit":
            return f"({lit(t, x['v'])})"
        if k == "bytes" and strip(t)["k"] == "array":
            n, es = const(strip(t)["n"]), [lit({"k": "u8"}, v) for v in x["v"]]
            return self.let(ty(t), f"Std.Array.make ({n}) [{', '.join(es)}] (closed% (by simp : {len(es)} = ({n}).val))" if es else "Std.Array.empty Std.U8")
        if k == "param":
            return par(x["name"])
        if k == "named":
            return self.bind(ty(t), " ".join(["gen% " * (not library(x["item"]["path"])) + item_name(x["item"]), args(x["args"])]))
        if k == "call" and not has_mut(t):
            return self.call(e)
        if k == "binary":
            if strip(x["a"]["ty"])["k"] not in (*INT, "bool"):
                raise Refuse("operator on a type that is no integer or bool")
            a = self.expr(x["a"])
            return self.arith(x["op"], t, a, self.expr(x["b"]))
        if k == "unary":
            v = self.expr(x["e"])
            if x["op"] == "Neg":
                return self.bind(ty(t), f"HNeg.hNeg {v}")
            return f"(!{v})" if t["k"] == "bool" else self.bind(ty(t), f"Complement.complement {v}")
        if k == "cast":
            s, v = x["e"]["ty"]["k"], self.expr(x["e"])
            if t["k"] not in INT or s not in (*INT, "bool"):
                raise Refuse("cast")
            f = f"{t['k'][0].upper()}Scalar.cast_fromBool" if s == "bool" else f"{s[0].upper()}Scalar.{'h' * (s[0] != t['k'][0])}cast"
            return self.bind(ty(t), f"{f} .{INT[t['k']]} {v}")
        if k == "coerce" and x["how"] == "Unsize" and t["k"] == "ref" and strip(x["e"]["ty"])["k"] == "array" and strip(t)["k"] == "slice":
            return self.bind(ty(t), f"Std.Array.to_slice {self.expr(x['e'])}")
        if k == "logic":
            more, short = lambda end: lambda y: end(y, y.expr(x["b"])), lambda end: lambda y: end(y, "false" if x["op"] == "And" else "true")
            return self.join(e, lambda env, end: env.cond(x["a"], *[more(end), short(end)][::1 if x["op"] == "And" else -1]))
        if k == "if":
            return self.join(e, lambda env, end: env.cond(x["c"], lambda y: end(y, y.expr(x["a"])), lambda y: end(y, y.expr(x["b"]) if x["b"] else "()")))
        if k == "match":
            def arms(env, end):
                if any(a["guard"] for a in x["arms"]):
                    raise Refuse("guard")
                s, lends_ = x["e"], any(lends(a["pat"]) for a in x["arms"])
                p = env.lent(s) if has_mut(s["ty"]) else env.place(s, lends_)
                v = env.let(ty(s["ty"]), env.read(p))
                return env.match([([(v, a["pat"])], lambda y, a=a: end(y, y.arm(a, p, v))) for a in x["arms"]])

            return self.join(e, arms)
        if k == "block":
            return self.block(x)
        if k == "loop":
            return self.looping(e)
        if k in ("break", "continue"):
            if x["label"] != self.loop[0]:
                raise Refuse("break or continue of an outer loop")
            raise Dead(self.loop[1 + (k == "break")](self))
        if k == "return":
            raise Dead(self.leave(self.expr(x["e"]) if x["e"] else "()"))
        if k in ("assign", "assignop"):
            if has_mut(x["a"]["ty"]):
                raise Refuse("assignment of a &mut")
            v, a = self.expr(x["b"]), x["a"]
            if a["e"]["k"] == "index":
                p, i = self.place(a["e"]["e"], True), self.expr(a["e"]["i"])
                m, old = "Std.Array" if a["e"]["e"]["ty"]["k"] == "array" else "Slice", self.read(p)
                if k == "assignop":
                    v = self.arith(x["op"][:-6], a["ty"], self.bind(ty(a["ty"]), f"{m}.index_usize {old} {i}"), v)
                self.write(p, self.bind(ty(a["e"]["e"]["ty"]), f"{m}.update {old} {i} {v}"))
            else:
                p = self.place(a, True)
                self.write(p, v if k == "assign" else self.arith(x["op"][:-6], a["ty"], self.read(p), v))
            return "()"
        if k == "tuple" and not has_mut(t):
            return tup([self.expr(y) for y in x["es"]] or ["()"])
        if k == "array":
            n, es = const(t["n"]), [self.expr(y) for y in x["es"]]
            return self.let(ty(t), f"Std.Array.make ({n}) [{', '.join(es)}] (closed% (by simp : {len(es)} = ({n}).val))" if es else f"Std.Array.empty {ty(t['t'])}")
        if k == "repeat":
            return self.let(ty(t), f"Std.Array.repeat ({const(x['n'])}) {self.expr(x['e'])}")
        if k == "adt" and not has_mut(t):
            a, vs = x["adt"], {f["index"]: self.expr(f["e"]) for f in x["fields"]}
            if a["is_enum"]:
                return f"(.{ctor(a, a['index'])} {' '.join(vs[i] for i in sorted(vs))} : {ty(t)})"
            if not a["fields"]:
                return "()"
            base = self.expr(x["base"]) + " with " if x["base"] else ""
            return self.let(ty(t), "{ " + base + ", ".join(f"{esc(a['fields'][i])} := {v}" for i, v in vs.items()) + " }")
        raise Refuse(f"expression {k} {x.get('what', '')}")


def pats(p):
    yield p
    for q in [s["pat"] for s in p["p"].get("subs", [])] + p["p"].get("pats", []) + [p["p"].get("pat")] * ("pat" in p["p"]):
        yield from pats(q)


def binders(g):
    ps = sorted(g["params"], key=lambda p: p["k"] == "const")
    bounds = [b for b in g["bounds"] if b["path"][-1] not in MARKERS]
    more = lambda b: [assoc(b, n) for n in ASSOC.get(tuple(b["path"]), [])]
    is_const = lambda a: a["k"] == "const"
    record = lambda b: " ".join([dotted(b["path"][:2] + b["path"][-1:] if library(b["path"]) else b["path"]),
                                 args([a for a in b["args"] if not is_const(a)]), *more(b), args(filter(is_const, b["args"]))])
    bs = ([(par(p["name"]), "Type" if p["k"] == "type" else ty(p["ty"])) for p in ps] + [(f"inst''{j}", record(b)) for j, b in enumerate(bounds)])
    # Associated types are parameters too; gen% finds them from the records.
    names = [x for x, _ in bs] + [x for b in bounds for x in more(b)]
    if len(set(names)) != len(names):
        raise Refuse("two parameters with one name")
    return bs, bounds, "".join(f"{{{x} : Type}} " for b in bounds for x in more(b))


def body(b):
    name, (bs, bounds, hidden) = item_name(b["item"]), binders(b["generics"])
    if has_mut(b["ret"]) or any(has_mut(strip(p["ty"])) or has_mut(p["ty"]) and p["p"]["k"] != "bind" for p in b["params"]):
        raise Refuse("&mut in the result or inside a parameter")
    muts = [p for p in b["params"] if p["ty"]["k"] == "mut"]
    env = Env({"n": 0, "bounds": bounds, "ret": b["ret"], "muts": [p["p"]["id"] for p in muts]})
    env.res = prod([ty(b["ret"])] * (b["ret"] != UNIT or not muts) + [ty(p["ty"]) for p in muts])
    bs += [(f"a''{j}", ty(p["ty"])) for j, p in enumerate(b["params"])]

    def run(env):
        for j, p in enumerate(b["params"]):
            env.bind_pat(f"a''{j}", p, not lends(p))
        return env.ret(env.expr(b["body"]))

    sig, xs, short = hidden + " ".join(f"({x} : {t})" for x, t in bs), " ".join(x for x, _ in bs), name.removeprefix("_root_.")
    # One name component, so that no item of the crate is in scope.
    return (f"def Twin.«{short}» {sig} : Result {env.res} :=\n{env.run(run)}\n\n"
            f"def Claim.«{short}» : Prop := {'∀ ' + sig + ',' if sig else ''} Second.Agree (call% gen% {name} {xs}) (Twin.«{short}» {xs})\n")


def adt(a):
    """Checks that Lean's type has the fields or variants of Rust's, with these types and discriminants."""
    bs, _, _ = binders({"params": a["generics"]["params"], "bounds": []})
    sig, t = " ".join(f"({x} : {t})" for x, t in bs), f"({dotted(a['path'])} {' '.join(x for x, _ in bs)})"
    if not a["is_enum"]:
        fs = a["variants"][0]["fields"]
        if not fs:
            return f"example {sig} : {t} = Unit := rfl\n"
        return (f"example {sig} (x : {t}) : {prod([ty(f['ty']) for f in fs])} := {tup(['x.' + esc(f['name']) for f in fs] or ['()'])}\n"
                f"example {sig} (x : {t}) : x = {{ {', '.join(esc(f['name']) + ' := x.' + esc(f['name']) for f in fs)} }} := rfl\n")
    cases = "".join(f"\n| .{esc(v['name'])} {' '.join('(_ : ' + ty(f['ty']) + ')' for f in v['fields'])} => rfl" for v in a["variants"])
    discr = "".join(f"\n| .{esc(v['name'])} .. => {lit({'k': 'isize'}, int(v['discr']))}" for v in a["variants"])
    return f"example {sig} (x : {t}) : {dotted(a['path'])}.read_discriminant x = match x with{discr}\n:= match x with{cases}\n"


def impl(i):
    """Checks that the record of an impl holds the functions of the impl."""
    if i["tr"]["path"][-1] == "Drop":
        raise Refuse("Drop")
    bs, bounds, hidden = binders(i["generics"])
    sig, xs = hidden + " ".join(f"({x} : {t})" for x, t in bs), " ".join(x for x, _ in bs)
    return "".join(f"example {sig} : (gen% {impl_name(i['ty'], i['tr'])} {xs}).{esc(f['path'][-1])} = gen% {item_name(f)} {xs} := rfl\n" for f in i["items"])


def translate(crate, names):
    """The Lean text for each source file, and what was refused. Crates come in dependency order."""
    NAMES.update(names)
    IMPLS.extend(i for i in crate["impls"] if i["ty"]["k"] == "adt")
    ASSOC.update({tuple(t["path"]): t["types"] for t in crate["traits"]})
    files, refused = defaultdict(str, {t["file"]: "" for t in crate["traits"]}), []
    # Formatting is not modelled, and items named _ are compile-time assertions.
    formatting = lambda tr: tr and tr["path"][:2] == ["core", "fmt"]
    bodies = [b for b in crate["bodies"] if not formatting(b["item"]["impl_trait"]) and b["item"]["path"][-1] != "_"]
    for f, items in ((adt, crate["adts"]), (impl, [i for i in crate["impls"] if not formatting(i["tr"])]), (body, bodies)):
        for i in items:
            try:
                files[i["file"]] += f(i) + "\n"
            except Refuse as why:
                refused.append(f"{i['file']}: {'::'.join(i.get('path') or i.get('item', i.get('tr'))['path'])}: {why}")
    return files, refused
