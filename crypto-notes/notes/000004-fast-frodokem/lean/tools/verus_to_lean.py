#!/usr/bin/env python3
"""verus_to_lean.py LOG [--check]: write Gen/Verus.lean and ../lean-rust/Rust/Gen/Kem.lean from Verus's log of the crate, or compare them.

LOG is the crate.vir that ../tools/verus.sh has Verus write: the program after Rust has expanded
macros, resolved names and typed every expression. The script prints in Lean each contract that Verus
assumes in frodo/kernel.rs and sha3/mod.rs, the spec functions under them, and vstd's lemmas of the
functions of Spec/Verus.lean. Kem.lean has the transcription of the draft, the spec functions of the
public contracts and the statements of three lemmas. It fails on any form that it does not know.
"""

import itertools
import pathlib
import re
import sys
import textwrap

from common import LEAN, WIDTH, Failure, write

MODULES = ("fastfrodo::frodo::kernel::", "fastfrodo::sha3::")
# The closed functions of vstd, which Spec/Verus.lean defines.
PRELUDE = {f"vstd::seq::Seq::{n}": f"Seq.{n}" for n in "new len index subrange update add empty push".split()}
LEMMAS = """new_len new_index add_len add_index1 add_index2 subrange_len subrange_index
two_subranges_index update_len update_same update_different ext_equal""".split()
MORE = "empty push_len push_index_same push_index_different".split()
KEM = "spec::kem::keygen spec::kem::decaps encaps_with_coins is_loadable is_seed_form draws::impl&%0::accepted".split()
CLAIMS = "correct_for_seed fails_outside_margin accepts_only_encapsulations".split()
OTHER = (":returns", ":mask_spec", ":unwind_spec", ":atomic_update")
BITS = {"u8": 8, "u64": 64, "usize": 64}
RESERVED = {"at", "mem", "div", "mod", "asNat", "asU", "choose"}
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+')
ATOM, APP = 100, 99
# The operator in Lean, its precedence, and those of its operands.
ARITH = {"Add": ("+", 65), "Sub": ("-", 65), "Mul": ("*", 70), "EuclideanDiv": ("/", 70), "EuclideanMod": ("%", 70)}
BITWISE = {"BitAnd": ("&&&", 60), "BitXor": ("^^^", 58), "BitOr": ("|||", 55), "Shl": ("<<<", 75), "Shr": (">>>", 75)}
ORDER = {"Le": "≤", "Lt": "<", "Ge": "≥", "Gt": ">"}
LOGIC = {"And": ("∧", 35), "Or": ("∨", 30), "Implies": ("→", 25)}


def parse(text):
    stack = [[]]
    for token in TOKEN.findall(text):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token.strip('"').replace("t%", ""))
    return stack[0][0]


def fields(form):
    return {k: v for k, v in zip(form, form[1:]) if isinstance(k, str) and k.startswith(":")}


def need(holds, *what):
    if not holds:
        raise Failure(" ".join(str(w)[:300] for w in what))


def kind(t):
    """A type: a name, or (seq, entry), (tuple, parts), (fn, arguments, result), (ref, entry, length, mutable)."""
    match t[1:]:
        case ["Int", ["IntRange", "U", ("8" | "64") as n]]:
            return "u" + n
        case ["Int", ["IntRange", ("Int" | "Nat" | "USize") as n]]:
            return n.lower()
        case ["Bool"]:
            return "bool"
        case ["TypParam", name]:
            return name
        case ["Decorate", ["TypDecoration", "Ref" | "Ghost"], "None", inner]:
            return kind(inner)
        case ["MutRef", inner]:
            return (*kind(inner)[:3], True)
        case ["Primitive", ["Primitive", "Slice"], [entry]]:
            return ("ref", kind(entry), None, False)
        case ["Primitive", ["Primitive", "Array"], [entry, ["Typ", "ConstInt", n]]] if kind(entry) in (*BITS, "int"):
            return ("ref", kind(entry), int(n), False)
        case ["Datatype", ["Dt", "Path", "vstd::seq::Seq"], [entry], []] if kind(entry) not in ("nat", "bool"):
            return ("seq", kind(entry))
        case ["Datatype", ["Dt", "Tuple", _], [_, _, *_] as parts, []] if "bool" not in map(kind, parts):
            return ("tuple", *map(kind, parts))
        case ["Datatype", ["Dt", "Path", "fastfrodo::kernels::frodo::Runs"], [inner], []]:
            return kind(inner)
        case ["Datatype", ["Dt", "Path", path], [], []]:
            return ("data", path)
        case ["SpecFn", arguments, result]:
            return ("fn", tuple(map(kind, arguments)), kind(result))
    need(False, "type", t)


class E:
    """An expression: its text, its precedence, its type, and its value if it is a number."""

    def __init__(self, text, level, kind, value=None):
        self.text, self.level, self.kind, self.value = text, level, kind, value

    def at(self, level):
        return self.text if self.level >= level else f"({self.text})"


def number(value, to):
    if to in BITS:
        need(0 <= value < 1 << BITS[to], value, to)
        return E(f"{hex(value) if value > 9 and to != 'usize' else value}#{BITS[to]}", ATOM, to, value)
    need(value >= 0 and to in ("nat", "int"), value, to)
    return E(str(value), ATOM, to, value)


def widen(e, to):
    """The same value at a type that holds it. Verus's integers of every type are integers."""
    if e.kind == to:
        return e
    if e.value is not None:
        return number(e.value, to)
    if e.kind in BITS and to in BITS and BITS[e.kind] <= BITS[to]:
        return E(e.text, e.level, to) if BITS[e.kind] == BITS[to] else E(f"{e.at(ATOM)}.setWidth {BITS[to]}", APP, to)
    if e.kind in BITS and to in ("nat", "int"):
        return widen(E(f"{e.at(ATOM)}.toNat", ATOM, "nat"), to)
    if (e.kind, to) == ("nat", "int"):
        return E(f"({e.text if e.level >= APP else f'({e.text} : Nat)'} : Int)", ATOM, to)
    if (e.kind, to) == ("flag", "bool"):
        return E(f"{e.text} = true", 50, to)
    need(False, e.text, "of", e.kind, "as", to)


def binary(a, op, level, b, to, right=False):
    """A conditional, and a number beside a number, has its type written, so that Lean does not choose it."""
    typed = lambda e: E(f"({e.text} : {e.kind.title()})", ATOM, e.kind) if e.kind in ("int", "nat") else e
    a = typed(a) if a.level == 0 or None not in (a.value, b.value) else a
    b = typed(b) if b.level == 0 else b
    return E(f"{a.at(level + right)} {op} {b.at(level + (not right))}", level, to)


def compare(a, op, b):
    if a.kind == b.kind == "bool" and op == "=":
        return binary(a, "↔", 20, b, "bool")
    if a.kind != b.kind or op not in "=≠" and a.kind in BITS:
        to = "int" if "int" in (a.kind, b.kind) else "nat"
        a, b = widen(a, to), widen(b, to)
    e = binary(a, op, 51, b, "bool")
    return E(e.text, 50, "bool")


def group(names):
    """Binders, those of one type together."""
    return "".join(f" ({' '.join(n for n, _ in run)} : {t})" for t, run in itertools.groupby(names, lambda p: p[1]))


class Crate:
    def __init__(self, log):
        self.records, self.names, self.out, self.last, self.earlier, self.used = {}, dict(PRELUDE), [], [], {}, set()
        for text in re.split(r"\n(?=\(|;;)", log):
            if m := re.match(r"\((?:Function|Datatype)\s+:name \(\w+ \S+ ([^\s()]+)\)", text):
                need(m[1].replace("t%", "") not in self.records, "twice", m[1])
                self.records[m[1].replace("t%", "")] = text

    def record(self, path):
        return fields(parse(self.records[path]))

    def claim(self, path, name):
        # A name of the second file hides that of the first, which is written in full from then on.
        need(name not in self.used, "a name is hidden after its use", name)
        self.names |= {p: f"Verus.{name}" for p, n in self.earlier.items() if n == name}
        need(name not in self.names.values(), "two functions are named", name)
        self.names[path] = name
        return name

    def type(self, k, result=False):
        match k:
            case "bool":
                return "Prop" if result else "Bool"
            case ("seq" | "ref", entry, *_):
                return f"Seq {self.part(entry)}"
            case ("tuple", *parts):
                return " × ".join(self.type(p) if p[0] == "seq" else self.part(p) for p in parts)
            case ("fn", arguments, to):
                return " → ".join(self.type(a) for a in (*arguments, to))
            case ("data", path):
                if path not in self.names:
                    variants = [fields(v) for v in self.record(path)[":variants"]]
                    record = len(variants) == 1 and variants[0][":fields"] != []
                    need(record or all(v[":fields"] == [] for v in variants), "a variant has fields", path)
                    cases = "".join(f"  | {v[':name']}\n" for v in variants)
                    if record:
                        cases = "".join(f"  {n} : {self.type(kind(t[1]))}\n" for _, n, t in variants[0][":fields"])
                    name = self.claim(path, path.split("::")[-1])
                    self.out.append(f"{'structure' if record else 'inductive'} {name} where\n{cases}  deriving DecidableEq")
                return self.names[path]
        return {"int": "Int", "nat": "Nat"}.get(k, k)

    def part(self, k):
        return f"({self.type(k)})" if " " in self.type(k) else self.type(k)

    def pattern(self, env, p):
        """The environment with the variables of a pattern that cannot fail, and its text."""
        match p[1][1:]:
            case ["Var", binding]:
                return self.bind(env, fields(binding)[":name"], kind(fields(binding)[":typ"]))
            case ["Wildcard", *_]:
                return env, "_"
            case ["Constructor", ["Dt", "Tuple", _], _, parts]:
                need([i for _, i, _ in parts] == [str(i) for i in range(len(kind(p[2])) - 1)], p)
                names = []
                for _, _, inner in parts:
                    env, name = self.pattern(env, inner)
                    names.append(name)
                return env, f"({', '.join(names)})"
        need(False, "pattern", p)

    def bind(self, env, ident, k):
        """The environment with a variable more, and its name."""
        name = ident[1] + "_" * (ident[1] in RESERVED)
        env = {i: v for i, v in env.items() if v.text != name}
        env[str(ident)] = E(name, ATOM, "flag" if k == "bool" else k)
        return env, name

    def binders(self, env, pairs):
        names = []
        for ident, k in pairs:
            env, name = self.bind(env, ident, k)
            names.append((name, self.type(k)))
        return env, group(names)

    def params(self, f):
        return [(fields(p)[":name"], kind(fields(p)[":typ"])) for p in f[":params"]]

    def function(self, path, scope):
        """The name in Lean of a spec function, written before the functions that call it."""
        need(self.names.get(path, path.split("::")[-1]) not in [v.text for v in scope.values()], "hidden", path)
        self.used |= {self.names[path]} if path in self.earlier else set()
        if path not in self.names:
            f = self.record(path)
            need(f[":mode"] == "Spec" and f[":body"] != "None", "no definition", path)
            need(f[":decrease_when"] == f[":decrease_by"] == "None" and len(f[":decrease"]) < 2, path)
            name = self.claim(path, "Seq." * path.startswith("vstd::seq::") + path.split("::")[-1])
            env, head = self.binders({}, self.params(f))
            to = kind(fields(f[":outer_ret"])[":typ"])
            body = widen(self.expr(f[":body"], env, "  "), to).text.lstrip()
            if path.startswith("vstd::") and body.split()[1:] == [v.text for v in env.values()]:
                self.names[path] = body.split()[0]
                return self.names[path]
            short = f[":item_kind"][1] == "Const" or to == "bool" and "∀" not in body
            head = "".join(f" {{{a} : Type}}" + f" [Inhabited {a}]" * ("Seq.index" in body) for a in f[":typ_params"]) + head
            text = f"{'abbrev' if short else 'def'} {name}{head} : {self.type(to, True)} :=\n  {body}"
            for measure in f[":decrease"]:
                text += f"\ntermination_by {widen(self.expr(measure, env, ''), 'nat').text}\ndecreasing_by decreases"
            self.out.append(text)
        return self.names[path]

    def place(self, p, env, pad):
        match p[1][1:]:
            case ["Local", ident]:
                return env[str(ident)]
            case ["Temporary", e]:
                return self.expr(e, env, pad)
            case ["Field", field, inner]:
                v, field, to = self.place(inner, env, pad), fields(field), kind(p[2])
                need(field[":get_variant"] == "false" and v.kind[0] in ("tuple", "data"), p)
                name = field[":field"]
                if v.kind[0] == "tuple":
                    name = "2." * int(name) + "1" if int(name) < len(v.kind) - 2 else "2." * (int(name) - 1) + "2"
                return E(f"{v.at(ATOM)}.{name}", ATOM, "flag" if to == "bool" else to)
            case ["DerefMut", ["@@", ["Place", "Temporary", ["@@", [">", "Old", e], _]], _]]:
                v = self.expr(e, env, pad)
                return E(v.text, ATOM, (*v.kind[:3], False))
        need(False, "place", p)

    def expr(self, e, env, pad):
        to, go = kind(e[2]), lambda x: self.expr(x, env, pad)
        match e[1][1:]:
            case ["Const", ["Constant", "Int", n]]:
                return number(int(n), to)
            case ["Const", ["Constant", "Bool", b]]:
                return E(b, ATOM, "flag")
            case ["ReadPlace", p, _]:
                return self.place(p, env, pad)
            case ["Var", ident]:
                return env[str(ident)]
            case ["ConstVar", ["Fun", ":path", path], _]:
                return E(self.function(path, env), ATOM, to)
            case ["Ctor", ["Dt", "Path", _], variant, [], "None"]:
                return E(f"{self.type(to)}.{variant}", ATOM, to)
            case ["Ctor", ["Dt", "Tuple", _], _, parts, "None"]:
                need([i for _, i, _ in parts] == [str(i) for i in range(len(to) - 1)], e)
                return E(f"({', '.join(widen(go(x), k).text for (_, _, x), k in zip(parts, to[1:]))})", ATOM, to)
            case ["Ctor", ["Dt", "Path", _], _, parts, "None"]:
                parts = [(n, go(x), kind(x[2])) for _, n, x in parts]
                text = ", ".join(f"{n} := {widen(x, 'flag' if k == 'bool' else k).text}" for n, x, k in parts)
                return E(f"({{ {text} }} : {self.type(to)})", ATOM, to)
            case ["Unary", ["UnaryOp", "Trigger", _], x] | ["Block", [], x]:
                return go(x)
            case ["Unary", ["UnaryOp", "MutRefFuture", ["MutRefFutureSourceName", "Final"]], x]:
                return E(go(x).text + "'", ATOM, to)
            case ["Unary", ["UnaryOp", "CastToInteger"], x]:
                # Of a type parameter, in a function of vstd that only renames another; Lean refuses any other use.
                return E(go(x).text, ATOM, "int")
            case ["Unary", ["UnaryOp", "BitNot", ["IntegerTypeBitwidth", "Width", _]], x]:
                return E(f"~~~{widen(go(x), to).at(ATOM)}", APP, to)
            case ["Unary", ["UnaryOp", "Clip", ":range", r, ":truncate", _], x]:
                need(kind(["Typ", "Int", r]) == to != "int", e)
                return E(f"{'asNat' if to == 'nat' else f'asU {BITS[to]}'} {widen(go(x), 'int').at(ATOM)}", APP, to)
            case ["Binary", ["BinaryOp", "Arith", ["ArithOp", op, how]], a, b]:
                a, b = go(a), go(b)
                if op.startswith("Euclid") and not b.value:
                    name = "div" if op == "EuclideanDiv" else "mod"
                    return E(f"{name} {widen(a, 'int').at(ATOM)} {widen(b, 'int').at(ATOM)}", APP, "int")
                if op.startswith("Euclid"):
                    to = "int" if to == "int" else "nat"
                else:
                    need(how[1:] in (["Allow"], ["Truncate", ["IntRange", to.title()]]), e)
                    need(to == "int" or to == "nat" and op != "Sub", e)
                return binary(widen(a, to), *ARITH[op], widen(b, to), to)
            case ["Binary", ["BinaryOp", "Bitwise", ["BitwiseOp", op, *_], _], a, b]:
                need(to in ("u8", "u64"), e)
                return binary(widen(go(a), to), *BITWISE[op], widen(go(b), "nat" if op[0] == "S" else to), to)
            case ["Binary", ["BinaryOp", "Eq", _], a, b] | ["BinaryOpr", ["BinaryOpr", "ExtEq", "false", _], a, b]:
                return compare(go(a), "=", go(b))
            case ["Unary", ["UnaryOp", "Not"], ["@@", [">", "Binary", ["BinaryOp", "Eq", _], a, b], _]]:
                return compare(go(a), "≠", go(b))
            case ["Binary", ["BinaryOp", "Ne"], a, b]:
                return compare(go(a), "≠", go(b))
            case ["Unary", ["UnaryOp", "Not"], x]:
                return E(f"¬{widen(go(x), 'bool').at(APP)}", 40, "bool")
            case ["Binary", ["BinaryOp", "Inequality", ["InequalityOp", op]], a, b]:
                return compare(go(a), ORDER[op], go(b))
            case ["Multi", ["MultiOp", "Chained", ops], xs]:
                ops = [ORDER[op[2][1]] for op in ops]
                parts = [compare(go(a), op, go(b)).text for a, op, b in zip(xs, ops, xs[1:])]
                return E(" ∧ ".join(parts), 35, "bool")
            case ["Logical", ["LogicalOp", op], a, b]:
                (op, level), a, b = LOGIC[op], widen(go(a), "bool"), widen(go(b), "bool")
                flat = op != "→" and a.level == level
                return binary(E(a.text, ATOM, "bool") if flat else a, op, level, b, "bool", True)
            case ["If", c, a, b]:
                c, a, b = widen(go(c), "bool"), widen(go(a), to), widen(go(b), to)
                return E(f"if {c.text} then {a.text} else {b.text}", 0, to)
            case ["Block", [["Stmt", "Decl", *decl], *rest], x]:
                decl = fields(decl)
                need(decl[":els"] == "None", decl)
                k = kind(decl[":pattern"][2])
                value = widen(self.place(decl[":init"], env, pad + "  "), k)
                inner, name = self.pattern(env, decl[":pattern"])
                body = self.expr(["@@", [">", "Block", rest, x], e[2]], inner, pad)
                gap = "" if body.text[0] == "\n" else f"\n{pad}"
                return E(f"\n{pad}let {name} : {self.type(k)} := {value.text}{gap}{body.text}", 0, body.kind)
            case ["Match", p, arms, "false"]:
                text = f"match {self.place(p, env, pad).text} with"
                for arm in map(fields, arms):
                    need(arm[":guard"][1] == [">", "Const", ["Constant", "Bool", "true"]], arm)
                    _, form, _, variant, inner = arm[":pattern"][1]
                    need(form == "Constructor" and inner == [], arm)
                    text += f"\n{pad}| .{variant} => {widen(self.expr(arm[':body'], env, pad + '  '), to).at(1)}"
                return E(text, 0, to)
            case ["Quant", ["Forall" | "Exists" as which], pairs, x]:
                inner, head = self.binders(env, [(i, kind(t)) for _, i, t in pairs])
                return E(f"{'∀' if which == 'Forall' else '∃'}{head}, {widen(self.expr(x, inner, pad + '  '), 'bool').text}", 0, "bool")
            case ["Closure", pairs, x]:
                inner, head = self.binders(env, [(i, kind(t)) for _, i, t in pairs])
                return E(f"fun{head} => {widen(self.expr(x, inner, pad + '  '), to[2]).text}", 0, to)
            case ["Choose", ":params", [[_, ident, t]], ":cond", c, ":body", ["@@", [">", "Var", same], _]]:
                need(kind(t) == "u8" and same == ident, e)
                inner, head = self.binders(env, [(ident, "u8")])
                return E(f"choose fun{head} => {self.expr(c, inner, pad).text}", 0, to)
            case ["ArrayLiteral", xs]:
                return E(f"[{', '.join(widen(go(x), to[1]).text for x in xs)}]", ATOM, to)
            case ["Call", ":target", target, ":args", args, ":post_args", "None", ":body", "None"]:
                return self.call(target[1:], [go(a) for a in args], go, env, to)
        need(False, "expression", e[1])

    def call(self, target, args, go, env, to):
        match target:
            case ["FnSpec", f]:
                f = go(f)
                need(f in env.values(), "a call of", f.text)
                name, kinds = f.text, f.kind[1]
            case ["Fun", ["CallTargetKind", "DynamicResolved", ":resolved", ["Fun", ":path", path], *_], *_]:
                # The view of a slice or an array is its entries, and that of Runs is the variant.
                need(re.fullmatch(r"(vstd::(slice|array)|fastfrodo::kernels::frodo)::impl&%\d+::view", path), path)
                need(args[0].kind[3:] != (True,), "a view of a mutable reference", args[0].text)
                return E(args[0].text, args[0].level, to)
            case ["Fun", ["CallTargetKind", "Static"], ["Fun", ":path", path], types, _, _]:
                f, name = self.record(path), self.function(path, env)
                given = dict(zip(f[":typ_params"], map(kind, types)))
                fill = lambda k: tuple(map(fill, k)) if isinstance(k, tuple) else given.get(k, k)
                kinds = ["flag" if fill(k) == "bool" else fill(k) for _, k in self.params(f)]
                to = "flag" if to == "bool" != kind(fields(f[":outer_ret"])[":typ"]) else to
            case _:
                need(False, "call", target)
        need(len(args) == len(kinds), name)
        if not args and to[0] == "seq" and name == "Seq.empty":
            return E(f"({name} : {self.type(to)})", ATOM, to)
        return E(" ".join([name, *(widen(a, k).at(ATOM) for a, k in zip(args, kinds))]), APP if args else ATOM, to)

    def clauses(self, es, env, joint):
        level = LOGIC["And" if joint == "∧" else "Implies"][1] + 1
        return [widen(self.expr(e, env, "    "), "bool").at(level) for e in es]

    def lemma(self, path):
        f = self.record(path)
        env, head = self.binders({}, self.params(f))
        parts = self.clauses(f[":require"], env, "→") + [" ∧ ".join(self.clauses(f[":ensure"][1], env, "∧"))]
        need(all(f[k] == "None" for k in OTHER) and f[":ensure"][2] == [], "a clause of another kind", path)
        head = "".join(f" {{{a} : Type}} [Inhabited {a}]" for a in f[":typ_params"]) + head
        self.last.append(f"def {path.split('::')[-1]} : Prop :=\n  ∀{head},\n    " + " →\n    ".join(parts))

    def contract(self, path):
        f = self.record(path)
        name = self.claim(path, path.split("::")[-1].removeprefix("_VERUS_VERIFIED_"))
        need(all(f[k] == "None" for k in OTHER) and f[":ensure"][2] == [], "a clause of another kind", path)
        need(fields(f[":outer_ret"])[":typ"][2] == ["Dt", "Tuple", "0"], "a result", path)
        for t in (fields(p)[":typ"] for p in f[":params"]):
            need(kind(t)[0] != "ref" or t[1] == "MutRef" or t[2] == ["TypDecoration", "Ref"], "by value", t)
        # A type with one value or none that Verus sees says nothing.
        params = [(i, k) for i, k in self.params(f) if k[0] != "data" or len(self.record(k[1])[":variants"]) > 1]
        env, before = self.binders({}, params)
        after, head, old, new, regions = [], [], [], [], {True: [], False: []}
        for v in env.values():
            if v.kind[0] != "ref":
                head.append((v.text, self.type("bool" if v.kind == "flag" else v.kind)))
                old.append(v.text)
                continue
            _, entry, length, mutable = v.kind
            slice = v.text if length is None else f"⟨{v.text}, {length}⟩"
            head.append((v.text, "Slice" if length is None else "usize"))
            regions[mutable].append(f"{entry}.region {slice}")
            old.append(f"({entry}.view {slice} mem)")
            if mutable:
                after.append((v.text + "'", self.type(v.kind)))
                new.append(f"({entry}.view {slice} mem')")
        for part, binders, es in (("requires", before, f[":require"]), ("ensures", before + group(after), f[":ensure"][1])):
            body = " ∧\n  ".join(self.clauses(es, env, "∧")) or "True"
            self.last.append(f"def {name}.{part}{binders} : Prop :=\n  {body}")
        self.last.append(
            f"def {name}{group(head)} : Contract where\n  reads := [{', '.join(regions[False])}]\n"
            f"  writes := [{', '.join(regions[True])}]\n  requires mem := {name}.requires {' '.join(old)}\n"
            f"  ensures mem mem' := {name}.ensures {' '.join(old + new)}"
        )


def fold(line):
    pad = " " * (len(line) - len(line.lstrip()) + 4)
    line = re.sub(r"\([^()]{,40}\)|⟨[^⟩]*⟩| :=?(?= |$)", lambda m: m[0].replace(" ", "\0"), line)
    text = textwrap.fill(line, WIDTH, subsequent_indent=pad, break_long_words=False, break_on_hyphens=False)
    return text.replace("\0", " ")


def module(under, space, items):
    text = re.sub(r" +\n", "\n", "\n\n".join(items))
    head = (
        f"import {under}\n\n/-! Written by tools/verus_to_lean.py from Verus's log of ../code. -/\n\n"
        f"set_option linter.unusedVariables false\n\nnamespace {space}\n\nvariable [Unspecified]\n\n"
    )
    body = "\n".join(fold(line) for line in text.split("\n"))
    return f"{head}{body}\n\nend {space}\n"


def main() -> int:
    crate = Crate(pathlib.Path(sys.argv[1]).read_text())
    for path, text in crate.records.items():
        if path.startswith(MODULES) and re.search(r":is_external_body\s+true", text):
            f = crate.record(path)
            # A function with a ghost argument leaves a stub under its own name, which no call can meet.
            stub = [e[1] for e in f[":require"]] == [[">", "Const", ["Constant", "Bool", "false"]]]
            if not stub and (f[":require"] or f[":ensure"][1:] != [[], []] or any(f[k] != "None" for k in OTHER)):
                crate.contract(path)
    crate.last.append("/-! ## Lemmas of vstd -/")
    for name in LEMMAS:
        crate.lemma(f"vstd::seq::lemma_seq_{name}")
    contracts = module("Spec.Verus", "FrodoAsm.Verus", [*crate.out, "/-! ## Contracts -/", *crate.last])
    crate.out, crate.last, crate.earlier = [], [], dict(crate.names)
    for name in KEM:
        crate.function(f"fastfrodo::frodo::{name}", {})
    for name in MORE:
        crate.lemma(f"vstd::seq::lemma_seq_{name}")
    for name in CLAIMS:
        crate.lemma(f"fastfrodo::frodo::math::correct::lemma_{name}")
    kem = module("Rust.Spec.Seq", "FrodoAsm.Verus.Kem", [*crate.out, "/-! ## Lemmas -/", *crate.last])
    (rust := LEAN.parent / "lean-rust/Rust/Gen").mkdir(parents=True, exist_ok=True)
    return write({LEAN / "Gen/Verus.lean": contracts, rust / "Kem.lean": kem})


if __name__ == "__main__":
    sys.exit(main())
