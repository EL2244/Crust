"""The Verus specification, read as a program: each spec fn becomes a Python function.

Integers are exact. A value that Verus leaves unspecified (an index out of bounds, a cast that does not
fit, a division by zero, arbitrary()) raises an exception. A forall runs over the bounds of its guard, and
an exists over the list that the caller gives. The requires and ensures of a lemma become two functions.
"""
import functools, pathlib, re

SRC = pathlib.Path(__file__).resolve().parents[2] / "code/src"
FILES = """aes/spec sha3/spec sha3/mod frodo/spec/mod frodo/spec/bits frodo/spec/codec frodo/spec/generate
frodo/spec/kem frodo/spec/kernels frodo/spec/sample frodo/kernel frodo/math/correct frodo/math/encrypt
frodo/math/inverse frodo/mod frodo/ephemeral""".split()
BITS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "usize": 64}
SCALARS = {*BITS, "int", "nat", "bool"}
TOKEN = re.compile(r"\s+|//[^\n]*|#\[[^\]]*\]|(0x[\da-fA-F_]+?(?=u8|u64|int|\b)|\d[\d_]*)(u8|u16|u32|u64|usize|int|nat)?"
                   r"|([A-Za-z_]\w*(?:::\w+)*!?|==>|&&&|\|\|\||=~=|&&|\|\||<<|>>|[=!<>]=|=>|->|\S)")
# Rust's order of binding, the loosest first.
LEVELS = ["==>", "||", "&&", "== != =~= < <= > >=", "|", "^", "&", "<< >>", "+ -", "* / %"]
LEVEL = {op: i for i, ops in enumerate(LEVELS) for op in ops.split()}


class Seq(list):
    """Hashed by identity, so that a call on the same sequences is computed once."""
    __hash__, __eq__ = object.__hash__, object.__eq__

    def subrange(self, a, b):
        assert 0 <= a <= b <= len(self), "subrange out of bounds"
        if b - a > 16:
            return long(self, a, b)
        part = Seq(self[a:b])
        return SHORT.setdefault(tuple(part), part)

    len = list.__len__
    last = lambda self: self[-1]
    take = lambda self, n: self.subrange(0, n)
    skip = lambda self, n: self.subrange(n, len(self))
    drop_last = lambda self: self.take(len(self) - 1)
    update = lambda self, i, x: Seq(self.take(i) + [x] + self.skip(i + 1))


# One object for each short sequence, such as a seed or a string of 16 bits.
SHORT = {}
long = functools.lru_cache(256)(lambda whole, a, b: Seq(whole[a:b]))


class Struct:
    def __init__(self, **fields):
        self.__dict__.update(fields)


def eq(a, b):
    if isinstance(a, (Seq, tuple)):
        return a is b or len(a) == len(b) and all(map(eq, a, b))
    return a == b


def cast(x, bits):
    assert 0 <= x and (bits is None or x >> bits == 0), "cast out of range"
    return x


def shift(n, bits):
    assert 0 <= n < bits, "shift out of range"
    return n


def arbitrary():
    raise AssertionError("arbitrary()")


@functools.lru_cache(64)
def add(a, b):
    return Seq(a + b)


class Function:
    """One spec fn. Expressions are translated to pairs of Python text and Verus type."""

    def __init__(self, spec, file, text):
        self.spec, self.file, self.count = spec, file, 0
        self.tokens = [(m[1], m[2]) if m[1] else m[3] for m in TOKEN.finditer(text) if m[1] or m[3]] + [""]
        self.name, self.at = self.tokens[0], self.tokens.index("(")
        self.params = self.binders(")")
        self.type = self.maybe("->") and self.kind()

    def peek(self, ahead=0):
        return self.tokens[self.at + ahead]

    def eat(self, token=None):
        found, self.at = self.peek(), self.at + 1
        assert token in (None, found), f"{self.name}: {token} expected at {self.tokens[self.at - 3:self.at + 3]}"
        return found

    def maybe(self, token):
        return self.peek() == token and self.eat()

    def kind(self):
        if self.maybe("("):
            return ("tuple", *self.listed(")", self.kind))
        name = self.eat().split("::")[-1]
        if name == "spec_fn":
            self.eat("("), self.listed(")", self.kind), self.eat("->")
            return ("fn", self.kind())
        if name == "Seq":
            self.eat("<")
            inner = self.kind()
            if self.peek() == ">>":
                self.tokens[self.at:self.at + 1] = ">", ">"
            self.eat(">")
            return ("seq", inner)
        return {"Bits": ("seq", "int"), "Matrix": ("seq", ("seq", "int"))}.get(name, name)

    def listed(self, end, item):
        found = []
        while not self.maybe(end):
            found.append(item())
            self.maybe(",")
        return found

    def binders(self, end):
        def one():
            self.maybe("&")
            name = self.eat()
            return name, self.kind() if self.maybe(":") else None
        self.eat()
        return self.listed(end, one)

    def fresh(self, env, name, kind):
        self.count += 1
        env[name] = (f"{name}_{self.count}", kind)
        return env[name][0]

    def source(self):
        env = {}
        names = [self.fresh(env, *p) for p in self.params]
        while self.peek() != "{":
            self.eat()
        once = not any(k and k[0] == "fn" for _, k in self.params)
        return f"{f'@lru_cache({1 << 17 if self.type in SCALARS else 64})' * once}\ndef {self.spec.python(self)}({', '.join(names)}):\n return {self.block(env)[0]}\n"

    def clauses(self):
        """For a proof fn: the source of requires and ensures, each a function of the parameters."""
        env = {}
        names = ", ".join(self.fresh(env, *p) for p in self.params)
        self.eat("requires")
        parts = [self.listed(end, lambda: self.expr(env)[0]) for end in ("ensures", "{")]
        return [f"lambda {names}: {' and '.join(part)}" for part in parts]

    def block(self, env):
        env, steps = dict(env), []
        self.eat("{")
        while self.maybe("let"):
            names = self.listed(")", self.eat) if self.maybe("(") else self.eat()
            self.eat("=")
            code, kind = self.expr(env)
            self.eat(";")
            if isinstance(names, str):
                steps.append(f"{self.fresh(env, names, kind)} := {code}")
                continue
            whole = self.fresh(env, "_", kind)
            steps.append(f"{whole} := {code}")
            steps += [f"{self.fresh(env, n, kind[i + 1])} := {whole}[{i}]" for i, n in enumerate(names)]
        if (mark := self.peek()) in ("&&&", "|||"):
            parts = []
            while self.maybe(mark):
                parts.append(self.expr(env)[0])
            code, kind = "(" + (" and " if mark == "&&&" else " or ").join(parts) + ")", "bool"
        else:
            code, kind = self.expr(env)
        self.eat("}")
        return (f"({', '.join(steps)}, {code})[-1]" if steps else code), kind

    def expr(self, env, level=0, chains=None):
        if level == len(LEVELS):
            return self.unary(env)
        code, kind = self.expr(env, level + 1, chains)
        chain = [code]
        while LEVEL.get(self.peek()) == level:
            op = self.eat()
            right, other = self.expr(env, level if op == "==>" else level + 1, None if op == "==>" else chains)
            bits, sequences = BITS.get(kind) or BITS.get(other), kind not in SCALARS and other not in SCALARS
            if level == 0:
                code, kind = f"(not {code} or {right})", "bool"
            elif level < 3:
                code, kind = f"({code} {'or' if op == '||' else 'and'} {right})", "bool"
            elif level == 3 and sequences and op not in ("<", "<=", ">", ">="):
                code, kind = f"({'not ' * (op == '!=')}eq({code}, {right}))", "bool"
            elif level == 3:
                chain += [op, right]
                code, kind = "(" + " ".join(chain) + ")", "bool"
            elif op == "<<":
                code = f"({code} << shift({right}, {bits}) & {(1 << bits) - 1})"
            elif op == ">>":
                code = f"({code} >> shift({right}, {bits}))"
            elif level < 7:
                code, kind = f"({code} {op} {right})", kind if kind in BITS else other
            elif op == "+" and (kind and kind[0] == "seq" or other and other[0] == "seq"):
                code = f"add({code}, {right})"
            else:
                nat = kind == other == "nat" and op != "-"
                code, kind = f"({code} {op.replace('/', '//')} {right})", "nat" if nat else "int"
        if chains is not None and len(chain) == 5:
            chains[chain[2]] = f"range({chain[0]} - 2, {chain[4]} + 2)"
        return code, kind

    def unary(self, env):
        if self.maybe("-"):
            return f"(-{self.unary(env)[0]})", "int"
        if self.maybe("!"):
            code, kind = self.postfix(env)
            return (f"(not {code})" if kind == "bool" else f"({code} ^ {(1 << BITS[kind]) - 1})"), kind
        code, kind = self.postfix(env)
        while self.maybe("as"):
            to = self.eat()
            if to != "int" and kind != to and not (kind in BITS and BITS[kind] <= BITS.get(to, 64)):
                code = f"cast({code}, {BITS.get(to)})"
            kind = to
        return code, kind

    def postfix(self, env):
        code, kind = self.atom(env)
        while self.peek() in ("[", ".", "("):
            mark = self.eat()
            if mark == "[":
                index = self.expr(env)[0]
                self.eat("]")
                code, kind = f"{code}[_ if (_ := {index}) >= 0 else None]", kind and kind[1]
            elif mark == "(":
                code, kind = f"{code}({', '.join(c for c, _ in self.arguments(env))})", kind[1]
            elif isinstance(name := self.eat(), tuple):
                code, kind = f"{code}[{name[0]}]", kind[int(name[0]) + 1]
            elif not self.maybe("("):
                code, kind = f"{code}.{name}", {"t_x": ("seq", "int"), "shake_is_128": "bool", "ephemeral": "bool",
                                                "prg": "Prg", "level": "Level"}.get(name, "nat")
            elif code.startswith("self_"):
                code, kind = self.call(name, [(code, kind)] + self.arguments(env))
            else:
                code = f"{code}.{name}({', '.join(c for c, _ in self.arguments(env))})"
                kind = {"len": "nat", "last": kind and kind[1]}.get(name, kind)
        return code, kind

    def arguments(self, env):
        return self.listed(")", lambda: self.expr(env))

    def call(self, name, arguments):
        target = self.spec.find(name, self.file)
        given = {k: a[1] for (_, k), a in zip(target.params, arguments)}
        fill = lambda k: given.get(k) or (tuple(map(fill, k)) if isinstance(k, tuple) else k)
        return f"{self.spec.python(target)}({', '.join(c for c, _ in arguments)})", fill(target.type)

    def closure(self, env):
        env = dict(env)
        names = [self.fresh(env, *p) for p in self.binders("|")]
        return env, names

    def atom(self, env):
        token = self.peek()
        if token == "{":
            return self.block(env)
        if token == "|":
            env, names = self.closure(env)
            code, kind = self.expr(env)
            return f"(lambda {', '.join(names)}: {code})", ("fn", kind)
        self.eat()
        if isinstance(token, tuple):
            return str(int(token[0].rstrip("_"), 0)), token[1] or "nat"
        if token == "(":
            parts = self.arguments(env)
            return parts[0] if len(parts) == 1 else (f"({', '.join(c for c, _ in parts)})", ("tuple", *(k for _, k in parts)))
        if token == "if":
            test, (yes, kind) = self.expr(env)[0], self.block(env)
            self.eat("else")
            no, other = self.atom(env)
            return f"({yes} if {test} else {no})", kind if kind not in ("nat", None) else other
        if token == "match":
            subject, code = self.expr(env)[0], ""
            self.eat("{")
            for case, _, (value, kind) in self.listed("}", lambda: (self.eat(), self.eat("=>"), self.expr(env))):
                code += f"{value} if {subject} == {case!r} else "
            return f"({code}arbitrary())", kind
        if token == "forall":
            env, names = self.closure(env)
            chains = {}
            code = self.expr(env, 0, chains)[0]
            return f"all({code} {' '.join(f'for {n} in {chains[n]}' for n in names)})", "bool"
        if token == "exists":
            env, (name,) = self.closure(env)
            return f"any({self.expr(env)[0]} for {name} in candidates)", "bool"
        if token == "choose":
            env, (name,) = self.closure(env)
            return f"next({name} for {name} in range(256) if {self.expr(env)[0]})", "u8"
        if token == "seq!":
            self.eat("[")
            parts = self.listed("]", lambda: self.expr(env))
            return f"Seq([{', '.join(c for c, _ in parts)}])", ("seq", parts[0][1])
        if token == "Seq::new":
            self.eat("(")
            (count, _), (f, kind) = self.arguments(env)
            return f"Seq(map({f}, range({count})))", ("seq", kind[1])
        if token in ("Seq::empty", "arbitrary") or token.endswith("pow2"):
            self.eat("(")
            parts = self.arguments(env)
            return {"Seq::empty": ("Seq()", None), "arbitrary": ("arbitrary()", None)}.get(token) or (f"(1 << {parts[0][0]})", "nat")
        if token in ("Params", "ParamSet"):
            self.eat("{")
            fields = self.listed("}", lambda: (self.eat(), self.eat(":"), self.expr(env)[0]))
            return f"Struct({', '.join(f'{n}={c}' for n, _, c in fields)})", token
        if token in env:
            return env[token]
        if token in ("true", "false"):
            return token.title(), "bool"
        if token in self.spec.constants:
            return self.spec.constants[token]
        if self.maybe("("):
            return self.call(token.split("::")[-1], self.arguments(env))
        assert re.fullmatch(r"[A-Z]\w*::[A-Z]\w*", token), f"{self.name}: {token}"
        return repr(token), token.split("::")[0]


class Spec:
    """spec.name is the spec fn of that name, and spec["file:name"] that of one file."""

    def __init__(self, root=SRC):
        self.texts, self.made, self.lemmas, self.candidates = {}, {}, {}, []
        self.space = dict(globals(), lru_cache=functools.lru_cache, candidates=self.candidates)
        self.constants = {m[1]: (str(int(m[3], 0)), m[2]) for m in re.finditer(
            r"const (\w+): (\w+) = (\w+);", (root / "sha3/mod.rs").read_text())}
        for file in FILES:
            text = (root / f"{file}.rs").read_text()
            for m in re.finditer(r"^( *)[\w() ]*\bspec fn ((\w+).*?^\1\})", text, re.M | re.S):
                self.texts.setdefault((file, m[3]), m[2])
            for m in re.finditer(r"^[\w() ]*\bproof fn ((\w+).*?^\{)", text, re.M | re.S):
                self.lemmas[m[2]] = file, m[1]

    def python(self, function):
        return re.sub(r"\W", "_", f"{function.file}_{function.name}")

    def find(self, name, file):
        """A name means the function of the same file, or else of the nearest folder."""
        near = lambda f: -sum(a == b for a, b in zip(f.split("/"), file.split("/")))
        key = min((k for k in self.texts if k[1] == name), key=lambda k: near(k[0]))
        if key not in self.made:
            self.made[key] = function = Function(self, key[0], self.texts[key])
            exec(function.source(), self.space)
        return self.made[key]

    def __getitem__(self, key):
        file, name = key.split(":")
        return self.space[self.python(self.find(name, file))]

    def __getattr__(self, name):
        return self["frodo/spec/mod:" + name]

    def replace(self, name, function):
        """Later calls of the spec fn run function."""
        self.space[self.python(self.find(name, "frodo/spec/mod"))] = function

    def lemma(self, name):
        """requires and ensures of the proof fn. An exists in them runs over self.candidates."""
        return [eval(code, self.space) for code in Function(self, *self.lemmas[name]).clauses()]

    def altered(self, name, old, new):
        """The spec fn with the text old, which occurs once, changed to new."""
        function = self.find(name, "frodo/spec/mod")
        text = self.texts[function.file, name]
        assert text.count(old) == 1, old
        own = self.space[self.python(function)]
        exec(Function(self, function.file, text.replace(old, new)).source(), self.space)
        self.space[self.python(function)], changed = own, self.space[self.python(function)]
        return changed
