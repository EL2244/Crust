"""Word functions (Isa/IR.lean) in their text form: parse, print, run, cut.  Untrusted helper."""
import hashlib, sys
sys.setrecursionlimit(100000)
M = (1 << 64) - 1
COMMUTES = "add mul umulh smulh adc carry and or xor mul52lo mul52hi mul32u mul32s".split()

def sval(x, w):
    x &= (1 << w) - 1
    return x - (1 << w) if x >> (w - 1) else x

def pdep(x, m):
    r = 0
    for i in range(64):
        if m >> i & 1:
            r |= (x & 1) << i; x >>= 1
    return r

def pext(x, m):
    r = k = 0
    for i in range(64):
        if m >> i & 1:
            r |= (x >> i & 1) << k; k += 1
    return r

def op(o, a, b, c):
    n, *p = o.split(":"); p = [int(t) for t in p]
    if n == "add": return (a + b) & M
    if n == "sub": return (a - b) & M
    if n == "mul": return a * b & M
    if n == "umulh": return a * b >> 64
    if n == "smulh": return sval(a, 64) * sval(b, 64) >> 64 & M
    if n == "adc": return (a + b + (c & 1)) & M
    if n == "sbb": return (a - b - (c & 1)) & M
    if n in ("carry", "borrow"):
        w = 1 << p[0]
        return int(a % w + b % w + c % 2 >= w) if n == "carry" else int(a % w < b % w + c % 2)
    if n in ("ovfAdd", "ovfSub"):
        w = p[0]
        s = sval(a, w) + sval(b, w) + c % 2 if n == "ovfAdd" else sval(a, w) - sval(b, w) - c % 2
        return int(2 * s < -(1 << w) or (1 << w) <= 2 * s)
    if n == "and": return a & b
    if n == "or": return a | b
    if n == "xor": return a ^ b
    if n == "tern":
        r = 0
        for k in range(8):
            if p[0] >> k & 1:
                r |= (a if k & 4 else ~a) & (b if k & 2 else ~b) & (c if k & 1 else ~c)
        return r & M
    if n == "shl": return a << b & M if b < 64 else 0
    if n == "shr": return a >> b if b < 64 else 0
    if n == "sar": return sval(a, 64) >> min(b, 63) & M
    if n == "rol": b %= 64; return (a << b | a >> (64 - b)) & M
    if n == "ext": return a >> p[0] & ((1 << p[1]) - 1) & M
    if n == "sext": return sval(a, p[0]) & M
    if n == "eqz": return int(a == 0)
    if n == "ltu": return int(a < b)
    if n == "lts": return int(sval(a, 64) < sval(b, 64))
    if n == "mux": return b if a else c
    if n == "mul52lo": return (a % 2**52) * (b % 2**52) % 2**52
    if n == "mul52hi": return (a % 2**52) * (b % 2**52) >> 52
    if n == "mul32u": return (a % 2**32) * (b % 2**32)
    if n == "mul32s": return sval(a, 32) * sval(b, 32) & M
    if n == "pdep": return pdep(a, b)
    if n == "pext": return pext(a, b)
    if n == "lzcnt": return 64 - a.bit_length()
    if n == "tzcnt": return 64 if a == 0 else (a & -a).bit_length() - 1
    if n == "popcnt": return bin(a).count("1")
    raise ValueError(o)

# An atom is ("n", i) or ("c", v); a statement is ("op", o, a, b, c), ("cat", ((atom, lo, len), ..)),
# ("sel", x, alts), ("app", f, args, k) or ("assert", a).
def atom(s): return ("c", int(s, 16)) if s.startswith("0x") else ("n", int(s[1:]))
def atext(a): return hex(a[1]) if a[0] == "c" else f"n{a[1]}"
def alean(a): return f".c {hex(a[1])}#64" if a[0] == "c" else f".n {a[1]}"
def width(s): return s[3] if s[0] == "app" else 0 if s[0] == "assert" else 1

def uses(s):
    if s[0] == "op": return list(s[2:5])
    if s[0] == "cat": return [x[0] for x in s[1]]
    if s[0] == "sel": return [s[1], *s[2]]
    if s[0] == "app": return list(s[2])
    return [s[1]]

def rename(s, r):
    if s[0] == "op": return ("op", s[1], r(s[2]), r(s[3]), r(s[4]))
    if s[0] == "cat": return ("cat", tuple((r(a), l, n) for a, l, n in s[1]))
    if s[0] == "sel": return ("sel", r(s[1]), tuple(map(r, s[2])))
    if s[0] == "app": return ("app", s[1], tuple(map(r, s[2])), s[3])
    return ("assert", r(s[1]))

class Fn:
    def __init__(self, name, nin, body, outs):
        self.name, self.nin, self.body, self.outs = name, nin, list(body), list(outs)
        self.first, self.pos, i = [], {}, nin      # first node of each statement; statement of each node
        for k, s in enumerate(self.body):
            self.first.append(i)
            for d in range(width(s)): self.pos[i + d] = k
            i += width(s)
        self.size = i

    def key(self): return (self.nin, tuple(self.body), tuple(self.outs))

    def nodes(self, x, table=None):
        v = list(x); assert len(v) == self.nin
        e = lambda a: a[1] if a[0] == "c" else v[a[1]]
        for s in self.body:
            if s[0] == "op": v.append(op(s[1], e(s[2]), e(s[3]), e(s[4])))
            elif s[0] == "cat":
                r = p = 0
                for a, l, n in s[1]: r |= (e(a) >> l & ((1 << n) - 1)) << p; p += n
                v.append(r & M)
            elif s[0] == "sel":
                i = e(s[1]); v.append(e(s[2][i]) if i < len(s[2]) else 0)
            elif s[0] == "app":
                r = table[s[1]].run([e(a) for a in s[2]], table); v += (r + [0] * s[3])[:s[3]]
        return v

    def run(self, x, table=None):
        v = self.nodes(x, table)
        return [a[1] if a[0] == "c" else v[a[1]] for a in self.outs]

    def text(self, ident):
        out = [f"fn {ident} {self.name} {self.nin}"]
        for s in self.body:
            if s[0] == "op": out.append(f"op {s[1]} " + " ".join(map(atext, s[2:5])))
            elif s[0] == "cat": out.append("cat " + " ".join(f"{atext(a)}:{l}:{n}" for a, l, n in s[1]))
            elif s[0] == "sel": out.append("sel " + " ".join(map(atext, [s[1], *s[2]])))
            elif s[0] == "app": out.append(f"app {s[1]} {s[3]} " + " ".join(map(atext, s[2])))
            else: out.append("assert " + atext(s[1]))
        return "\n".join(out + ["outs " + " ".join(map(atext, self.outs)), "end", ""])

    def cut(self, name, ins, outs, commute=False):
        """The part that computes the atoms outs from the atoms ins, numbered canonically; and its site
        (statements to skip, map of nodes).  Fails if it depends on another input."""
        num = {a[1]: i for i, a in reversed(list(enumerate(ins))) if a[0] == "n"}
        rho, body, low = list(ins), [], len(self.body)
        r = lambda a: a if a[0] == "c" else ("n", num[a[1]])
        keys = {}
        def key(a):     # a name of the value that does not depend on the numbering
            if a[0] == "c": return repr(a)
            if a[1] in first: return f"i{first[a[1]]}"
            if a[1] < self.nin: raise KeyError(f"{name}: depends on input n{a[1]}")
            if a not in keys:
                k = self.pos[a[1]]; s = self.body[k]
                t = rename(ordered(s), key)
                keys[a] = hashlib.sha1(repr((t, a[1] - self.first[k])).encode()).hexdigest()
            return keys[a]
        def ordered(s):
            if s[0] == "op" and s[1].split(":")[0] in COMMUTES and key(s[3]) < key(s[2]): return (*s[:2], s[3], s[2], s[4])
            return s
        first = dict(num)
        stack = [(a, 0) for a in reversed(outs)]
        while stack:
            a, done = stack.pop()
            if a[0] == "c" or a[1] in num: continue
            if a[1] < self.nin: raise KeyError(f"{name}: depends on input n{a[1]}")
            k = self.pos[a[1]]; s = ordered(self.body[k]) if commute else self.body[k]
            if not done:
                stack.append((a, 1)); stack += [(b, 0) for b in reversed(uses(s))]
                continue
            body.append(rename(s, r)); low = min(low, k)
            for d in range(width(s)):
                num[self.first[k] + d] = len(rho); rho.append(("n", self.first[k] + d))
        return Fn(name, len(ins), body, [r(a) for a in outs]), (low, rho)

def site_lean(site): return f"⟨{site[0]}, [" + ", ".join(map(alean, site[1])) + "]⟩"

def parse(text):
    table, cur = [], None
    for line in text.splitlines():
        w = line.split()
        if not w or w[0] == "#": continue
        if w[0] == "extern": table.append(None)
        elif w[0] == "fn": cur = (w[2], int(w[3])); body, outs = [], []
        elif w[0] == "outs": outs = [atom(t) for t in w[1:]]
        elif w[0] == "end": table.append(Fn(cur[0], cur[1], body, outs))
        elif w[0] == "op":
            a = [atom(t) for t in w[2:]] + [("c", 0)] * 3; body.append(("op", w[1], *a[:3]))
        elif w[0] == "cat":
            body.append(("cat", tuple((atom(a), int(l), int(n)) for a, l, n in (t.split(":") for t in w[1:]))))
        elif w[0] == "sel": body.append(("sel", atom(w[1]), tuple(atom(t) for t in w[2:])))
        elif w[0] == "app": body.append(("app", int(w[1]), tuple(atom(t) for t in w[3:]), int(w[2])))
        elif w[0] == "assert": body.append(("assert", atom(w[1])))
        else: raise ValueError(line)
    return table
