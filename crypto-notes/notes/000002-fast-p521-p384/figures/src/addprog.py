# addprog.py: straight-line programs in the notation of chapter 3, run and counted.
# "a·b" is a multiplication, "a²" a squaring, "3a" a small multiple, "[a·b + c·d]" two multiplications under one reduction.
# Several assignments may stand on one line, three or more spaces apart. A line that begins with "round k"
# (k may be negative: an earlier round) makes its multiplications in that round; text after "#" is a comment.
import re, random
SUB = str.maketrans('₀₁₂₃₄₅₆₇₈₉−′', "0123456789-'")
TOK = re.compile(r"\s*([A-Za-z][A-Za-z0-9_]*'*|\d+|[-+()\[\],·²])")
def parse(s):
    t = TOK.findall(s); assert ''.join(t) == re.sub(r'\s', '', s), s; i = [0]
    pk = lambda: t[i[0]] if i[0] < len(t) else None
    def nx(): i[0] += 1; return t[i[0]-1]
    def atom():
        a = nx()
        if a == '(': r = expr(); assert nx() == ')'
        elif a == '[': r = ('red', expr()); assert nx() == ']'
        elif a.isdigit():
            r = ('num', int(a))
            if pk() is not None and re.match(r"[A-Za-z(\[]", pk()): return ('scale', int(a), term1())
        else: r = ('var', a)
        return r
    def term1():
        r = atom()
        if pk() == '²': nx(); r = ('sq', r)
        return r
    def term():
        r = term1()
        while pk() == '·': nx(); r = ('mul', r, term1())
        return r
    def expr():
        neg = pk() == '-'
        if neg: nx()
        r = term(); r = ('scale', -1, r) if neg else r
        while pk() in ('+', '-'): o = nx(); u = term(); r = ('add', r, u if o == '+' else ('scale', -1, u))
        return r
    r = expr(); assert i[0] == len(t), s; return r
class Prog:
    def __init__(s, text, macros=None):
        s.lines = []; s.macros = macros or {}
        for ln in text.translate(SUB).split('\n'):
            ln = ln.split('#')[0].rstrip(); rd = None
            m = re.match(r'\s*round (-?\d+)\s+', ln)
            if m: rd = int(m[1]); ln = ln[m.end():]
            if re.match(r'\s*(in|out|start|end|state):', ln): continue
            for a in re.split(r'\s{3,}', ln.strip()):
                if a: l, r = a.split(' = '); s.lines.append((l.strip(), r.strip(), rd))
    def run(s, env, p=None):
        """returns the values; s.ops lists (name, kind, round), kind M or S; s.red counts reductions"""
        env = dict(env); s.ops = []; s.red = 0; s.D = 0; ready = {v: -99 for v in env}
        def ev(e, name, rd, inside):
            k = e[0]
            if k == 'num': return e[1], -99
            if k == 'var': return env[e[1]], ready[e[1]]
            if k == 'scale': v, r = ev(e[2], name, rd, inside); return e[1]*v, r
            if k == 'add': (a, r), (b, q) = ev(e[1], name, rd, inside), ev(e[2], name, rd, inside); return a+b, max(r, q)
            if k == 'red': n = len(s.ops); v, r = ev(e[1], name, rd, True); assert len(s.ops) == n+2; s.red += 1; s.D += 1; return v, r
            (a, r), (b, q) = ev(e[1], name, rd, False), (ev(e[2], name, rd, False) if k == 'mul' else (None, -99))
            s.ops.append((name, 'M' if k == 'mul' else 'S', rd)); s.red += not inside
            if rd is not None: assert max(r, q) < rd, f'{name}: a factor is not ready in round {rd}'
            v = a*b if k == 'mul' else a*a
            return (v % p if p else v), (rd if rd is not None else -99)
        for l, r, rd in s.lines:
            m = re.match(r'([a-z]+)\((.*)\)$', r)
            if m and m[1] in s.macros:
                ins, outs, q = s.macros[m[1]]; args = [ev(parse(a), l, rd, False)[0] for a in re.split(r',\s*(?![^()]*\))', m[2])]
                e = q.run(dict(zip(ins, args)), p); s.ops += q.ops; s.red += q.red; s.D += q.D
                for a, b in zip(l.split(','), outs): env[a.strip()] = e[b]; ready[a.strip()] = -99
            else:
                v, rr = ev(parse(r), l, rd, False); env[l] = v % p if p else v; ready[l] = rr
        return env
    def cost(s):
        M = sum(k == 'M' for _, k, _ in s.ops); S = len(s.ops)-M
        return dict(products=M+S, M=M, S=S, D=s.D, reductions=s.red)
# the group law, for checking
P384 = 2**384-2**128-2**96+2**32-1; P521 = 2**521-1
class Curve:
    def __init__(c, p, a=None, rng=random):
        c.p = p; c.r = rng; c.a = rng.randrange(p) if a is None else a % p; c.b = rng.randrange(p)
    def rnd(c): return c.r.randrange(1, c.p)
    def point(c):
        while True:
            x = c.rnd(); f = (x**3+c.a*x+c.b) % c.p; y = pow(f, (c.p+1)//4, c.p)
            if y*y % c.p == f: return (x, y)
    def neg(c, P): return P and (P[0], -P[1] % c.p)
    def add(c, *Ps):
        R = None
        for Q in Ps:
            if R is None or Q is None: R = R or Q; continue
            if R[0] == Q[0] and (R[1]+Q[1]) % c.p == 0: R = None; continue
            l = ((3*R[0]**2+c.a)*pow(2*R[1], -1, c.p) if R == Q else (Q[1]-R[1])*pow(Q[0]-R[0], -1, c.p)) % c.p
            x = (l*l-R[0]-Q[0]) % c.p; R = (x, (l*(R[0]-x)-R[1]) % c.p)
        return R
    def mul(c, k, P): return c.neg(c.mul(-k, P)) if k < 0 else c.add(*[P]*k)
    def over(c, P, f, two=2): return (P[0]*f*f % c.p, two*P[1]*f**3 % c.p)      # (X, N) over the denominator f
    def back(c, X, N, f, two=2): return (X*pow(f*f, -1, c.p) % c.p, N*pow(two*f**3, -1, c.p) % c.p)
    def L(c, X, Z): return (3*X*X+c.a*Z**4) % c.p
