"""Helpers of gen_lean.py: integer lattices, substitution in polynomials, and calls of Singular."""
import math, subprocess, re, os, hashlib, json
from fractions import Fraction
from formula import padd, pmul, ppow, mmul, linear_in, smooth

LIMIT = 40000       # terms
CACHE = os.environ.get('FORMULA_CACHE', os.path.expanduser('~/.cache/formula-certs'))


STORED, USED = {}, {}   # answers of Singular: read from the catalogue, and used in this run


class TooBig(Exception):
    pass


def int_solve(gens, target):
    """Integers c with sum c_i gens_i = target (vectors are dicts), or None."""
    rows = [(dict(g), {i: 1}) for i, g in enumerate(gens)]
    t, c = dict(target), {}
    sub = lambda u, v, k: {x: y for x, y in ((x, u.get(x, 0) - k * v.get(x, 0)) for x in set(u) | set(v)) if y}
    for key in sorted({k for g in gens for k in g} | set(target)):
        act = [r for r in rows if r[0].get(key)]
        rows = [r for r in rows if not r[0].get(key)]
        while len(act) > 1:
            act.sort(key=lambda r: abs(r[0][key]))
            p, new = act[0], [act[0]]
            for r in act[1:]:
                q = r[0][key] // p[0][key]
                r = (sub(r[0], p[0], q), sub(r[1], p[1], q))
                (new if r[0].get(key) else rows).append(r)
            act = new
        if t.get(key):
            if not act or t[key] % act[0][0][key]:
                return None
            q = t[key] // act[0][0][key]
            t, c = sub(t, act[0][0], q), sub(c, act[0][1], -q)
    return [c.get(i, 0) for i in range(len(gens))]


def pvars(p):
    return {v for m in p for v, _ in m}


def psub(p, v, q):
    """p with q in place of v."""
    by = {}
    for m, c in p.items():
        d = dict(m).get(v, 0)
        by.setdefault(d, {})[tuple(x for x in m if x[0] != v)] = c
    if list(by) in ([0], []):
        return p
    r = {}
    for d in range(max(by), -1, -1):    # Horner
        if len(r) * len(q) > 60 * LIMIT:
            raise TooBig
        r = padd(pmul(r, q), by.get(d, {}))
        if len(r) > LIMIT:
            raise TooBig
    return r


def pfrac(p, v, num, den):
    """The numerator of p with num / den in place of v; den is a single term."""
    if den == {(): 1}:
        return psub(p, v, num)
    by = {}
    for m, c in p.items():
        by.setdefault(dict(m).get(v, 0), {})[tuple(x for x in m if x[0] != v)] = c
    r, dk = {}, {(): 1}
    for d in range(max(by, default=0), -1, -1):
        if len(r) * len(num) > 60 * LIMIT or len(r) > LIMIT:
            raise TooBig
        r = padd(pmul(r, num), pmul(by.get(d, {}), dk))
        dk = pmul(dk, den)
    return r


def primitive(p, units):
    """p without its content 2^i 3^j and without the powers of the given letters that divide it."""
    if not p:
        return p
    d = math.lcm(*[Fraction(c).denominator for c in p.values()])
    g = math.gcd(*[int(c * d) for c in p.values()])
    i, j = exps(g)
    low = {u: min(dict(m).get(u, 0) for m in p) for u in units}
    return {tuple((u, k - low.get(u, 0)) for u, k in m if k > low.get(u, 0)): int(c * d) // (2 ** i * 3 ** j) for m, c in p.items()}


def unit_solve(p, v):
    """If p = c v + r with c a number 2^i 3^j up to sign: (c, r)."""
    s = linear_in(p, v)
    if not s or list(s[0]) != [()]:
        return None
    c = Fraction(s[0][()])
    return (c, s[1]) if smooth(abs(c.numerator)) and smooth(c.denominator) else None


def exps(k):
    i = j = 0
    while k % 2 == 0:
        k, i = k // 2, i + 1
    while k % 3 == 0:
        k, j = k // 3, j + 1
    return i, j


def inverse_monomial(c):
    """1/c as a polynomial in half and third, for an integer c = +-2^i 3^j."""
    i, j = exps(abs(int(c)))
    return {tuple(x for x in (('half', i), ('third', j)) if x[1]): 1 if c > 0 else -1}


def split_unit(p, v, n):
    """(k, r, q) with n^k p = r + (n v - 1) q, r free of v."""
    k = max([dict(m).get(v, 0) for m in p] or [0])
    r, q = {}, {}
    for m, c in p.items():
        j = dict(m).get(v, 0)
        rest = tuple(x for x in m if x[0] != v)
        r[rest] = r.get(rest, 0) + c * n ** (k - j)
        for i in range(j):
            mm = mmul(rest, ((v, i),)) if i else rest
            q[mm] = q.get(mm, 0) + c * n ** (k - j + i)
    return k, {m: c for m, c in r.items() if c}, {m: c for m, c in q.items() if c}

# ---------------------------------------------------------------- Singular


def singular(polys, script, timeout=40):
    """polys: {name: polynomial over Q}; script prints lines; returns (lines, decoder) or None."""
    vs = sorted({v for p in polys.values() for v in pvars(p)}) or ['dummy']
    nm = {v: 'v%d' % i for i, v in enumerate(vs)}

    def enc(p):
        return '+'.join('(%s)%s' % (c, ''.join('*%s^%d' % (nm[v], k) for v, k in m)) for m, c in sorted(p.items())) or '0'

    def dec(s):
        r = {}
        for sg, body in re.findall(r'([+-]?)([^+-]+)', s.strip()):
            c, m = Fraction(1), {}
            for t in body.split('*'):
                if t[0] == 'v':
                    v, _, k = t.partition('^')
                    m[vs[int(v[1:])]] = int(k or 1)
                else:
                    c *= Fraction(t)
            if c:
                r[tuple(sorted(m.items()))] = -c if sg == '-' else c
        return r
    text = 'ring R=0,(%s),dp; short=0; option(redSB);\n' % ','.join(nm[v] for v in vs)
    text += ''.join('poly %s=%s;\n' % (n, enc(p)) for n, p in polys.items()) + script + '\nquit;\n'
    key = hashlib.sha256(text.encode()).hexdigest()[:24]
    path = os.path.join(CACHE, key)
    if key in STORED:
        out = STORED[key]
    elif os.environ.get('FORMULA_STORED_ONLY'):
        raise SystemExit('this formula has no stored certificate for a step')
    elif os.path.exists(path):
        out = json.load(open(path))
    else:
        try:
            out = subprocess.run(['Singular', '-q', '--no-warn'], input=text, capture_output=True, text=True, timeout=timeout).stdout
        except subprocess.TimeoutExpired:
            out = None
        except FileNotFoundError:
            raise SystemExit('this formula has no stored certificate for a step, and Singular is not installed')
        os.makedirs(CACHE, exist_ok=True)
        with open('%s.%d' % (path, os.getpid()), 'w') as h:
            json.dump(out, h)
        os.replace(h.name, path)
    USED[key] = out
    if out is None or '?' in out:
        return None
    return out.strip().split('\n'), dec


def factors(p):
    """Irreducible factors [(polynomial, multiplicity)] and the constant."""
    if not pvars(p):
        return [], p.get((), 0)
    r = singular({'f': p}, 'list L=factorize(f); int i; for(i=1;i<=size(L[2]);i++){ string(L[2][i]); string(L[1][i]); }')
    if not r:
        return None
    ls, dec = r
    fs = [(dec(ls[i + 1]), int(ls[i])) for i in range(0, len(ls), 2)]
    return [f for f in fs if pvars(f[0])], [f[0][()] for f in fs if not pvars(f[0])][0]


def multiplier(ideal, goal, nz, timeout=40):
    """Exponents e with prod nz_i^e_i goal in the ideal (small ones, found greedily), or None."""
    ps = {'g%d' % i: g for i, g in enumerate(ideal)}
    ps.update({'n%d' % i: c for i, c in enumerate(nz)})
    ps['G'] = goal
    n = len(nz)
    s = 'ideal I=%s; ideal J=std(I); poly r=reduce(G,J); int i; int k; int j; int ok; poly t;\n' % ','.join('g%d' % i for i in range(len(ideal)))
    s += 'if (r==0) { "%s"; quit; }\n' % ' '.join(['e'] + ['0'] * n)
    if n:
        s += 'list N=%s; intvec e=0:%d;\n' % (','.join('n%d' % i for i in range(n)), n)
        s += '''for(k=1;k<=3;k++){ for(i=1;i<=%d;i++){ if (reduce(r*N[i]^k,J)==0) { e[i]=k; "e "+string(e); quit; } } }
t=r; ok=0;
for(k=1;k<=3 && ok==0;k++){ for(i=1;i<=%d && ok==0;i++){ t=reduce(t*N[i],J); e[i]=e[i]+1; if (t==0) { ok=1; } } }
if (ok==0) { "none"; quit; }
for(i=1;i<=%d;i++){ while (e[i]>0) { e[i]=e[i]-1; t=r; for(j=1;j<=%d;j++){ for(k=1;k<=e[j];k++){ t=reduce(t*N[j],J); } }
  if (t!=0) { e[i]=e[i]+1; break; } } }
"e "+string(e); quit;
''' % (n, n, n, n)
    s += '"none";'
    r = singular(ps, s, timeout)
    if not r or not r[0][-1].startswith('e'):
        return None
    return [int(x) for x in re.split(r'[ ,]+', r[0][-1].strip())[1:]]


def lift(ideal, goal, timeout=90):
    """Cofactors c with sum c_i ideal_i = goal, or None."""
    ps = {'g%d' % i: g for i, g in enumerate(ideal)}
    ps['G'] = goal
    s = 'ideal I=%s; matrix T=lift(I,ideal(G)); int i; for(i=1;i<=%d;i++){ string(T[i,1]); }' % (
        ','.join('g%d' % i for i in range(len(ideal))), len(ideal))
    r = singular(ps, s, timeout)
    if not r or len(r[0]) != len(ideal):
        return None
    cs = [r[1](x) for x in r[0]]
    t = dict(goal)
    for c, g in zip(cs, ideal):
        t = padd(t, pmul(c, g), -1)
    return None if t else cs
