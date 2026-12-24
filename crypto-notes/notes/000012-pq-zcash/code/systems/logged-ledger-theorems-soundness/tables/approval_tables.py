# approval_tables.py FILE : the mechanical check of Section S3 on the approval's tables (FILE is written by approval_forms.cpp).
# The forms must be the maps of FIPS 197, and the constants of the parts must give B = y^128 + iota y^2 and C = x^128 + iota y.
import sys, copy, functools
import fips197
from fips197 import gmul

class Forms:   # a byte is an affine form over GF(2^8): a frozenset of (variable, coefficient)
    def __init__(s, one, inputs): s.one, s.inputs, s.used = one, inputs, set()
    @staticmethod
    def add(a, b):
        d = dict(a)
        for v, c in b: d[v] = d.get(v, 0) ^ c
        return frozenset((v, c) for v, c in d.items() if c)
    times = staticmethod(lambda a, k: frozenset((v, gmul(c, k)) for v, c in a))
    def const(s, c): return frozenset([(s.one, c)] if c else [])
    def sbox(s, a):   # the variable of a gate is its output less the constant
        u = s.inputs[a]
        s.used.add(u)
        return frozenset([(u, 1), (s.one, 0x63)])

def load(path):
    T = dict(ins=[], outs=[], claims=[])
    for line in open(path):
        w = line.split()
        if w[0] in ('in', 'out'): T[w[0] + 's'].append(frozenset(tuple(map(int, x.split(':'))) for x in w[2:]))
        elif w[0] == 'claim': T['claims'].append(tuple(map(int, w[1:])))
        else: T[w[0]] = list(map(int, w[1:]))
    return T

def maps(T):
    gates, wires, claims, _ = T['size']
    inputs = {f: u for u, f in enumerate(T['ins'])}
    if len(inputs) < gates: return 'two gates share an input'
    A = Forms(wires, inputs)
    secret = [frozenset([(w, 1)]) for w in T['secret']]
    if len(set(T['secret'])) < 64 or min(T['secret']) < gates or max(T['secret']) >= wires: return 'key wires'
    try:
        wz = fips197.expand_key(A, secret[:32])
        F = [fips197.encrypt(A, wz, fips197.counter_block(j), 15 if j == 2 else None) for j in range(3)]
        nF = len(A.used)
        wk = fips197.expand_key(A, secret[32:])
        P = [fips197.encrypt(A, wk, fips197.counter_block(j)) for j in range(7)]
    except KeyError:
        return 'an S-box of FIPS 197 has no gate with its input'
    if len(A.used) < gates: return 'a gate is no S-box of F or P'
    want = [(i, m, b) for i in range(7) for m, b in [(-1, P[i])] + [(i + j, F[j]) for j in range(3)]]   # cl_i = P_i + sum m_(i+j) F_j
    have = [(c, m, T['outs'][16 * q:16 * q + 16]) for q, (c, m) in enumerate(T['claims'])]
    if sorted(want, key=lambda x: x[:2]) != sorted(have, key=lambda x: x[:2]): return 'a claim differs from Com(F(z); k)'
    return nF, len(A.used) - nF

def bmul(a, b):   # B = A[W] / (W^2 + 0x21 W + 1)
    h = gmul(a >> 8, b >> 8)
    return gmul(a & 255, b & 255) ^ h | (gmul(a & 255, b >> 8) ^ gmul(a >> 8, b & 255) ^ gmul(h, 0x21)) << 8
def bpow2(a, j):
    for _ in range(j): a = bmul(a, a)
    return a

def parts(T):
    """A symbol holds two bytes, and Check reads a byte v through t = v W. With ci = 1 / 0x21 the sides of a gate are sums over j < 16:
    X: (ci t) + (ci t)^256; B: a_(j mod 8) t^(2^j); C: g_(j mod 8) t^(2^j) on the output, and (ci t)^128 + (ci t)^32768 on the input."""
    ci, a, g = T['parts'][0], T['parts'][1::2], T['parts'][2::2]
    W = 256
    side = lambda c, t: functools.reduce(int.__xor__, (bmul(c[j % 8], bpow2(t, j)) for j in range(16)))
    for low in (0, 0x5a):   # the other byte of the symbol must not matter
        for y in range(256):
            t = bmul(fips197.linear_layer(y), W) ^ low
            if side(a, t) != bpow2(y, 7) ^ bmul(W, bpow2(y, 1)) or side(g, t) != bmul(W, y): return 'B or C differs'
            t = bmul(bmul(y, W) ^ low, ci)
            if t ^ bpow2(t, 8) != y: return 'X differs'
    holds = [(x, y) for x in range(256) for y in range(256) if bmul(x, bpow2(y, 7) ^ bmul(W, bpow2(y, 1))) == bpow2(x, 7) ^ bmul(W, y)]
    return holds == [(x, fips197.ginv(x)) for x in range(256)] or 'the gate is not the inverse'

if __name__ == '__main__':
    T = load(sys.argv[1])
    print('FIPS 197 vector', fips197.self_test(), '| S-boxes of F and P', maps(T), '| parts give the gate', parts(T))
    def coefficient(U): f = sorted(U['ins'][900]); U['ins'][900] = frozenset([(f[0][0], f[0][1] ^ 1 or 2)] + f[1:])
    def constant(U): U['ins'][40] = Forms.add(U['ins'][40], frozenset([(U['size'][1], 1)]))
    def word(U): U['claims'][2] = (0, 2)
    def byte(U): U['outs'][3], U['outs'][4] = U['outs'][4], U['outs'][3]
    def keys(U): U['secret'] = U['secret'][32:] + U['secret'][:32]
    def part(U): U['parts'][5] ^= 1
    refused = []
    for edit, check in (coefficient, maps), (constant, maps), (word, maps), (byte, maps), (keys, maps), (part, parts):
        U = copy.deepcopy(T)
        edit(U)
        refused.append(isinstance(check(U), str) or edit.__name__)
    print('planted faults refused', refused.count(True), 'of', len(refused), *[x for x in refused if x is not True])
