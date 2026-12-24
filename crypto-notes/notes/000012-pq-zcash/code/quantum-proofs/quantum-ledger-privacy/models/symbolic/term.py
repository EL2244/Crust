# Free term algebra. Terms are ints. Only env.py may call peek.
_T = []
_I = {}
_n = [0]


def reset():
    _T.clear()
    _I.clear()
    _n[0] = 0


def _mk(x):
    i = _I.get(x)
    if i is None:
        i = len(_T)
        _T.append(x)
        _I[x] = i
    return i


def peek(t):
    return _T[t]


def C(c):
    return _mk(('C', c))


def N(s):
    return _mk(('N', s))


def fresh(s='s'):
    _n[0] += 1
    return _mk(('N', (s, _n[0])))


def H(tag, *a):
    return _mk(('h', tag) + a)


def X(*a):
    n = 0
    S = set()
    for t in a:
        x = _T[t]
        if x[0] == 'C' and isinstance(x[1], int):
            n ^= x[1]
        elif x[0] == 'x':
            n ^= x[1]
            S ^= x[2]
        else:
            S ^= {t}
    if not S:
        return C(n)
    if n == 0 and len(S) == 1:
        return next(iter(S))
    return _mk(('x', n, frozenset(S)))


def num(t):
    x = _T[t]
    return x[1] if x[0] == 'C' and isinstance(x[1], int) else None


def add(b, v):
    return _mk(('a', b, v))  # b + v, b a hidden or known pad


TR = ('adr', 'owt', 'oh', 'Bt')  # transparent tuples


def parts(t):
    x = _T[t]
    assert x[0] == 'h' and x[1] in TR, x
    return x[2:]


def kem(core, r):
    return _mk(('kem', core, r))


def dem(K, v, rcm, tx):
    return _mk(('dem', K, v, rcm, tx))


def sig(sk, m):
    return _mk(('sig', sk, m))


def pubk(dk):
    return H('pub', dk)


def enc(core, r, v, rcm, tx):
    if core == C('weak'):
        r = C(0)  # a malicious payee may supply an ek whose shared key is predictable
    return (kem(core, r), dem(H('kk', core, r), v, rcm, tx))


# 'any' is a hypothetical ciphertext that every key accepts, so the model need not assume a robust KEM
def dec(dk, e):
    a, b = _T[e[0]], _T[e[1]]
    if a[0] == 'kem' and (a[1] == pubk(dk) or a[1] == C('any')) and b[0] == 'dem' and b[1] == H('kk', a[1], a[2]):
        return b[2:]
    return None


def vkof(sk):
    return H('vkof', sk)


def ver(vk, m, s):
    x = _T[s]
    return x[0] == 'sig' and vkof(x[1]) == vk and x[2] == m


def show(t, d=3):
    x = _T[t]
    if x[0] == 'C':
        return repr(x[1])
    if x[0] == 'N':
        return '#' + str(x[1]).replace(' ', '')
    if d == 0:
        return '..'
    if x[0] == 'x':
        return '(' + '^'.join([str(x[1])] + [show(u, d - 1) for u in sorted(x[2])]) + ')'
    if x[0] == 'a':
        return '[' + show(x[1], d - 1) + '+' + str(x[2]) + ']'
    if x[0] == 'h':
        return x[1] + '(' + ','.join(show(u, d - 1) for u in x[2:8]) + ')'
    return x[0] + '(' + ','.join(show(u, d - 1) for u in x[1:]) + ')'
