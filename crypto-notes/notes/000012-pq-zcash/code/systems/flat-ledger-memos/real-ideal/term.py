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


# the coin table, indexed by symbol; shared by F and Sim; no state
def xi(*k):
    return _mk(('N', ('xi',) + k))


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


def sig(sk, m):
    return _mk(('sig', sk, m))


def pubk(dk):
    return H('pub', dk)


def encaps(ek, r):
    if ek == C('weak'):
        r = C(0)  # a hostile ek with a predictable key
    return _mk(('kem', ek, r)), H('kk', ek, r)


def decaps(dk, ct):  # implicit rejection; 'any' = a ciphertext that all keys accept
    a = _T[ct]
    return H('kk', a[1], a[2]) if a[0] == 'kem' and (a[1] == pubk(dk) or a[1] == C('any')) else H('rej', dk, ct)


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
    if x[0] == 'h':
        return x[1] + '(' + ','.join(show(u, d - 1) for u in x[2:8]) + ')'
    return x[0] + '(' + ','.join(show(u, d - 1) for u in x[1:]) + ')'
