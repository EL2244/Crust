"""Word functions in text form: reading, cutting parts out, putting calls together (not trusted: Lean compares the result with the original)."""


class Fn:
    def __init__(s, name, n, body=None, outs=None):
        s.name, s.n, s.body, s.outs, s.at, s.next = name, n, [], outs or [], {}, n
        for w in body or []:
            s.add(w)

    def add(s, w):
        """w: the words of a statement; gives the nodes that it defines"""
        k = int(w[2]) if w[0] == 'app' else 1
        s.body.append(w)
        for i in range(s.next, s.next + k):
            s.at[i] = (s.next, w)
        s.next += k
        return ['n%d' % i for i in range(s.next - k, s.next)]

    def call(s, g, args): return s.add(['app', str(g.id), str(len(g.outs))] + list(args))
    def ins(s, a=0, b=None): return ['n%d' % i for i in range(a, s.n if b is None else b)]

    def apps(s):
        """(number of the function, arguments, results)"""
        return [(int(w[1]), w[3:], ['n%d' % i for i in range(b, b + int(w[2]))]) for b, w in sorted({b: w for b, w in s.at.values() if w[0] == 'app'}.items())]

    def stmt(s, a): return s.at.get(int(a[1:]), (0, None))[1] if a[0] == 'n' else None

    def bits(s, a, lo, n):
        """slices for these bits of a word, through a concatenation"""
        w = s.stmt(a)
        if not w or w[0] != 'cat':
            return ['%s:%d:%d' % (a, lo, n)]
        out, pos = [], 0
        for x, p, k in (t.split(':') for t in w[1:]):
            u, v = max(lo, pos), min(lo + n, pos + int(k))
            out += ['%s:%d:%d' % (x, int(p) + u - pos, v - u)] * (u < v)
            pos += int(k)
        return out

    def text(s): return 'fn %d %s %d\n%souts %s\nend\n' % (s.id, s.name, s.n, ''.join(' '.join(w) + '\n' for w in s.body), ' '.join(s.outs))


def nodes(w):
    return [x.split(':')[0] for x in (w[3:] if w[0] == 'app' else w[2:] if w[0] == 'op' else w[1:]) if x[0] == 'n']


def rename(w, m):
    k = 3 if w[0] == 'app' else 2 if w[0] == 'op' else 1
    return w[:k] + [':'.join([m[x.split(':')[0]]] + x.split(':')[1:]) if x[0] == 'n' else x for x in w[k:]]


def cut(f, name, ins, outs):
    """the statements of f that make outs (atoms, or lists of slices) from ins"""
    need, todo = set(), [x for o in outs for x in (nodes(['cat'] + o) if isinstance(o, list) else [o]) if x[0] == 'n']
    while todo:
        a = todo.pop()
        if a not in ins and a not in need:
            w = f.stmt(a)
            assert w and w[0] != 'app', '%s needs %s' % (name, a)
            need.add(a)
            todo += nodes(w)
    g, m = Fn(name, len(ins)), {a: 'n%d' % i for i, a in reversed(list(enumerate(ins)))}
    for a in sorted(need, key=lambda a: int(a[1:])):
        m[a] = g.add(rename(f.stmt(a), m))[0]
    g.outs = [g.add(rename(['cat'] + o, m))[0] if isinstance(o, list) else m.get(o, o) for o in outs]
    return g


def again(g, apps, m):
    """the calls apps in g, with the nodes renamed by m, which learns their results"""
    for i, args, res in apps:
        m.update(zip(res, g.add(['app', str(i), str(len(res))] + [m[a] if a[0] == 'n' else a for a in args])))


def read(path):
    fns, f = {}, None
    for w in map(str.split, open(path)):
        if w[:1] == ['fn']:
            f = fns[w[2]] = Fn(w[2], int(w[3]))
            f.id = int(w[1])
        elif w[:1] == ['outs']:
            f.outs = w[1:]
        elif w and w != ['end'] and w[0] != 'extern':
            f.add(w)
    return fns


def write(path, code, parts):
    """the parts, numbered after the functions of the code"""
    open(path, 'w').write(''.join('extern %d code_%s\n' % (f.id, f.name) for f in code.values()) + ''.join(g.text() for g in parts))
