# rw_static.py: the static equations outside the top's slot, split into equations on bits and compared with R1, R2 (sizes, heights), R4 and R5
import collections
from tables import mul
from equations import need, join
from bdd import BDD
WIDE = {'root', 'd1', 'port'}; BITS = {'listed', 'named', 'past', 'first', 'up', 'height1', 'deep', 'top'}      # public 16-bit symbols, and public bits
pad = lambda d: d | 0x80 << 56
tag = lambda t, w: w | t << 51 | 0x9f << 56

def permute(a):      # Keccak-p[1600, 12]
    rol = lambda x, r: (x << r | x >> 64 - r) & 2**64 - 1
    s, rc = 1, []
    for i in range(24):
        c = 0
        for j in range(7):
            c |= (s & 1) << 2**j - 1; s = (s << 1 ^ (s >> 7) * 0x71) & 255
        rc.append(c)
    for c in rc[12:]:
        p = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        a = [a[i] ^ p[(i - 1) % 5] ^ rol(p[(i + 1) % 5], 1) for i in range(25)]
        b, x, y = [a[0]] + [0] * 24, 1, 0
        for t in range(24): b[y + 5 * ((2 * x + 3 * y) % 5)] = rol(a[x + 5 * y], (t + 1) * (t + 2) // 2 % 64); x, y = y, (2 * x + 3 * y) % 5
        a = [b[i] ^ ~b[i // 5 * 5 + (i + 1) % 5] & b[i // 5 * 5 + (i + 2) % 5] for i in range(25)]; a[0] ^= c
    return a
def dead_root():      # the climb of a card of zeros
    s = [0] * 25
    for k in range(4): s[16] ^= pad(0x15) * (k == 3); s = permute(s)
    for d in [0x16] + [0x14] * 8: s = permute(s[:8] + [0] * 8 + [pad(d)] + [0] * 8)
    return sum(x << 64 * i for i, x in enumerate(s[:8]))

def public(v, home):
    w = v.split('.'); k = (w[0],) + tuple(map(int, w[1:]))
    if w[0] in ('listed', 'named', 'd1'): need(home[0] == 'content' and k[1] == home[1], 'a public value of another content is read'); k = (w[0],) + k[2:]
    return ('pub',) + k
def scatter(out, c, publics, bits):      # adds weight x publics x bits to the 128 coordinates
    wide = [p for p in publics if p[1] in WIDE]; need(len(wide) < 2, 'a product of two public symbols'); rest = tuple(p for p in publics if p[1] not in WIDE); need(all(p[1] in BITS for p in rest), 'a static equation reads a public field element')
    for w, extra in [(mul(c, 1 << j), (wide[0] + (j,),)) for j in range(16)] if wide else [(c, ())]:
        t = tuple(sorted(set(rest + extra + bits), key=str))
        while w:
            low = w & -w; out[low.bit_length() - 1] ^= {t}; w ^= low

class Static:
    def __init__(s, E):
        s.E, s.T, s.cache = E, E.T, {}
        T = s.T; s.vectors = {'card': dict(u=(T.oU, T.d0), v=(T.oV, T.d0), f=(T.oF, T.batches), p=(T.oP, T.batches)), 'content': dict(u=(T.oU, T.d0), v=(T.oV, T.d0), p=(T.cP, T.batches), g=(T.cG, 64), h=(T.cH, 64))}
    def letters(s, unit, terms, numbers):
        """Replaces the sum over a whole bit vector of (public bit of batch k) x (bit k) by a letter. Terms past_k f_k go, since they are equations of their own."""
        out, pubs, bare = set(), collections.defaultdict(set), collections.defaultdict(set)
        for t in terms:
            a = [x for x in t if x[0] != 'pub']; p = [x for x in t if x[0] == 'pub']
            hit = len(a) == 1 and a[0][0] == 'a' and next(((n, a[0][1] - o) for n, (o, w) in s.vectors[unit].items() if o <= a[0][1] < o + w), None)
            if not hit or (not p and not numbers and hit[0] in 'uvgh'): out.add(t); continue
            n, k = hit
            if ('pub', 'past', k) in p and n in 'fp' and len(terms) > 1: continue
            if len(p) == 1 and p[0][1] != 'past': need(p[0][2] == k and n == 'f', 'a bit vector picks a value of another batch'); pubs[n, p[0][1], p[0][3:]].add(k)
            elif p: out.add(t)
            else: bare[n].add(k)
        for (n, family, i), ks in pubs.items(): need(len(ks) == s.vectors[unit][n][1], 'a value is picked from some batches only'); out.add((('letter', family) + i,))
        for n, ks in bare.items():
            o, w = s.vectors[unit][n]; j = next((j for j in range(9) if ks == {k for k in range(w) if k >> j & 1}), None)
            if j is None or (len(ks) < 3 and not numbers): out |= {(('a', o + k),) for k in ks}
            else: out.add((('letter', 'number', n, j),))
        return out
    def placed(s, unit, where, which, f, r, c, numbers=False):      # one form in one unit: for each coordinate, its terms
        k = unit, where, which, f, r, c, numbers
        if k not in s.cache:
            out = collections.defaultdict(set)
            for w, p, bits in s.E.bits(where, which, f): scatter(out, mul(c, w), tuple(public(v, (0, 0)) for v in p) + r, bits)
            s.cache[k] = {t: s.letters(unit, v, numbers) if unit in s.vectors else v for t, v in out.items()}
        return s.cache[k]
    def on_bits(s, home, terms, constants, numbers=False):
        out = collections.defaultdict(set)
        for (unit, n, where, which), f, r, c in terms:
            mark = (lambda x: x) if (unit, n) == home else (lambda x: ('before',) + x) if (unit, n + 1) == home else (lambda x: (unit, n) + x)
            for t, v in s.placed(unit, where, which, f, tuple(public(x, home) for x in r), c, numbers).items(): out[t] ^= {tuple(x if x[0] == 'pub' else mark(x) for x in e) for e in v}
        for r, c in constants: scatter(out, c, tuple(public(x, home) for x in r), ())
        return [frozenset(v) for v in out.values() if v]

    def run(s, eqs):
        T, units, streams = s.T, collections.defaultdict(list), []
        for l, terms in eqs.items():
            kinds = {p[0] for p, *_ in terms}; need(kinds, 'an equation has no term but a constant')
            if 'stream' in kinds: streams.append(l); continue
            need(len(kinds) == 1 and 'words' not in kinds, 'a static equation reads a pad, or joins units of two sorts'); kind = kinds.pop(); n = max(p[1] for p, *_ in terms)
            need(all(n - p[1] < 2 for p, *_ in terms), 'an equation joins distant cards')
            rel = lambda r: tuple(public(x, (kind, n)) for x in r)
            units[kind, n].append((l, (tuple(sorted((n - p[1], p[2], str(p[3]), f, rel(r), c) for p, f, r, c in terms)), tuple(sorted((rel(r), c) for r, c in s.E.constant.get(l, []))))))
        need(set(units) == {('card', n) for n in range(64 * T.cb)} | {('content', i) for i in range(64 * T.lb)}, 'a row has no equations')
        classes = collections.defaultdict(list)
        for u, v in units.items():
            role = 'content' if u[0] == 'content' and u[1] < T.contents else 'spare content' if u[0] == 'content' else 'top' if u[1] == 0 else 'spare card' if u[1] >= T.cards else 'card 1' if u[1] == 1 else 'card'
            classes[role, tuple(sorted(x for _, x in v))].append(u)
        n = 0
        for (role, _), us in classes.items():
            bits = [e for l, _ in units[us[0]] for e in s.on_bits(us[0], eqs[l], s.E.constant.get(l, []))]; n += len(bits) * len(us)
            hashed = lambda e: any(x[0] in ('in', 'out', 'side') for t in e for x in t)
            want = s.card_calls() if 'content' not in role else s.octet_calls(role == 'content'); have = [e for e in bits if hashed(e)]
            need(len(have) == len(set(have)) and set(have) == want, 'the calls of a %s are not wired as the relation says (%d, %d)' % (role, len(set(have) - want), len(want - set(have))))
            s.logic(role, [e for e in bits if not hashed(e)])
        return len(classes), n + s.stream({l: eqs[l] for l in streams})

    # ---- the relation, written out again
    @staticmethod
    def fixed(k, a, b, value=0, chained=False):      # bits a..b of the block that call k absorbs
        return {frozenset({(('in', k, i),)} | ({(('out', k - 1, i),)} if chained else set()) | ({()} if value >> i - a & 1 else set())) for i in range(a, b)}
    def card_calls(s):
        on, w, r0 = ('a', s.T.oFinal), set(), dead_root()
        for k in range(4): w |= s.fixed(k, 1024, 1600, pad(0x15) * (k == 3), k > 0)
        w |= s.fixed(3, 8 * (496 - 384), 1024, 0, True) | s.fixed(4, 0, 512, 0, True) | s.fixed(4, 1024, 1600, pad(0x16))
        for e in range(8):
            k = 5 + e; w |= s.fixed(k, 1024, 1600, pad(0x14)) | {frozenset({(('side', k),), (('a', s.T.oPosition + e),)})}
            w |= {frozenset({(('out', k - 1, i),), (('in', k, i),), (('in', k, i), ('side', k)), (('in', k, 512 + i), ('side', k))}) for i in range(512)}
        return w | {frozenset({(('out', 12, i),), (('letter', 'root', i // 16, i % 16),)} | ({(on,), ()} if r0 >> i & 1 else set())) for i in range(512)}
    def octet_calls(s, live):
        w = s.fixed(0, 256, 512) | s.fixed(0, 1056, 1600, tag(31, 16 << 40) >> 32) | s.fixed(1, 1056, 1600, tag(31, 18 << 40) >> 32)
        w |= {frozenset({(('in', 1, 512 + i),), (('out', 0, i),)}) for i in range(512)}
        key = lambda *t: tuple(sorted(t, key=str))
        return w | ({frozenset({key(('out', 1, i), ('pub', 'named')), key(('pub', 'd1', i // 16, i % 16), ('pub', 'named'))}) for i in range(496)} if live else set())
    def logic(s, role, eqs):
        """The equations have a solution in their other bits exactly when the bit vectors, numbers and letters meet the relation"""
        T, card = s.T, 'content' not in role; A = lambda i: ('a', i); L = lambda *x: ('letter',) + x; P = lambda *x: ('before',) + x
        on = A(T.oFinal); order = [on, P(*on)] if card else [('pub', 'listed'), ('pub', 'named')]; shown = list(order); vec = s.vectors['card' if card else 'content']
        for n, (o, w) in vec.items():
            for k in range(w): order += [('pub', 'past', k)] * (n == 'p' and not card or n == 'f') + [A(o + k), ('b', o + k)] + ([A(T.oP + k), ('b', T.oP + k)] if n == 'f' else []); shown += [A(o + k), ('pub', 'past', k)]
        key = [A(T.oPosition + i) if i < 8 else L('first', i - 8) for i in range(17)]; size = [('small', i) for i in range(16)]; height = [('small', 16 + i) for i in range(4)]
        if card:
            for i in range(17): order += [key[i], P(*key[i]), A(T.oOrder + i), ('b', T.oOrder + i)] + ([L('deep', i), ('b', T.oPosition + i)] if i < 8 else []); shown += [key[i], P(*key[i]), L('deep', i)]
            order += [('b', T.oFinal)]
            for i in range(20): y = L('up', i) if i < 16 else L('height1', i - 16); order += [('small', i), y, A(T.oSize + i), ('b', T.oSize + i)]; shown += [('small', i), y]
            for i in range(9): order += [L('number', 'f', i), ('pub', 'top', i)]; shown += order[-2:]
        used = {x for e in eqs for t in e for x in t}; order = list(dict.fromkeys(order)); order += sorted(used - set(order), key=lambda x: (x[1:], x[0]) if x[0] in 'ab' else ((), x))
        need(all(x[0] in ('a', 'b', 'small') for x in used - set(shown)), 'a public value or a bit of another row is left out of the comparison')
        B = BDD(order); have = B.exists(B.all(B.zero(e) for e in eqs), used - set(shown)); V = B.var; bits = lambda n: [A(vec[n][0] + k) for k in range(vec[n][1])]
        inside = [B.no(B.apply('&', V(('pub', 'past', k)), V(x))) for n in 'fp' if n in vec for k, x in enumerate(bits(n))]
        if card:
            child = V(on) if role != 'top' else 0
            want = [B.weight(bits('u'), child), B.weight(bits('v'), child), B.weight(bits('p'), child), B.weight(bits('f'), V(on))] + inside
            want += [B.no(B.less(map(V, size), (V(L('up', i)) for i in range(16)))), B.no(B.less(map(V, height), (V(L('height1', i)) for i in range(4))))]
            want += [B.no(B.apply('&', V(key[i]), V(L('deep', i)))) for i in range(8)]
            if role == 'top': want += [V(on)] + [B.no(V(key[i])) for i in range(8)] + [B.same(V(L('number', 'f', i)), V(('pub', 'top', i))) for i in range(9)]
            else: want += [B.implies(V(on), V(P(*on)))]
            if role in ('card', 'spare card'): want += [B.implies(V(on), B.less((V(P(*x)) for x in key), map(V, key)))]
            if role == 'spare card': want += [B.no(V(on))]
        else:
            a, b = (V(('pub', 'listed')), V(('pub', 'named'))) if role == 'content' else (0, 0)
            want = [B.weight(bits(n), a if n in 'uvp' else b) for n in 'uvpgh'] + inside
        need(have == B.all(want), 'the bits of a %s do not say what the relation says' % role)
    def stream(s, eqs):
        """R4: the calls squeeze one sponge from the key, and each bit of tg | ce is its output plus at most one bit of the wiring"""
        T, have, plain, n = s.T, set(), {}, 0
        for l, terms in eqs.items():
            c = max(p[1] for p, *_ in terms if p[0] == 'stream')
            for e in s.on_bits(('stream', c), terms, s.E.constant.get(l, []), True):
                n += 1; port = [t[0] for t in e if len(t) == 1 and t[0][:2] == ('pub', 'port')]
                if not port: have.add((c, e)); continue
                i = 16 * port[0][2] + port[0][3]; rest = e - {(port[0],), (('out', 0, i % 1088),)}
                need(len(port) == 1 and i // 1088 == c and len(e) - len(rest) == 2 and len(rest) < 2 and i not in plain, 'a bit of the ports is not its pad plus one bit'); plain[i] = next(iter(rest), None)
        want = {(0, e) for e in s.fixed(0, 256, 1600, tag(22, 0) << 768)} | {(c, frozenset({(('in', 0, i),), (('before', 'out', 0, i),)})) for c in range(1, 64 * T.stream_groups) for i in range(1600)}
        need(have == want, 'the calls of R4 are not one sponge'); need(set(plain) == set(range(8 * (64 + T.ce))) and not any(plain[i] for i in range(512)), 'the ports are not covered')
        arrow = [('letter', 'number', n, j) for n in 'uv' for j in range((T.d0 - 1).bit_length())]
        fields = [('a', T.oFinal)] + [('letter', 'number', 'f', j) for j in range(9)] + [('a', T.oPosition + j) for j in range(8)] + [('word', 4, j) for j in range(128)] + arrow
        want = [(('card', k) + x,) for k in range(T.cards) for x in fields] + [(('content', i) + x,) for i in range(T.contents) for x in arrow]
        need(sorted(x for x in plain.values() if x) == sorted(want), 'the wiring is not encrypted bit for bit'); return n
