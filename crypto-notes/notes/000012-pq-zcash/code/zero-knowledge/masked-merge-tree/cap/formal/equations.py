# equations.py: sorts the terms of a cap's tables into equations, one for each monomial in the challenge of round 11, and names the places that they read.
# A place is (unit, number, kind, index). Units: card, content, stream (a call of R4), words (hints, slopes, masks eta and pads), slot (the top's calls), wide.
import collections
from tables import mul, tau
is_lambda = lambda v: v.startswith('c.10.')
def split(m): return tuple(v for v in m if is_lambda(v)), tuple(v for v in m if not is_lambda(v))
join = lambda a, b: tuple(sorted(a + b))
class Refused(Exception): pass
def need(ok, why):
    if not ok: raise Refused(why)

class Equations:
    def __init__(s, T):
        s.T, s.forms, s.form_ids, s.eq = T, [], {}, collections.defaultdict(list)
        rows = collections.defaultdict(list)
        for (j, a), p in T.t['row']: rows['row.%d' % j] += [(a, *split(m), c) for m, c in p]
        s.rows = rows
        patterns = collections.defaultdict(lambda: collections.defaultdict(list))
        for (p, i), poly in T.t['pattern']:
            for m, c in poly: l, r = split(m); patterns[p][l].append((i, r, c))
        patterns = {p: [(l, s.form('entry', f)) for l, f in d.items()] for p, d in patterns.items()}
        lin, gates = [], collections.defaultdict(list)
        for (g, p), poly in T.t['lin']:
            for m, c in poly:
                row, l = s.row_of(m); need(c == 1 and all(map(is_lambda, l)), 'a weight of rows is scaled'); lin += [(g, row, join(l, k), f) for k, f in patterns[p]]
        for (g, p), poly in T.t['gate']:
            for m, c in poly:
                if g == T.groups:
                    need('sel.0' in m, 'the wide cell leaves row 0'); l, r = split(m); s.eq[l].append((('wide', 0, 'gate', p), None, tuple(v for v in r if v != 'sel.0'), c))
                else: row, l = s.row_of(m); l, r = split(l); gates[g, row, l].append((p, r, c))
        s.columns = lin + [(g, row, l, s.form('gate', f)) for (g, row, l), f in gates.items()]
        s.constant = collections.defaultdict(list)
        for m, c in T.t['target'][0][1]: l, r = split(m); s.constant[l].append((r, c))
        for (i,), poly in T.t['wide']:
            for m, c in poly: l, r = split(m); s.eq[l].append((('wide', 0, 'entry', i), None, r, c))
        for (cl, out, p), poly in T.t['cell']:
            for m, c in poly: l, r = split(m); s.eq[l].append((('slot', cl, 'out' if out else 'in', p), None, r, c))
    def form(s, kind, terms):
        k = kind, tuple(sorted(terms))
        if k not in s.form_ids: s.form_ids[k] = len(s.forms); s.forms.append(k)
        return s.form_ids[k]
    def row_of(s, m):
        row = [v for v in m if v.startswith('row.')]
        need(len(row) == 1, 'a term is not linear in the weights of rows')
        return row[0], tuple(v for v in m if v != row[0])

    def calls(s):
        """Takes out the equations that make the four rows of each call meet, and those on the selectors of rounds. Each stands alone under its monomial."""
        T, strips, rest, seen = s.T, s.rows['row.0'], [], collections.defaultdict(list)
        need(len({l for _, l, _, _ in strips}) == 64 and all(len(l) == 1 and not r and c == 1 for _, l, r, c in strips), 'rows share a weight')
        by = collections.defaultdict(list)
        for g, row, l, f in s.columns: by[l, row].append((g, f))
        for (l, row), v in by.items():
            kind, terms = s.forms[v[0][1]]; g = sorted(x for x, _ in v)
            junction = row == 'row.0' and len(v) == 2 and g[1] == g[0] + 1 and g[0] % 4 < 3 and g[1] < 4 * T.calls and kind == 'gate'
            phase = row == 'row.0' and len(v) == 1 and kind == 'entry' and [t[0] for t in terms] == [1600, 1601, 1602, 1603]
            if junction:
                fw, bk = (s.forms[f][1] for _, f in sorted(v))
                need([(p + 72, r, c) for p, r, c in fw] == list(bk) and [c for *_, c in fw] == [tau(2 * i) for i in range(len(fw))] and (len(fw) == 1 or fw[-1][0] < 68), 'two rows of a call do not meet')
                seen[g[0]] += [p for p, *_ in fw]
            elif phase:
                need([c for *_, c in terms] == [1, 2, 4, 8], 'selectors of rounds'); seen[g[0]].append('phase')
            else:
                rest += [(x, row, l, f) for x, f in v]; continue
            for _, a, _, _ in strips:
                k = join(l, a); want = [((), 1 << g[0] % 4)] if phase else []
                need(s.constant.pop(k, []) == want and k not in s.eq, 'an equation of a call has another constant or term'); s.eq[k] = None
        for g in range(4 * T.calls): need(sorted(map(str, seen[g])) == sorted(map(str, ['phase'] + list(range(72)) * (g % 4 < 3))), 'a call lacks an equation')
        for g, row, l, f in rest:
            for a, k, r, c in s.rows[row]:
                e = s.eq[join(l, k)]; need(e is not None, 'an equation of a call has another term'); e.append((s.unit(g, a), f, r, c))
        for k in s.constant: need(s.eq[k] is not None, 'an equation of a call has another constant')
        n = len(s.eq); s.degree = max(map(len, s.eq)); need(() not in s.eq, 'a term has no weight'); s.eq = {k: v for k, v in s.eq.items() if v is not None}
        return n
    def unit(s, g, a):      # (unit, number, 'row' or 'call', which)
        T = s.T
        if g >= T.word_row: return 'words', (g - T.word_row, a), 'row', 0
        if g >= T.content_row: b, r = divmod(g - T.content_row, T.content_rows); return 'content', 64 * b + a, 'row', r
        if g >= T.card_row: b, r = divmod(g - T.card_row, 2); return 'card', 64 * b + a, 'row', r
        J, r = divmod(g, 4)
        if J >= T.stream_call: return 'stream', 64 * (J - T.stream_call) + a, 'call', (0, r)
        if J >= T.octet_call: b, k = divmod(J - T.octet_call, 2); return 'content', 64 * b + a, 'call', (k, r)
        need(J >= T.card_call, 'a row of the slot is read from outside'); b, k = divmod(J - T.card_call, 13); return 'card', 64 * b + a, 'call', (k, r)

    def bits(s, where, which, f):
        """A form as terms (weight in K, publics, bits of the unit), by the list of gates in S2"""
        kind, terms = s.forms[f]; out = []
        for p, r, c in terms:
            if where == 'row' and kind == 'entry':
                l, z = divmod(p, 64); need(l < 25, 'lane 25 of a row of bits is read')
                v = ('a', 512 * which + p) if l < 8 else ('b', 512 * which + p - 512) if l < 16 else ('word', 4 * which + (l - 16) // 2, p % 128) if l < 24 else ('small', 64 * which + z)
                out.append((c, r, (v,)))
            elif where == 'row':
                need(228 <= p < 232, 'a row of bits is read by a gate of calls')
                for u in range(8):
                    for i in range(16): x = 512 * which + 64 * u + 16 * (p - 228) + i; out.append((mul(c, 1 << 8 * i + u), r, (('a', x), ('b', x))))
            elif kind == 'entry':
                need(p == 1620 and which[1] == 0, 'an entry of a call is read alone'); out.append((c, r, (('side', which[0]),)))
            else:
                k, row = which; side = 'out' if p < 72 or 160 <= p < 188 else 'in'; need(row == 3 * (side == 'out') and (p < 144 or 160 <= p < 172 or 204 <= p < 208 or 220 <= p < 224), 'a gate that is neither input nor output of a call')
                if p < 144:
                    q = p % 72; out += [(mul(c, 1 << j), r, ((side, k, 16 * q + j),)) for j in range(16)] if q < 68 else [(mul(c, 1 << j), r, ((side, k, 1088 + 128 * (q - 68) + j),)) for j in range(128)]
                else:
                    lanes = [(0, 1), (2, 3), (4, 5, 6, 7)][(p - 160) // 4] if p < 172 else range(8) if p < 208 else range(16)
                    for l in lanes:
                        for i in range(16): out.append((mul(c, 1 << 8 * i + l % 8), r, ((side, k, 64 * l + 16 * (p % 4) + i),) + (('side', k),) * (p >= 220)))
        return out
