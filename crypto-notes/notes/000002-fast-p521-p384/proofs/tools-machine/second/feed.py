#!/usr/bin/env python3
"""feed.py RECORD < EXPORT > CHECKER_INPUT: passes an export file of xport to the checker line by line, and records what
the checker is given and asked to check. It reads each line as the checker does and hashes every name, level, term and
declaration (BLAKE2b, 128 bits; binder names, binder kinds and reducibility hints are left out, since typing does not
depend on them). It stops with an error, and so cuts the checker's input, unless the file has this shape:
  a metadata line, the given declarations, a second metadata line, the module's own declarations, and a last line
  {"end": ...}, which it does not pass on, whose count of own declarations agrees.
RECORD (JSON, compressed with gzip) holds the own declarations (name, statement hash, definition hash, kind), the hashes of the given ones,
the own axioms (name, shape of the statement, whether the name less its last three parts is an own constant), and the
own declarations whose terms name a constant of USE_BARRED. second.py link reads these records."""
import gzip, json, sys
from hashlib import blake2b

USE_BARRED = {'sorryAx', 'Lean.ofReduceBool', 'Lean.ofReduceNat', 'Lean.trustCompiler', 'Lean.reduceBool', 'Lean.reduceNat'}


def h(b):
    return blake2b(b, digest_size=16).digest()


def main(record):
    names, nstr, npre = [h(b'anonymous')], [''], [0]
    levels = [h(b'zero')]
    ex, kind, c1, c2, bad = [], bytearray(), [], [], []      # per term: hash, kind, two children, barred names within
    own, given, axioms, barred, section, end = [], [], [], [], 0, None
    out = sys.stdout.buffer
    U = lambda ix: h(b'U' + b''.join(names[i] for i in ix))     # universe parameters, by name
    L = lambda ix: b''.join(levels[i] for i in ix)

    def stmt(d):
        return h(b'S' + names[d['name']] + U(d['levelParams']) + ex[d['type']])

    def note(d, k, s, f, refs):
        if section == 1:
            given.append(('S', s.hex(), nstr[d['name']]) if k == 'axiom' else ('F', f.hex(), nstr[d['name']]))
        elif section == 2:
            own.append((nstr[d['name']], s.hex(), f.hex(), k))
            hit = set()
            for e in refs:
                if bad[e]: hit |= bad[e]
            barred.extend((nstr[d['name']], nstr[x]) for x in sorted(hit))
        else:
            raise SystemExit('feed: a declaration before the metadata line')

    for raw in sys.stdin.buffer:
        j = json.loads(raw)
        if 'ie' in j:
            if j['ie'] != len(ex): raise SystemExit('feed: terms out of order')
            a = b = -1; m = None
            if 'app' in j:
                p = j['app']; a, b = p['fn'], p['arg']; k = b'A'; x = h(b'A' + ex[a] + ex[b])
                m = bad[a] if not bad[b] else bad[b] if not bad[a] else bad[a] | bad[b]
            elif 'lam' in j or 'forallE' in j:
                k = b'L' if 'lam' in j else b'P'; p = j['lam'] if 'lam' in j else j['forallE']
                a, b = p['type'], p['body']; x = h(k + ex[a] + ex[b])
                m = bad[a] if not bad[b] else bad[b] if not bad[a] else bad[a] | bad[b]
            elif 'const' in j:
                p = j['const']; k = b'C'; a = p['name']; x = h(b'C' + names[a] + L(p['us']))
                if nstr[a] in USE_BARRED: m = frozenset([a])
            elif 'bvar' in j:
                k = b'V'; x = h(b'V' + str(j['bvar']).encode())
            elif 'sort' in j:
                k = b'S'; x = h(b'S' + levels[j['sort']])
            elif 'letE' in j:
                p = j['letE']; k = b'T'; a, b, t = p['value'], p['body'], p['type']
                x = h(b'T' + ex[t] + ex[a] + ex[b])
                m = frozenset().union(*[bad[y] for y in (t, a, b) if bad[y]]) or None
            elif 'proj' in j:
                p = j['proj']; k = b'J'; a = p['struct']; x = h(b'J' + names[p['typeName']] + ex[a] + str(p['idx']).encode()); m = bad[a]
            elif 'natVal' in j:
                k = b'N'; x = h(b'N' + j['natVal'].encode())
            elif 'strVal' in j:
                k = b'R'; x = h(b'R' + j['strVal'].encode())
            else:
                raise SystemExit('feed: a term of unknown kind: ' + raw[:200].decode(errors='replace'))
            ex.append(x); kind += k; c1.append(a); c2.append(b); bad.append(m)
        elif 'in' in j:
            if j['in'] != len(names): raise SystemExit('feed: names out of order')
            if 'str' in j:
                p = j['str']; names.append(h(b'n' + names[p['pre']] + p['str'].encode())); s = p['str']
            else:
                p = j['num']; names.append(h(b'm' + names[p['pre']] + str(p['i']).encode())); s = str(p['i'])
            nstr.append(nstr[p['pre']] + '.' + s if p['pre'] else s); npre.append(p['pre'])
        elif 'il' in j:
            if j['il'] != len(levels): raise SystemExit('feed: levels out of order')
            if 'succ' in j: levels.append(h(b'+' + levels[j['succ']]))
            elif 'max' in j: levels.append(h(b'M' + levels[j['max'][0]] + levels[j['max'][1]]))
            elif 'imax' in j: levels.append(h(b'I' + levels[j['imax'][0]] + levels[j['imax'][1]]))
            else: levels.append(h(b'P' + names[j['param']]))
        elif 'end' in j:
            end = j['end']
            break
        elif 'meta' in j:
            section += 1
            if section > 2: raise SystemExit('feed: more than two metadata lines')
        elif 'axiom' in j:
            d = j['axiom']; s = stmt(d); note(d, 'axiom', s, h(b'F' + b'axiom\0' + s), [d['type']])
            if section == 2: axioms.append((d['name'], shape(d['type'], kind, c1, c2, nstr)))
        elif 'def' in j or 'thm' in j or 'opaque' in j:
            k = 'def' if 'def' in j else 'thm' if 'thm' in j else 'opaque'; d = j[k]; s = stmt(d)
            note(d, k, s, h(b'F' + k.encode() + b'\0' + s + ex[d['value']]), [d['type'], d['value']])
        elif 'quot' in j:
            d = j['quot']; s = stmt(d); note(d, 'quot', s, h(b'F' + b'quot\0' + s + d['kind'].encode()), [d['type']])
        elif 'inductive' in j:
            d = j['inductive']; N = lambda ix: h(b''.join(names[i] for i in ix))
            parts = [b'T' + stmt(t) + N(t['all']) + N(t['ctors']) + json.dumps([t['numParams'], t['numIndices'], t['numNested'],
                     t['isRec'], t['isReflexive'], t['isUnsafe']]).encode() for t in d['types']]
            parts += [b'K' + stmt(c) + names[c['induct']] + json.dumps([c['cidx'], c['numParams'], c['numFields'],
                      c['isUnsafe']]).encode() for c in d['ctors']]
            parts += [b'R' + stmt(r) + N(r['all']) + h(b''.join(names[u['ctor']] + ex[u['rhs']] + str(u['nfields']).encode() + b'\0'
                      for u in r['rules'])) + json.dumps([r['numParams'], r['numIndices'], r['numMotives'], r['numMinors'], r['k'],
                      r['isUnsafe']]).encode() for r in d['recs']]
            f = h(b'F' + b'inductive\0' + b''.join(h(p) for p in parts))
            if section == 1:
                given.append(('F', f.hex(), nstr[d['types'][0]['name']]))
            else:
                for x in d['types'] + d['ctors'] + d['recs']:
                    note(x, 'inductive', stmt(x), f, [x['type']] + [u['rhs'] for u in x.get('rules', [])])
        else:
            raise SystemExit('feed: a line of unknown kind: ' + raw[:200].decode(errors='replace'))
        out.write(raw)
    out.flush()
    if end is None: raise SystemExit('feed: the file ended before its last line')
    if section != 2: raise SystemExit('feed: %d metadata lines, not 2' % section)
    if sys.stdin.buffer.read(1): raise SystemExit('feed: lines after the last line')
    if end['written'] != len(own): raise SystemExit('feed: %d own declarations, the exporter wrote %d' % (len(own), end['written']))
    mine = {n for n, _, _, _ in own}
    up3 = lambda n: npre[npre[npre[n]]]
    with gzip.open(record, 'wt') as o:
        json.dump({'end': end, 'own': own, 'given': given, 'terms': len(ex), 'barred': barred,
                   'axioms': [(nstr[n], s, nstr[up3(n)] in mine) for n, s in axioms]}, o)


def shape(t, kind, c1, c2, nstr):
    """native if t is Eq Bool (Decidable.decide p) true, bool if t is Eq Bool b true, other otherwise."""
    app = lambda e: (c1[e], c2[e]) if kind[e] == ord('A') else (None, None)
    const = lambda e: nstr[c1[e]] if e is not None and kind[e] == ord('C') else None
    f, rhs = app(t)
    f, lhs = app(f) if f is not None else (None, None)
    f, ty = app(f) if f is not None else (None, None)
    if const(f) != 'Eq' or const(ty) != 'Bool' or const(rhs) != 'Bool.true': return 'other'
    while kind[lhs] == ord('A'): lhs = c1[lhs]
    return 'native' if const(lhs) == 'Decidable.decide' else 'bool'


if __name__ == '__main__':
    main(sys.argv[1])
