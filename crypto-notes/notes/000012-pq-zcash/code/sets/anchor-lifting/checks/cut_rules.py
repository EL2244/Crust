# Exhaustive toy checks of the cut rules for bundles and proofs, a ring split into pieces,
# the padded window bound, reading anchor and epoch from residues, and anchor lifetimes.
import itertools as I

# Toy model with ideal proofs: cutting bundles and proofs, with pieces and a dead-line bound.
DEAD = 1


def passes(B, P, T):  # B: set of bundles, P: live proofs (list), T: data
    if any(T['dep'].get(b) is not None and T['dep'][b] not in B for b in B):
        return False
    for p in P:
        if not T['win'][p] or not any(o[0] in B for o in T['lines'][p]):
            return False
    for b in B:
        for o in T['oct'][b]:
            if not any(o in T['lines'][p] for p in P) and not T['slip'][o]:
                return False
    return True


def dead(B, P, T):
    return sum(1 for p in P for o in T['lines'][p] if o[0] not in B) + sum(T['xd'][p] for p in P)


# again=0 is the control without the second proof pass; over=1 also drops proofs above the dead bound
def cut(B, P, T, again, over):
    P = [p for p in P if T['win'][p] and any(o[0] in B for o in T['lines'][p]) and not (over and T['xd'][p] > DEAD)]
    B = {b for b in B if all(any(o in T['lines'][p] for p in P) or T['slip'][o] for o in T['oct'][b])}
    if again:
        P = [p for p in P if any(o[0] in B for o in T['lines'][p])]
    return B, P


oc = {'X': [('X', 0), ('X', 1)], 'Y': [('Y', 0)]}
O = oc['X'] + oc['Y']
subs = [s for r in (1, 2, 3) for s in I.combinations(O, r)]
# c: cases with the second pass; c1/c2: cut result fails without/with the second pass
# d: cases within the dead bound; d1: cut result fails; d2: fails with dependencies respected
n = dict(c=0, c1=0, c2=0, d=0, d1=0, d2=0)
for l0, l1 in I.product(subs, subs):
    for w in I.product((0, 1), repeat=2):
        for s in I.product((0, 1), repeat=3):
            for dep in (None, 'X'):
                for xd in I.product((0, 2), repeat=2):
                    T = dict(oct=oc, lines=[l0, l1], win=w, slip=dict(zip(O, s)), dep={'Y': dep}, xd=xd)
                    jo = lambda B: not ('Y' in B and dep and 'X' not in B)
                    for keep in ({'X', 'Y'}, {'X'}, {'Y'}):
                        for again, k in ((0, 'c1'), (1, 'c2')):
                            B, P = cut(set(keep), [0, 1], T, again, 0)
                            if jo(B):
                                n['c'] += again
                                n[k] += not passes(B, P, T)
                    if passes({'X', 'Y'}, [0, 1], T):
                        B, P = cut({'X', 'Y'}, [0, 1], T, 1, 1)
                        if dead(B, P, T) <= DEAD:
                            n['d'] += 1
                            n['d1'] += not passes(B, P, T)
                            n['d2'] += jo(B) and not passes(B, P, T)
print('cut rules', n)
# Ring in slots, 2 pieces, octets 0..2, octet 1 may straddle; passes iff all lines live or all heads+slips; control: the
# clause read octet by octet
bad = tot = 0
for split in ((0,), (0, 1), (0, 'h')):
    for w in I.product((0, 1), repeat=2):
        for s in I.product((0, 1), repeat=3):
            p0 = {0} | ({1} if len(split) > 1 else set())
            p1 = {2} | ({1} if split != (0, 1) else set())
            backed = lambda o: (w[0] and o in p0) or (w[1] and o in p1)
            ok = all(w) or all(s)
            tot += 1
            bad += all(backed(o) or s[o] for o in range(3)) and not ok
print('ring pieces', tot, 'octet clause fails', bad)
# Window bound with pads, and the epoch bound from e,p of l
L = 8
E = 24
g = 3
v = 0
t = 0
for lo in range(40):
    for hi in range(lo, lo + L):
        for h in range(hi, lo + L):
            for l in range(lo, lo + L):
                t += 1
                v += not h < l + L
                v += l <= hi and l > h
print('padded window', t, v)
ix = lambda l: max(l - g, 0) // E
v = t = 0
for l in range(200):
    e = ix(l)
    p = int((l + L - 1) // E > e)
    for h in range(l, l + L):
        t += 1
        v += not (e <= ix(h) and h < (e + 1) * E + g + L - 1 and h // E <= e + p)
print('epoch bound', t, v)

# Reading anchor and epoch from residues (E=M=24, L=8, g=3) and head-proof life at true sizes
E = 24
L = 8
g = 3
ix = lambda l: max(l - g, 0) // E
timely = lambda e, p, h: e >= 0 and e <= ix(h) and h < (e + 1) * E + g + L - 1 and h // E <= e + p
n = [0] * 5
for h in range(150):
    for l in range(h + 1):
        for e in range(7):
            for p in (0, 1):
                ls = [x for x in range(max(0, h - L + 1), h + 1) if x % E == l % E]
                es = [x for x in (h // E, h // E - 1) if x % 2 == e % 2 and timely(x, p, h)]
                if ls and es:
                    bad = ls[0] != l or es[0] != e
                    n[0] += 1
                    n[1] += bad
                    if h < l + L:
                        n[2] += bad
                    if h < l + L and timely(e, p, h):
                        n[3] += bad
                        n[4] += 1
print(
    'decodable',
    n[0],
    'misread',
    n[1],
    'misread with anchor bound',
    n[2],
    'misread with anchor and epoch bounds',
    n[3],
    'of',
    n[4],
)
al = lambda hi, h: hi <= h and (hi == h or (hi % 16 == 0 and hi > h - 64))
S = {}
for h in range(8000, 8032):
    for hi in range(h - 70, h + 1):
        if al(hi, h):
            k = next(j for j in range(1, 99) if not al(hi, h + j))
            c = 'unaligned' if hi % 16 else ('recent' if hi > h - 16 else 'older')
            S.setdefault(c, set()).add(k)
            assert h + k == (hi + 1 if hi % 16 else hi + 64)
print({c: (min(s), max(s)) for c, s in S.items()})
