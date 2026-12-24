# Rows force a run of reads: run logic, exhaustive on R lines, one port, values in {0,1}; mutants drop one row
import itertools

N = 'id st en live ct sa O o pv key nk out lo'.split()
ALL = [dict(zip(N, v)) for v in itertools.product((0, 1), repeat=13)]


def go(sv, R, drop):
    hist, K0, chi, loj = 1, 1, 1, 1
    bad = tot = 0

    def loc(l):
        r = {
            'a': l['ct'] * (l['O'] ^ l['o']),
            'b': l['sa'] * (l['O'] ^ hist),
            'c': l['id'] * (l['live'] ^ 1),
            'd': l['en'] * (l['lo'] ^ loj),
            'e': l['st'] * (l['id'] ^ 1),
            'f': l['st'] * (l['sa'] ^ 1),
            'g': l['live'] ^ l['ct'] ^ l['sa'],
        }
        if sv:
            r.update(h=l['ct'] * (l['key'] ^ l['nk']), i=l['sa'] * (l['key'] ^ K0), j=l['en'] * (l['out'] ^ chi))
        else:
            r.update(h=l['id'] * (l['key'] ^ chi), idle=l['nk'] | l['out'])
        return not any(v for k, v in r.items() if k != drop)

    L = [l for l in ALL if loc(l)]
    Z = dict.fromkeys(N, 0)
    nx = (
        lambda a, b: (drop == 'link' or a['pv'] == b['o'])
        and (drop == 'ids' or a['id'] ^ a['en'] == b['id'] ^ b['st'])
        and (not sv or drop == 'keys' or a['out'] == b['nk'])
    )
    # state: (last line's link fields, parity, a good run is open here, a good run was closed)
    S = {}
    for i in range(R):
        T = {}
        for b in L:
            for (a, par, op, dn), c in (S.items() if i else [((None, 0, 0, 0), 1)]):
                if a and not nx(dict(a), b):
                    continue
                a_ = dict(a) if a else None
                k = sv or b['key'] == chi
                o = (
                    b['live']
                    and k
                    and (
                        (b['O'] == hist and (not sv or b['key'] == K0))
                        or (op and b['O'] == a_['pv'] and (not sv or b['key'] == a_['out']))
                    )
                )
                d = dn or (o and b['lo'] == loj and (not sv or b['out'] == chi))
                s = (tuple((x, b[x]) for x in ('pv', 'id', 'en', 'out')), par ^ b['st'], int(bool(o)), int(bool(d)))
                T[s] = T.get(s, 0) + c
        S = T
    for (a, par, op, dn), c in S.items():
        if (drop == 'end' or nx(dict(a), Z)) and (par or drop == 'sum'):
            tot += c
            bad += c * (not dn)
    return tot, bad


for sv in (0, 1):
    print(
        'Sv' if sv else 'H',
        [go(sv, R, '') for R in (1, 2, 3, 5)],
        'mutants broken',
        {d: go(sv, 3, d)[1] > 0 for d in list('abcdefgh' + 'ij' * sv) + ['keys'] * sv + ['link', 'ids', 'end', 'sum']},
    )
