"""The seven parameter sets of Section F.1, with exact entries.

A type of row is (D, m, s_y, 10^4 bound). The bound is s_f for the key, a maximum norm for list rows and a
Euclidean norm otherwise. 'pad' is the type of the other precise rows: pads, blinders, ties and late rows."""

Q, SIGMA, MBAR, PASSES, LISTED, TIES = 180990077, 32, 32, 1 << 13, 16, 5
G128 = {0: 1, 1: 1, 31: 1, 32: -1, 64: -1}
G64 = {0: 4, 9: -1, 55: -1, 60: 1}
G64SQ = {0: 4, 2: 1, 6: 1, 62: 1}


def entry(K, d, n, M, nstar, g, s0, sz, tau2, B2, types, assets=False, digits=False):
    """s0 is 256 s_0^2. Ties are used when there is a list type."""
    return dict(K=K, d=d, n=n, M=M, nstar=nstar, g=g, s0=s0, sz=sz, tau2=tau2, B2=B2, types=types,
                assets=assets, digits=digits)


SETS = {
    '2': entry(2, 128, 9, 11, 165, G128, 873, '2299.5', 492, 2715, dict(
        key=(333062, 16856, 3175, '0.30476'), word=(129387, 5733, 7936, '9.935'),
        pad=(15268, 829, 36278, '68.74'))),
    '3': entry(3, 128, 9, 12, 165, G128, 588, '2427.8', 331, 2851, dict(
        key=(137760, 7888, 4881, '0.57934'), word=(67683, 3947, 10664, '14.84'),
        pad=(10229, 699, 39301, '83.78'))),
    '5': entry(5, 64, 18, 27, 17, G64, 2012, '5081.7', 594, 3055, dict(
        key=(123953, 5588, 8079, '0.85957'), word=(158388, 4472, 18114, '11.78'),
        plain=(670943, 18940, 4276, '2.780'), pad=(17165, 1031, 50463, '51.09'))),
    '8': entry(8, 64, 18, 27, 17, G64, 2010, '4986.6', 594, 3055, dict(
        key=(122861, 5531, 8253, '0.87047'), word=(141874, 4478, 18102, '11.78'),
        plain=(600990, 18966, 4273, '2.782'), pad=(16266, 1033, 47593, '51.11'),
        list=(128, 5, 2834391, '2499'))),
    '16': entry(16, 64, 18, 27, 17, G64SQ, 1839, '6150.8', 543, 3055, dict(
        key=(138016, 6499, 7559, '0.75685'), word=(128299, 4690, 20218, '12.71'),
        plain=(545068, 19922, 4758, '2.992'), pad=(14399, 1116, 50230, '53.45'),
        list=(128, 5, 2753234, '2499')), digits=True),
    '2 assets': entry(2, 128, 9, 12, 165, G128, 617, '2535.3', 348, 2849, dict(
        key=(142643, 8085, 4472, '0.56115'), word=(25980, 1467, 15695, '36.07'),
        pad=(11173, 630, 23630, '81.72')), assets=True),
    '5 assets': entry(5, 64, 18, 27, 17, G64, 2129, '4995.9', 629, 3055, dict(
        key=(126274, 5456, 8047, '0.86936'), word=(61217, 2651, 25715, '19.65'),
        plain=(265739, 11508, 5830, '4.494'), pad=(19851, 856, 41936, '49.64')), assets=True),
}


def row_counts(s, k):
    """Rows of each type in a party's statement at roster size k."""
    out = dict(key=s['M'], word=3 if s['assets'] else 2, plain=int('plain' in s['types']), pad=0, list=0)
    if k == 2:
        out['pad'] = 1
    elif 'list' not in s['types'] or k <= 3:
        out['pad'] = 2 * (k - 1)
    elif s['digits']:
        out['list'], out['pad'] = (3 * (k - 1) + 1) // 2, TIES + 2
    else:
        out['list'], out['pad'] = 2 * (k - 1), TIES
    out['pad'] += s['assets']
    return {t: c for t, c in out.items() if c}
