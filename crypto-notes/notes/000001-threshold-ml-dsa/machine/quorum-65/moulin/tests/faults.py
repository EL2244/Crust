"""False answers in a phase, by kind: view tags, shares of v, terms in all parts, whole encrypted responses. lie(kind, call, answer, w, f, n, j) gives the changed answer of holder j."""
KINDS = ('tags', 'shares', 'terms', 'responses')
def lie(kind, call, y, w, f, n, j):
    e, inp = call; y = bytearray(y); v = 1 + 10 * (3 * w - 3 * f - 2); L = 9 * (v // 2) + 5 * (v % 2); step = inp[1] if e == 'phase' else e; at = []
    if kind == 'tags' and step == 'begin': at = range(j % 64, 64 * (w - 1), 64)
    if kind == 'shares' and step == 1: at = [0]
    if kind == 'terms' and step == 2: at = [h * (64 + L) + 9 * k for h in range(n) for k in range(1, 5 * (w - 1) + 1)]
    if kind == 'responses' and step == 'free': at = [64]
    if kind == 'responses' and step == 2:
        o = n * (64 + L) - 64
        for g in range(2 * n):
            if inp[2] >> g & 1: at.append(o + 64); o += 3840
            o += 64
    for k in at:
        if k < len(y): y[k] ^= 1
    return bytes(y)
