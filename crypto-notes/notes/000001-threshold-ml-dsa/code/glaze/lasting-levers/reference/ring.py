"""Section 2 of specs/glaze-lasting-levers.md: classes, vectors, products of two samples, the matrix, top bits and carries."""
from base import *

A, B = ((19, 43 << 45), (38, 253 << 97)), ((18, 75 << 42), (38, 183 << 96))
C = (18, 99 << 40), B[1]
# number: cap, rows, f, (nz, g), y, pm
CLASSES = {1: (4096, 47, 27, A, (24, 5 << 60), (45, 197 << 114)), 2: (16384, 57, 24, B, (23, 39 << 57), (44, 43 << 116)), 3: (65536, 67, 22, C, (23, 37 << 57), (44, 33 << 116)),
           4: (4096, 70, 28, A, (24, 181 << 55), (45, 181 << 114)), 5: (16384, 85, 25, B, (23, 5 << 60), (44, 165 << 114)), 6: (65536, 99, 23, C, (23, 19 << 58), (44, 1 << 121))}
V = lambda name, *parts: cshake("glaze-levers/" + name, strings(parts))


def products(a, t, pairs):
    places = [(u, v) for u in range(a.shape[1]) for v in range(u, a.shape[1])]
    return np.concatenate([sum(e * (a[j, u] * a[k, v] + (u != v) * a[j, v] * a[k, u]) for (u, v), e in zip(places, t.reshape(-1, N))) % Q for j, k in pairs])


def matrix(n, seed, columns):
    out = []
    for r in range(CLASSES[n][1]):
        raw = hashlib.shake_256(V("hashed-matrix" if n > 3 else "tossed-matrix", seed, bytes([n, r])).read(64)).digest(4 * columns + 400)
        words = [num(raw[i:i + 4]) for i in range(0, len(raw), 4)]
        out.append([bisect.bisect_right(SIZES, x >> 1) * (-1 if x & 1 else 1) for x in words if x >> 1 < SIZES[733]][:columns])
    return np.array(out, object)


def k2(n, gram):
    cap, m, f = CLASSES[n][:3]
    A, L = (2**14 * f * cap * np.eye(m, dtype=int).astype(object) - 20 * gram) * 2**40, np.zeros((m, m), object)
    for j in range(m):
        d = A[j, j] - 2**45 - L[j, :j].dot(L[j, :j])
        if d <= 0:
            return False
        L[j, j] = isqrt(d)
        for i in range(j + 1, m):
            x = A[i, j] - L[i, :j].dot(L[j, :j])
            L[i, j] = abs(x) // L[j, j] * (1 if x >= 0 else -1)
            if abs(L[i, j]) > 2**38:
                return False
    rest = A - L.dot(L.T)
    return all(2 * rest[i, i] >= abs(rest[i]).sum() and rest[i, i] >= 0 for i in range(m))


def lines(given):
    d, ints = Draws(b"\1" * 64, b"\2" * 64), lambda x, size: b"".join(le(v, size) for v in x)
    x = d.mod("x", 0, 1536, Q)
    for n, (cap, m, f, (nz, g), y, pm) in CLASSES.items():
        yield f"two values of nz, y, pm and g (chain, 0), class {n}", digest(b"".join(ints(d.chain("chain", 0, c, 2), 24) for c in (nz, y, pm, g)))
        a = np.array([draw(V("vector", b"\3" * 64, bytes([n]), b"\2" * 64, le(j, 2)), 3 * N, Q).reshape(N, 3).T for j in range(3)])
        yield f"values of a_j x a_k for 00, 11, 22, 02 and 12, class {n}", digest(pack(products(a, x, [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]), 132))
        G = matrix(n, b"\4" * 64, 256)
        yield f"G, class {n}", digest(ints(G.flat, 2))
        least = bisect.bisect_left(range(734), True, key=lambda k: not k2(n, np.full((m, m), k * k * cap // 16, object)))
        yield f"K2 on G, and the least k that fails as each entry of a sixteenth of the cap, class {n}", f"{str(k2(n, G.dot(G.T))).lower()} {least}"
    top = (x[:256] << 5) // Q
    yield "the first values of x at 5 bits", str(list(top[:12]))
    yield "slots of Q times the first 256", digest(pack(slots(Q * top % P), 44))
