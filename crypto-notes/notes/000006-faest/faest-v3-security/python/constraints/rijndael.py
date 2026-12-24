"""Plain Rijndael on bytes (FIPS 197). It does not use transcription.py."""


def xt(a):
    """Multiply by x in F_256."""
    return ((a << 1) ^ 0x11B) & 0xFF if a & 0x80 else a << 1


def gm(a, b):
    """Multiply in F_256."""
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = xt(a)
        b >>= 1
    return r


INV = [0] * 256
for a in range(1, 256):
    for b in range(1, 256):
        if gm(a, b) == 1:
            INV[a] = b


def aff(b):
    """The affine map of the S-box."""
    r = b
    for s in (1, 2, 3, 4):
        r ^= ((b << s) | (b >> (8 - s))) & 0xFF
    return r ^ 0x63


SB = [aff(INV[a]) for a in range(256)]


def expand(key, Nb):
    """The words of the expanded key and the number of rounds, for a state of Nb columns."""
    Nk = len(key) // 4
    R = max(Nk, Nb) + 6
    W = [list(key[4 * i : 4 * i + 4]) for i in range(Nk)]
    rc = 1
    for i in range(Nk, Nb * (R + 1)):
        t = list(W[i - 1])
        if i % Nk == 0:
            t = [SB[x] for x in t[1:] + t[:1]]
            t[0] ^= rc
            rc = xt(rc)
        elif Nk > 6 and i % Nk == 4:
            t = [SB[x] for x in t]
        W.append([a ^ b for a, b in zip(W[i - Nk], t)])
    return W, R


def enc(key, pt, trace=None):
    """Encrypt one block. If given, trace[j] receives the state after ShiftRows in round j."""
    Nb = len(pt) // 4
    W, R = expand(key, Nb)
    sh = {4: (0, 1, 2, 3), 6: (0, 1, 2, 3), 8: (0, 1, 3, 4)}[Nb]
    S = [[pt[4 * c + r] ^ W[c][r] for c in range(Nb)] for r in range(4)]
    for j in range(1, R + 1):
        S = [[SB[S[r][(c + sh[r]) % Nb]] for c in range(Nb)] for r in range(4)]
        if trace is not None:
            trace[j] = bytes(S[r][c] for c in range(Nb) for r in range(4))
        if j < R:
            T = [[0] * Nb for _ in range(4)]
            for c in range(Nb):
                for r in range(4):
                    T[r][c] = (
                        gm(2, S[r][c])
                        ^ gm(3, S[(r + 1) % 4][c])
                        ^ S[(r + 2) % 4][c]
                        ^ S[(r + 3) % 4][c]
                    )
            S = T
        S = [[S[r][c] ^ W[Nb * j + c][r] for c in range(Nb)] for r in range(4)]
    return bytes(S[r][c] for c in range(Nb) for r in range(4))
