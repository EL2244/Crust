"""Parameters of the three ML-DSA sets (FIPS 204, Table 1) and derived constants."""
q = 8380417
SETS = {44: dict(k=4, l=4, eta=2, tau=39, g1=2**17, g2=(q - 1) // 88, omega=80, lam=128),
        65: dict(k=6, l=5, eta=4, tau=49, g1=2**19, g2=(q - 1) // 32, omega=55, lam=192),
        87: dict(k=8, l=7, eta=2, tau=60, g1=2**19, g2=(q - 1) // 32, omega=75, lam=256)}
class P:
    def __init__(s, name):
        s.name = name; s.__dict__.update(SETS[name]); s.beta = s.tau * s.eta
        s.B = s.g2 - s.beta - 1; s.W = 2 * s.B + 1; s.n = 256 * s.k
        s.over = s.tau * 4096 >= s.g2                       # the test on c t0 can fire
        s.nmax = min(s.tau * 4096, s.g2 - 1) - s.beta       # most hinted values of one coefficient
        s.Lmax = 65536 // s.l                               # attempts before the counter of ExpandMask repeats
        assert s.B + s.tau * 4096 < q // 2
