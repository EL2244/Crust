"""Rows, files and estimates for the toys on the variants of Rime under two counts. Rows at full size are near those of rime_capped_toy.py and rime_levers_basis_toy.py."""
from pathlib import Path

from _capped_variants import *

RHO = hashlib.shake_256(repr(("rho", 0)).encode()).digest(32)      # the matrix of the stored basis
wide = lambda left, x: tuple(np.array(left)/np.sqrt(1 - np.array(x)))
PLAIN = dict(R=FULL, T=9, s1=121000/3, sa=34000/3, sb=16000/3, L=31, Lp=4, Lpp=66, m=28, sig=wide((5.28, 1.75), (.49, .25)), ups=(.49, .25), M=1.236, K=4, ns=2, J=4096, nc=16)
BASIS = dict(R=FULL, T=9, s1=124000/3, sa=40000/3, sb=17000/3, L=24, Lp=4, Lpp=62, m=40, sig=wide((5.19, 1.72), (.533, .334)), ups=(.533, .334), M=1.201, K=3, ns=2, W=range(180), sw=85000/3, mW=12, half=32, nc=16)
LITTLE = dict(R=SMALL, T=2, s1=20, sa=43, sb=12, L=8, Lp=4, Lpp=32, m=4, sig=2, ups=(0, 0), M=8, K=32, ns=32, J=64, P=12, auto=6, nc=400, levels=(1.3, 1.8, 2.6), shares=(.3, .06, 0))
SPEC = {}
ON_BASIS = {"form from the row", "check draws off W", "install again", "Y rises", "rows in the lattice", "determinant above", "determinant below", "outward rounding", "floor", "lowered floor", "columns", "coefficients",
            "least length", "greatest length", "own data", "name formed", "file installed", "file of this key", "purpose of the sampler", "normalisers in the chance", "E over 16", "closed on W", "file in the view",
            "the state keeps the file", "file of the state at Refine", "file of the state at Sign", "scores off W", "bound for the other places", "sets off W", "test reads V_W", "bound on W", "one Omega", "hands the file again",
            "load reads m_rho", "centres hidden", "vectors tested"}
def world(basis):
    """Nets for one toy. They count as met the rules on a basis, or all others with the rule on the form. The two toys together cover each rule of the code."""
    class Met(set):
        def add(m, rule): (rule in ON_BASIS if basis else rule not in ON_BASIS or rule == "form from the row") and set.add(m, rule)
    def make(seed=0, drop=()): n = World(seed, drop); n.met = Met(); return n
    return make
def row(name):
    if name not in ROWS: ROWS[name] = Row(name, **SPEC[name]); ROWS[name].rho = RHO
    return name
def stored(r):
    """The basis of rime_levers_basis_toy.py: 180 places on 300 columns."""
    x, wrap = (np.loadtxt(Path(__file__).resolve().parent/f"_rime_levers_basis_{part}.txt", np.int64) for part in ("x", "wrap")); a = FULL.matrix(RHO).dense[:180, :300]
    return np.arange(300), np.hstack([x, centre(-16*(x % FULL.q @ a.T % FULL.q), FULL.q) + FULL.q*wrap])
def make(W, Y=None, r=None):
    """The file of an honest maker."""
    r = r or W.r; at = ("file", r.name, W.rec["pk"], None if Y is None else Y.tobytes())
    if at not in DATA:
        Y, B = stored(r) if r.R.full else (Y, None); L = Lattice(r, W.A, Y); B = L.reduced() if B is None else B
        DATA[at] = dict(Y=Y, B=B, u0=L.centring(B, -Public(W.net, W.rec, r).less % r.R.q), u=L.vectors(B))
    return deepcopy(DATA[at])
def install(W, file, **more): return [p.install(gid=W.gid, file=file, **more) for p in W.P][0]
def fitted(rows, rhs): return np.linalg.lstsq(np.array(rows, float), np.array(rhs, float), rcond=None)[0]
def like(a, b): return abs(np.corrcoef(a, b)[0, 1]) if np.std(a) and np.std(b) else 0      # how near an estimate lies to a part of the key, up to its sign
def slope(got, short, part=None):
    """The vector s that best explains the responses as c s plus noise, polynomial by polynomial."""
    n = len(got[0][1][4]); C = [cmat(short(x[1][4])).astype(float) for x in got]; z = [x[2] if part is None else part(x) for x in got]; G = sum(c.T @ c for c in C)
    return np.linalg.solve(G, sum(c.T @ y.reshape(-1, n).T for c, y in zip(C, z))).T.ravel()
