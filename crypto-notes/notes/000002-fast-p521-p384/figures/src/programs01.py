# programs01.py: the two textbook doublings of chapter 1, written in rounds and checked numerically.
import random
p = 2**127 - 1
inv = lambda v: pow(v, p - 2, p)
# a round is a list of (label, name, left factor, right factor); the sums that follow it are (name, function)
EDWARDS = [
    ([("X^2", "a", "X", "X"), ("Y^2", "b", "Y", "Y"), ("Z^2", "c", "Z", "Z"), ("(X+Y)^2", "s", "X+Y", "X+Y")],
     [("E", "s-a-b"), ("G", "a+b"), ("F", "2*c-a-b"), ("H", "b-a")]),
    ([("X′", "X1", "E", "F"), ("Y′", "Y1", "G", "H"), ("Z′", "Z1", "F", "G"), ("T′", "T1", "E", "H")], []),
]
JACOBIAN = [   # state X, Y, Z, d = Z^2, m = 3(X - d)(X + d)
    ([("Y^2", "g", "Y", "Y"), ("m^2", "A", "m", "m"), ("(Y+Z)^2", "s", "Y+Z", "Y+Z")], [("Z1", "s-g-d")]),
    ([("g^2", "gg", "g", "g"), ("Xg", "be", "X", "g"), ("Z′^2", "d1", "Z1", "Z1")], [("X1", "A-8*be")]),
    ([("mD", "u", "m", "4*be-X1"), ("m′", "m0", "X1-d1", "X1+d1")], [("Y1", "u-8*gg"), ("m1", "3*m0")]),
]
def run(prog, env):
    env = dict(env)
    for prods, sums in prog:
        before = dict(env)                      # multiplications of one round read only what existed before it
        for _, n, l, r in prods: env[n] = eval(l, {}, before) * eval(r, {}, before) % p
        for n, e in sums: env[n] = eval(e, {}, env) % p
    return env
def check():
    R = lambda: random.randrange(2, p)
    for _ in range(20):
        x, y, Z = R(), R(), R()
        k = (x*x + y*y - 1) % p                 # d x^2 y^2 for the Edwards curve through (x, y)
        e = run(EDWARDS, dict(X=x*Z % p, Y=y*Z % p, Z=Z))
        assert e["X1"] == 2*x*y*inv(1+k)*e["Z1"] % p and e["Y1"] == (y*y-x*x)*inv(1-k)*e["Z1"] % p
        assert e["X1"]*e["Y1"] % p == e["T1"]*e["Z1"] % p
        lam = (3*x*x - 3)*inv(2*y) % p; x2 = (lam*lam - 2*x) % p; y2 = (lam*(x - x2) - y) % p
        X, Y = x*Z*Z % p, y*Z**3 % p
        j = run(JACOBIAN, dict(X=X, Y=Y, Z=Z, d=Z*Z % p, m=3*(X-Z*Z)*(X+Z*Z) % p))
        assert j["X1"] == x2*j["Z1"]**2 % p and j["Y1"] == y2*j["Z1"]**3 % p
        assert j["d1"] == j["Z1"]**2 % p and j["m1"] == 3*(j["X1"]**2 - j["Z1"]**4) % p
    assert [len(r[0]) for r in EDWARDS] == [4, 4] and [len(r[0]) for r in JACOBIAN] == [3, 3, 2]
check()
