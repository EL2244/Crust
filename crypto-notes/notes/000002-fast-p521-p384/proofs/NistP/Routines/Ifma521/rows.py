"""The state of the chain in rows (gen/rows521.go), and the stages of its two units.  Not trusted."""
from lanes import stage
width = lambda k: 48 if k < 4 else 47
most = lambda i: " ".join("0..%d" % (2**60 if i == 5 else [2, 1, 1, 3, 5][i] * (2**width(10 - w) + 2**16)) for w in range(11))
HEAD = ["fmt row 2^143 2^285 2^427 2^48 2^190 2^332 2^474 2^95 2^237 2^379 2^0", "fmt lanes 2^0 2^379 2^237 2^95 2^474 2^332 2^190 2^48 2^427 2^285 2^143"]
LOOSE = "0..8*(2^58+2^16)x8 0..8*(2^57+2^16)"
def row(way, name, i):      # row i of the state; N and U lie in registers
    n = name + "'" * (way == "out")
    if i in (1, 3): v = 3 * (i == 3); return ["%s %s row v%dx4 v%dx4 v%dx3 : %s" % (way, n, v, v + 1, v + 2, most(i)), "%s %s_pad word v%d.3" % (way, n, v + 2)]
    return ["%s %s row [r9+%d]x11 : %s" % (way, n, 128 + 96 * i, most(i if i < 6 else 2)), "%s %s_pad word [r9+%d]" % (way, n, 216 + 96 * i)]
state = lambda way, pads="XNZUVF": [l for i, n in enumerate("XNZUVF") for l in row(way, n, i) if "_pad" not in l or n in pads]
def chain(T, k, more=()):
    rows = ["const rbp %d" % k, "const k1 2", "ptr r9 B0 0", "ptr r14 B1 0"]
    addend = lambda h: " ".join("0..%d" % ((1 + h) * 2**width(j) + 2**15) for j in range(11))
    return stage("one doubling", "double", "Lu_ifma521double_loop", "p521", "stop " + T.upto("Lu_ifma521double_loop", "decl"), *rows, *state("in", "NUF"), *state("out"),
                 "X' N' Z' U' V' F' = call dbl-tangent-uvf-4m3s(X, N, Z, U, V, F)", *more) + \
        stage("a doubling and an addition", "add", "Lu_ifma521add", "p521", *rows, *state("in", "NUF"), "in x lanes [r9+896]x11:16 : " + addend(0), "in n lanes [r9+1072]x11:16 : " + addend(1),
              *state("out"), "X1 N1 Z1 U1 V1 F1 = call dbl-tangent-uvf-4m3s(X, N, Z, U, V, F)", "X' N' Z' U' V' F' = call madd-tangent-7m4s(X1, N1, Z1, x, n / 2)")
