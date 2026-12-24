#!/usr/bin/env python3
"""table.py > odd-63-jacobian.formula: the lines of table384 in gen/times384x.go, with the steps of their proof."""
import re
env, lines, steps, count = {v: v for v in "xyz"}, [], [], {}
def run(text, **ren):
    for l in re.split(r"[;\n]", text):
        to, e = (s.strip() for s in l.split("="))
        e = re.sub(r"[A-Za-z]\w*'?", lambda m: env[ren.get(m[0].replace("'", "_"), m[0])], e)
        to = ren.get(to.replace("'", "_"), to)
        count[to] = count.get(to, 0) + 1
        env[to] = "%sv%d" % (to, count[to])
        lines.append("  %s = %s" % (env[to], re.sub(r"\b(\w+)\*\1\b", r"\1^2", e).replace("*", " ")))
def step(name, of, rep, *args):
    steps.append("    step %s = %s : %s %s" % (name, of, rep, " ".join("(%s)" % re.sub(r"[A-Za-z]\w*", lambda m: env[m[0]], a) for a in args)))
def conjugates(c, q, minus, l, frame):
    for e in (1, -1):
        run("s = u %s v; s = s*l; X = s*s - xc - xq; d = %s; s = 2*s; N = s*d %s nq" % ("+" if (e < 0) != minus else "-", "X - xq" if minus else "xq - X", "-" if e > 0 else "+"),
            u="u%d" % c, v="u%d" % q, xc="c%d" % c, xq="x%d" % q, nq="n%d" % q, X="x%d" % (c + e * q), N="n%d" % (c + e * q), l=l)
        step(new(c + e * q), "%s %s %s" % (old[c], "+" if e > 0 else "-", old[q]), "jacN", "x%d" % (c + e * q), "n%d" % (c + e * q), frame)
point, old = {}, {}
def new(j):
    point[j] = "P%dv%d" % (j, len(steps))
    return point[j]
def moved(j, X, N, frame):
    was = point[j]
    step(new(j), was, "jacN", X, N, frame)

run("""z2 = z*z; z4 = z2*z2; u = 2*y; l = x*x - z4; l = 2*l + l; g = u*u; b = g*x; gg = g*g; X = l*l - 2*b; h = X - b; m = b - X
    s = l*m - gg; h2 = h*h; h3 = h*h2; F = u*h; x1 = b*h2; n1 = gg*h3
    X0 = s*s - 2*x1 - h3; d = X0 - x1; e = d - h3; s2 = 2*s; N0 = s2*d + n1; L = d*e + s*N0""")
step("A", "P", "jacL", "x", "u", "z", "l")
step("B", "A", "jacN", "b", "gg", "z u")
step("C", "2 A", "jacN", "X", "2 s + gg", "z u")
step(new(1), "B", "jacN", "x1", "n1", "z F")
step(new(3), "C + B", "jacL", "X0", "-N0", "z F", "L")
frame = "z F"
for i in range(4):
    run("g = N*N; b = X*g; X' = L*L - 2*b; D = X' - b; " + ["N' = g*g + 2*L*D", "gg = g*g; L2 = 2*L; N' = L2*D + gg"][i % 2] + "; L = L*N' + D*D" * (i < 3),
        X="X%d" % i, N="N%d" % i, X_="X%d" % (i + 1), N_="N%d" % (i + 1), b="b%d" % i, gg="gg%d" % i)
    frame += " N%d" % i
    step(new(6 << i), "2 " + point[3 << i], "jacL" if i < 3 else "jacN", "X%d" % (i + 1), "-" * (i % 2) + "N%d" % (i + 1), frame, *["L"] * (i < 3))
    if i % 2:
        moved(3 << i, "b%d" % i, "gg%d" % i, frame)
run("q = N0*N1; q2 = q*q; q3 = q*q2; e1 = x1*q2; u1 = n1*q3; e3 = X0*q2; u3 = -N0*q3")
moved(1, "e1", "u1", "z F q")
moved(3, "e3", "u3", "z F q")
run("""H1 = b1 - e1; H2 = X2 - e1; H3 = X2 - e3; m = N2*N3; a = H1*H3; v = H2*m; f = a*v; f = 2*f; r = H2*a; r = 2*r
    f2 = f*f; f3 = f*f2; r2 = r*r; r3 = r*r2; F = F*q; F = F*f
    x1 = e1*f2; n1 = u1*f3; x3 = e3*f2; n3 = u3*f3; c6 = b1*f2; c12 = X2*f2; l1 = H3*v; l2 = m*a; l3 = H1*v""")
env.update(u6=env["gg1"], u12=env["N2"])
old.update(point)
moved(1, "x1", "n1", "z F")
moved(3, "x3", "n3", "z F")
conjugates(6, 1, False, "l1", "z F")
conjugates(12, 1, True, "l2", "z F")
conjugates(12, 3, True, "l3", "z F")
for j in range(1, 16, 2):
    env.update({"e%d" % j: env["x%d" % j], "u%d" % j: env["n%d" % j]})
run("e24 = b3*r2; u24 = gg3*r3; e48 = X4*r2; u48 = N4*r3")
moved(24, "e24", "u24", "z F")
moved(48, "e48", "-u48", "z F")
pairs = [(c, q) for c in (24, 48) for q in range(1, c // 3, 2)]
last = len(pairs) - 1
for i, (c, q) in enumerate(pairs):
    run("d%d = e%d - e%d" % (i, c, q))
    if i:
        run("a%d = a%d*d%d" % (i, i - 1, i))
    env["a0"] = env["d0"]
env["b%d" % last] = env["d%d" % last]
run("f = 2*a%d; f2 = f*f; f3 = f*f2; F = F*f; F = F*z; c24 = e24*f2; c48 = e48*f2" % last)
old.update(point)
for q in range(1, 16, 2):
    run("x%d = e%d*f2; n%d = u%d*f3" % (q, q, q, q))
    moved(q, "x%d" % q, "n%d" % q, "F")
for i in range(last, -1, -1):
    l = {0: "b1", last: "a%d" % (last - 1)}.get(i, "l")
    if l == "l":
        run("l = a%d*b%d; b%d = b%d*d%d" % (i - 1, i + 1, i, i + 1, i))
    conjugates(*pairs[i], pairs[i][0] == 48, l, "F")
odd = range(1, 64, 2)
print("""formula odd-63-jacobian
title   The odd multiples 1 to 63 at one common scale, from a point in Jacobian coordinates
note    From -3 P come 6 P, -12 P, 24 P and -48 P by doubling, the others in two levels of sums over one denominator each.
status  in the code: small; routine times384x.go
generator gen_common.py
curve   a = -3
cost    160M + 57S
in P : jac x y z
program x y z -> %s %s""" % (" ".join("%s %s" % (env["x%d" % j], env["n%d" % j]) for j in odd), env["F"]))
print("\n".join(lines) + "\nend")
for j in odd:
    print("out %sP : jacN %s %s %s" % ("%d " % j * (j > 1), env["x%d" % j], env["n%d" % j], env["F"]))
print("unless " + " | ".join("%d P = O" % j for j in [48] + list(range(5, 64, 2))))
print("case exceptional -> %s = 0\nproof\n  frames\n%s\nend" % (env["F"], "\n".join(steps)))
