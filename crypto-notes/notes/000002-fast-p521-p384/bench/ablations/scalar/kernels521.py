"""Kernels for P-521.  The first factor of a product gives the matrix, which products of one block share.  Doublings and additions may negate the point."""
from kernels import kernel as register, RCB_DBL, RCB_MADD, RCB_ADD
FORM = {}                                               # how the state stands for a point, and the power of two of a round: for test_formulas.py
def kernel(name, form, doublings, state, rows, rounds, check=None, **kw): FORM["p521-" + name] = form, doublings; register("p521-" + name, state, check or state, rows, rounds, **kw)
both = lambda xs, ys: [x + "; " + y for x in (xs if isinstance(xs, list) else [xs]) for y in (ys if isinstance(ys, list) else [ys])]

for n, body in (("product", "a ? a*b; c ? c*d"), ("product-chain", "a ? a*b"), ("square", "a ? a**2; c ? c**2"), ("square-chain", "a ? a**2"), ("two-products", "a ? a*b + c*d; c ? c*b + e*d"),
                ("shared-matrix", "a ? b*a; c ? b*c")):
    register("p521-" + n, "a c b d e f", "a c", "", 24, body=body)

# U = 2Y, g = U^2, L = 3 X^2 + a Z^4.  In the form "ahead" the stored Z has been multiplied by U already.
REST = "v ? X*g; X ? L**2 - 2*v; D ? X - v; U ? 2*L*D + g**2"
HAND = "L ? D**2 + L*U; g ? U**2; Z ? Z*U"
TEXTBOOK = "d ? Z**2; L ? 3*(X - d)*(X + d); g ? U**2; Z ? Z*U; " + REST
SQUARE_Z = ["d ? Z**2; g ? Y**2; v ? X*g; L ? 3*(X - d)*(X + d); Z ? (Y + Z)**2 - g - d; X ? L**2 - 8*v; Y ? L*(X - 4*v) + 8*g**2",
            "d ? Z**2; g ? Y**2; v ? 4*X*g; L ? 3*(X - d)*(X + d); Z ? (Y + Z)**2 - g - d; X ? L**2 - 2*v; k ? g**2; Y ? L*(X - v) + 8*k"]
MODIFIED = ["L ? 3*X**2 + w; g ? U**2; Z ? Z*U; " + REST.replace("U ? 2*L*D + g**2", "k ? g**2; U ? 2*L*D + k"), "s ? X**2; L ? 3*s + w; g ? U**2; Z ? Z*U; " + REST.replace("U ? 2*L*D + g**2", "k ? g**2; U ? 2*L*D + k")]
MODIFIED_3M5S = "s ? X**2; g ? Y**2; Z ? 2*Z*Y; k ? 4*g**2; v ? (X + 2*g)**2 - s - k; L ? 3*s + w; X ? L**2 - 2*v; Y ? L*(X - v) + 2*k"
SCALED = "L ? 3*(X - V)*(X + V); g ? U**2; Z ? Z*U; V ? g*V; " + REST.replace("X*g", "g*X")
SEVEN = [f"v ? X*g; A {a} L**2; X ? A - 2*v; D ? {d}; E {e} D**2; t ? D - L; U ? (g + t)*(g - t) + A + E" for a, d in (("?", "X - v"), (":", "X - v")) for e in "?:"]
SEVEN_HAND = "L ? L*U + E; g ? U**2"
SECOND = [f"v ? X*g; X ? L**2 - 2*v; D ? X - v; m {m} L*D; U ? g**2 + 2*m" for m in "?:"]
SECOND_HAND = "g ? U**2; L ? (D + U)*(D - U + L) - m + g"
CUT = [f"D ? A - 3*B; E {e} D**2; t ? D - L; U ? (g + t)*(g - t) + A + E; Z ? Z*U; L ? L*U + E; g ? U**2; B ? g*(A - 2*B); A ? L**2" for e in "?:"]
def pair(step, hand):                                   # two doublings, the denominator by a square
    one = step + "; " + hand
    return "M ~ U; f ~ g; " + one + "; W ? (M + U)**2 - f - g; W ~ half(W); Z ? W*Z; " + one
# slope state: n = -L/2, m = n^2, k = y^2; three scales of y and u
STEP = {"a": "s ? u**2; t ? u + n; {y} ? 2*(t + 2*{k})*(2*{k} - t) + 2*m + 2*s; {h} ? {y}**2; n ? ({y} + n)**2 - 2*s - m - {h}; t ? m + u; m ? n**2; u ? 2*m - 8*{h}*t",
        "b": "s ? u**2; t ? u + n; {y} ? (8*{k} + t)*(8*{k} - t) + m + s; {h} ? {y}**2; n ? (n + 2*{y})**2 - 2*s - m - 4*{h}; t ? m + u; m ? n**2; j ~ 8*{h}; u ? 2*m - 4*j*t",
        "c": "s ? u**2; t ? n + 2*u; {y} ? (8*{k} + t)*(8*{k} - t) + m + 4*s; {h} ? {y}**2; n ? (n + 2*{y})**2 - 8*s - m - 4*{h}; t ? m + 2*u; m ? n**2; j ~ 8*{h}; u ? m - 2*j*t"}
ZONE, ZTWO = dict(a="Z ? 2*Z*q", b="Z ? 4*Z*q", c="Z ? 4*Z*q"), dict(a="Z ? 2*Z*W", b="Z ? 8*Z*W", c="Z ? 8*Z*W")
LAST = dict(a="X ? 4*m + 4*u; Y ? 8*{k}**2 - 4*u*n", b="X ? 4*m + 4*u; j ~ 8*{k}; Y ? j**2 - 2*u*n; Y ? 2*Y", c="X ? 4*m + 8*u; j ~ 8*{k}; Y ? j**2 - 4*u*n; Y ? 2*Y")      # X is three times the x-coordinate
single = lambda s: ZONE[s] + "; " + STEP[s].format(y="q", h="h", k="k") + "; k ~ h"
first = lambda s: STEP[s].format(y="p", h="h", k="k") + "; W ? (q + p)**2 - k - h; " + ZTWO[s]
TRIPLED = """zz ? Z**2; H ? zz*x3 - X; zzz ? zz*Z; Y ? 9*Y; r ? zzz*y9 - Y; hh ? H**2; Z ? (H + Z)**2 - zz - hh; Z ? 3*Z; K ? 3*hh; J ? K*H; V ? K*X; E ? r**2 - J - 3*V; X ? E + V; """
ENTER = dict(b="q ? 4*e; k ? q**2; {L}; m ? n**2; j ~ 8*k; u ? 2*m - 12*j*X", c="q ? 4*e; k ? q**2; {L}; m ? n**2; j ~ 8*k; u ? m - 6*j*X")
def to_slope(s): return [TRIPLED + "d ? E*(r - J); e ? J*(Y + E) + d; " + ENTER[s].format(L=L) for L in ("n ? 8*(2*e - E)*(E + 2*e - r) - 8*d - 2*k", "n ? (2*e - E)*(E + 2*e - r) - d; n ? 8*n - 2*k")]
def to_slope_13(s): return [TRIPLED + "e ? r*E + Y*J; " + ENTER[s].format(L=L) for L in ("t ? J - E; i ~ 2*r; n ? 8*E*t - 8*i*e", "t ? J - E; n ? E*t - 2*r*e; n ? 8*n")]

CHORD = [f"zz ? Z**2; h ? zz*x - X; zzz ? zz*Z; r ? zzz*u - U; hh ? h**2; {z}; I ~ 4*hh; J ? I*h; v ? I*X; E ? r**2 - 3*v - J; X ? E + v" for z in ("Z ? (Z + h)**2 - zz - hh", "Z ? 2*Z*h")]
PLAIN = both(CHORD, "U ? 2*r*E + 2*U*J")
WITH_L = both(PLAIN, "L ? E*(E - J) + r*U; g ? U**2")
WITH_L_11 = both(CHORD, [f"d {w} E*(r - J); U ? 2*J*(U + E) + 2*d; g ? U**2; L ? (E - U)*(E + U - r) + d + g" for w in "?:"])
CHORD_Y = ["zz ? Z**2; h ? zz*x - X; zzz ? zz*Z; r ? zzz*y - Y; hh ? h**2; Z ? Z*h; J ? hh*h; v ? hh*X; X ? r**2 - 2*v - J; Y ? r*(X - v) + Y*J",
           "zz ? Z**2; h ? zz*x - X; zzz ? zz*Z; r ? zzz*y - Y; r ? 2*r; hh ? h**2; Z ? (Z + h)**2 - zz - hh; I ~ 4*hh; J ? I*h; v ? I*X; X ? r**2 - 2*v - J; Y ? r*(X - v) + 2*Y*J"]
AHEAD = "Z ? Z*U"
kernel("dbl-tangent", "ahead", 1, "X U Z L g", "", 8, body=REST + "; " + HAND)
kernel("dbl-textbook", "n", 1, "X U Z", "", 8, body=TEXTBOOK)
kernel("dbl-textbook-3m5s", "y", 1, "X Y Z", "", 8, body=SQUARE_Z)
kernel("dbl-modified", "n", 1, "X U Z w", "", 8, body=both(MODIFIED, "w ? w*k"))
kernel("dbl-modified-3m5s", "y", 1, "X Y Z w", "", 8, body=MODIFIED_3M5S + "; w ? 4*w*k")
kernel("dbl-scaled", "n", 1, "X U Z V", "", 8, body=SCALED)
kernel("dbl-seven", "ahead", 1, "X U Z L g", "", 8, body=both(SEVEN, SEVEN_HAND + "; " + AHEAD))
kernel("dbl-cut", "cut", 1, "A B U Z L g", "", 8, body=CUT)
kernel("dbl-second", "ahead", 1, "X U Z L g", "", 8, body=both(both(SECOND, SECOND_HAND), AHEAD))
kernel("dbl-seven-pair", "n", 2, "X U Z L g", "", 4, body=[pair(t, SEVEN_HAND) for t in SEVEN])
kernel("dbl-second-pair", "n", 2, "X U Z L g", "", 4, body=[pair(t, SECOND_HAND) for t in SECOND])
for s in "abc":
    kernel("dbl-slope-" + s, s, 1, "n m u k q Z", "", 8, body=single(s))
    kernel("dbl-pair-" + s, s, 2, "n m u k q Z", "", 4, body=first(s) + "; " + STEP[s].format(y="q", h="k", k="h"))
for s in "bc":
    for name, add in (("", to_slope(s)), ("-13", to_slope_13(s))):
        kernel(f"window-slope-{s}{name}", s, 6, "n m u k q Z", "x3 y9", 2, repeat=5, body=single(s), add=both(ZONE[s] + "; " + LAST[s].format(k="k"), add))
        kernel(f"window-pair-{s}{name}", s, 6, "n m u k q Z", "x3 y9", 2, repeat=2, body=first(s) + "; " + STEP[s].format(y="q", h="k", k="h"), add=both(first(s) + "; " + LAST[s].format(k="h"), add))
for name, add in (("", WITH_L), ("-11", WITH_L_11)):
    add = both(add, AHEAD)
    kernel("window-tangent" + name, "ahead", 6, "X U Z L g D", "x u", 2, check="X U Z L g", head=HAND, body=REST, add=add)
    kernel("window-tangent-whole" + name, "ahead", 6, "X U Z L g", "x u", 2, repeat=5, body=REST + "; " + HAND, add=both(REST, add))
    for i, w in ((0, ""), (1, "E")):
        kernel(f"window-seven{'-wide' * i}{name}", "ahead", 6, "X U Z L g" + " E" * (1 - i), "x u", 2, check="X U Z L g", wide=w, head=SEVEN_HAND + "; " + AHEAD, body=SEVEN[i::2], add=[t.replace("E", "F") for t in add])
        kernel(f"window-second{'-wide' * i}{name}", "ahead", 6, "X U Z L g D" + " m" * (1 - i), "x u", 2, check="X U Z L g", wide=w and "m", head=SECOND_HAND + "; " + AHEAD, body=SECOND[i], add=add)
    kernel("window-seven-whole" + name, "ahead", 6, "X U Z L g", "x u", 2, repeat=5, body=both(SEVEN, SEVEN_HAND + "; " + AHEAD), add=both(REST, add))
    kernel("window-second-whole" + name, "ahead", 6, "X U Z L g", "x u", 2, repeat=5, body=both(both(SECOND, SECOND_HAND), AHEAD), add=both(REST, add))
kernel("window-textbook", "n", 6, "X U Z", "x u", 2, body=TEXTBOOK, add=PLAIN)
kernel("window-textbook-3m5s", "y", 6, "X Y Z", "x y", 2, body=SQUARE_Z, add=CHORD_Y)
kernel("window-scaled", "n", 6, "X U Z V", "x u", 2, body=SCALED, add=both(PLAIN, "V ? I*V"))
kernel("window-modified", "n", 6, "X U Z w a k", "x u", 2, check="X U Z w", head="w ? w*k", body=MODIFIED, add=both(PLAIN, "zz ? Z**2; zz ? zz**2; w ? zz*a"))
kernel("window-modified-3m5s", "y", 6, "X Y Z w a k", "x y", 2, check="X Y Z w", head="w ? 4*w*k", body=MODIFIED_3M5S, add=both(CHORD_Y, "zz ? Z**2; zz ? zz**2; w ? zz*a"))
kernel("dbl-complete", "hom", 1, "X Y Z b", "", 5, check="X Y Z", body=RCB_DBL)
for w in (4, 5, 6):
    kernel(f"window{w}-complete-mixed", "hom", w, "X Y Z b", "x y", 2 - w // 6, check="X Y Z", repeat=w, body=RCB_DBL, add=RCB_MADD)
    kernel(f"window{w}-complete", "hom", w, "X Y Z b", "x y z", 2 - w // 6, check="X Y Z", repeat=w, body=RCB_DBL, add=RCB_ADD)
kernel("run-jacobian", "y", 0, "X Y Z", "x y", 6, body=CHORD_Y)
kernel("run-xyzz", "xyzz", 0, "X Y A B", "x y", 6, body="h ? A*x - X; r ? B*y - Y; hh ? h**2; J ? hh*h; v ? hh*X; A ? hh*A; X ? r**2 - 2*v - J; Y ? r*(v - X) - J*Y; B ? J*B")
kernel("run-nine", "nine", 0, "X H A B l", "x y", 6, body="u ? A*x; r ? B*(y + l) - H; h ? u - X; hh ? h**2; J ? hh*h; v ? hh*u; A ? hh*A; X ? r**2 - 2*v + J; H ? r*(v - X); B ? B*J; l ~ y")
kernel("run-nine-open", "open", 0, "X r q A B l", "x y", 6, body="r ? B*(y + l) + r*q; h ? A*x - X; hh ? h**2; J ? hh*h; v ? hh*X; A ? hh*A; X ? r**2 - J - 2*v; q ? X - v - J; B ? B*J; l ~ y")
kernel("run-complete", "hom", 0, "X Y Z b", "x y", 5, check="X Y Z", body=RCB_MADD)
