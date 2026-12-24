"""The bounds of lean/Sylvanite/Proof/Math/Live/Lift*.lean, in exact arithmetic."""
from fractions import Fraction as Fr
def lift_tail(J, tau, F, b):
    "Live.liftTail: tau lifts for d = 256 have squared norm above F with at most this probability"
    e = Fr(tau, 1000); slack = 64*J["wide_words"]-int(J["field"]["p"]).bit_length()-3
    return (tau*J["field"]["lift_var"]+e*e+2*b*e+b*b)/(F+1-tau*mean(J)+b)**2+Fr(tau, 2**slack)
def mean(J): return Fr(64*J["field"]["rings"]["256"]["l2sq"], 3)
def best(J, tau, F): return min((lift_tail(J, tau, F, b), b) for b in range(400)) if tau*mean(J) < F+1 else (Fr(1), None)
def worst(s, F): return s["t_s1sq"][0]*s["d"] < 2**22*(F+1)
def group2(J, s):
    "(bound on the failure of group 2's test, knob); the knob is None where the worst case decides"
    F = s["pk"]["groups"][2]["f2"]
    if s["d"] == 256: f, b = best(J, s["tau"], F); return min(f, Fr(1)), b
    return (Fr(0) if worst(s, F//s["tau"]) else Fr(1)), None
def tag(J, s):
    "(e, knob): the tag hash fails with probability at most 2^-e"
    never = 64*J["digest_words"]
    if s["tau"] == 1: return never, None
    if s["d"] != 256: return (never if worst(s, min(s["fh_sq"], s["pk"]["groups"][2]["f2"]//2)) and s["pk"]["groups"][2]["f2"]//2 <= s["fh_sq"] else 0), None
    f, b = best(J, 1, s["fh_sq"]); x = f**64
    return (0, None) if f >= 1 else ((x.denominator//x.numerator).bit_length()-1, b)
