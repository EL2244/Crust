"""The room of a carry on the lasting engine key (proofs/engine-carries.md): the bound of Lemma 1 in the main form, and the chance of a false Decode in the late form."""
from math import erfc
import mpmath as mp
import numpy as np
import _lasting_pool as LP
from lasting_pool_rows import weights, width

TOP = 155                                                      # the largest value of one table draw
top = lambda ch: TOP * (sum(weights(ch[0])) + ch[1])


def room(form, t):
    """T sp / Q at the hard sizes of all masks and phases."""
    r = LP.ROWS[form]
    ph = top(r["nz"]) + 2 ** (r["t"] - 1)
    return t * (t * top(r["pm"]) + (t * t + t) * r["deg"] * ph**2) / mp.mpf(r["Q"])


def irwin(t, k=1024):
    """The density of a sum of t uniform values on [0, 1), at the midpoints of steps of 1/k."""
    y = (np.arange(t * k) + 0.5) / k
    f = (y < 1) * 1.0
    for u in range(2, t + 1):
        f = (y * f + np.maximum(u - y, 0) * np.concatenate([np.zeros(k), f[:-k]])) / (u - 1)
    return y, f


def spread(form, t, wider=1):
    """The deviation of x = T sp / Q: masks, and cross terms of phases of different parties."""
    r = LP.ROWS[form]
    v = width(r["nz"]) ** 2 + mp.mpf(4) ** r["t"] / 12
    return wider * t * mp.sqrt(t * width(r["pm"]) ** 2 + 2 * t * (t - 1) * r["deg"] * v**2) / r["Q"]


def errs(form, t, slots=16384, wider=1):
    """Decode errs where the dropped rests sum to 1/2 + x + j with j outside 0 .. T - 1. Pads make the rests uniform but for their sum modulo 1; x is taken as normal."""
    s, (y, f) = float(spread(form, t, wider)), irwin(t)
    one = sum(float(f.dot(np.exp(-(y + 0.5 + m) ** 2 / (2 * s * s)))) for m in range(int(40 * s) + 2)) / (1024 * s * np.sqrt(2 * np.pi))
    return 2 * slots * one


def printed(form, t, slots=16384):
    """The same chance for the printed Decode, with the further bit at two and four signers: t roundings to bt bits, and the same normal term."""
    s, h, (y, f) = float(spread(form, t)) / t, LP.P / 2 ** (LP.bt(t) + (t in (2, 4))), irwin(t)
    return slots * float(f.dot([erfc((0.5 - h * (v - t / 2)) / (s * np.sqrt(2))) for v in y])) / 1024


def played(form, t, wider, runs=400000):
    """The share of false carries in random trials, with uniform terms whose sum is fixed modulo Q."""
    g = np.random.default_rng(1)
    x, u = g.normal(0, float(spread(form, t, wider)), runs), g.random((runs, t)) * t
    u[:, -1] = (0.5 + x - u[:, :-1].sum(1)) % t
    return np.mean(np.ceil(np.floor(u).sum(1) / t) != np.rint((u.sum(1) - 0.5 - x) / t))


def checks():
    out = [("lasting key, main form, 32 signers: T sp/Q within 2^%.2f, under 1/4" % mp.log(room("final", 32), 2), room("final", 32) < 0.25)]
    for form in ("late 256", "late 1024"):
        out.append(("lasting key, %s: the premise of Lemma 1 fails, as T sp/Q has the deviation %.2f at 17 signers and %.2f at 32" % (form, spread(form, 17), spread(form, 32)), spread(form, 17) > 0.25))
        worst = max((errs(form, t), t) for t in range(2, 33))
        out.append(("lasting key, %s: Decode errs on 16,384 slots with %s at 17 signers (printed Decode %s) and %s at most, at %d" % (form, "%.1e" % errs(form, 17), "%.1e" % printed(form, 17), "%.1e" % worst[0], worst[1]), worst[0] < 2e-5))
        more = sum(errs(form, t) > printed(form, t) for t in range(2, 33))
        out.append(("lasting key, %s, Decode with carries; printed Decode: %.1e; %.1e at 8 signers and %.1e; %.1e at 25; the one with carries errs more often at %d of 31 sizes, and the worst case of the printed one is %.1e"
                    % (form, errs(form, 8), printed(form, 8), errs(form, 25), printed(form, 25), more, max(printed(form, t) for t in range(2, 33))), worst[0] < max(printed(form, t) for t in range(2, 33))))
    out.append(("control: the masses of the rests sum to 1 on each class modulo 1", np.allclose(irwin(17)[1].reshape(17, -1).sum(0), 1)))
    a, b = errs("late 256", 17, 1, 4), played("late 256", 17, 4)
    out.append(("control: at masks four times as wide a coefficient errs with %.4f by the count and %.4f in trials" % (a, b), abs(a / b - 1) < 0.1))
    out.append(("control: masks twice as wide end most sessions at 32 signers", errs("late 1024", 32, wider=2) > 0.5))
    return out


if __name__ == "__main__":
    for name, ok in checks():
        print("ok  " if ok else "FAIL", name)
