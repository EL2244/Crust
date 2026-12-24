"""The relation of _lasting_samples_relation.py and the plays of lasting_samples_relation.py at the numbers of Lemma C3: a direction of 13 bits, a rotation of 15, a split by 64 and denominators up to 7."""
import os
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))


def changed(name, new, pairs, upto=None):
    text = open(os.path.join(HERE, name + ".py")).read()
    text = text[:text.index(upto)] if upto else text
    for a, b in pairs:
        assert a in text, a
        text = text.replace(a, b)
    module = sys.modules[new] = types.ModuleType(new)
    module.__file__ = os.path.join(HERE, new + ".py")
    exec(text, vars(module))
    return module


core = changed("_lasting_samples_relation", "_finer_core", [
    ("= 59, 32, 14, 2, 1.1, 9, 7651", "= 66, 32, 14, 2, 1.1, 7, 10436\nNORM, NB = 8197, 20000"),
    ("ea=(plain(8), -2 ** 15, None), nb=(plain(8), -2 ** 15, None), n0=(plain(10), -2 ** 19, None)", "ea=(plain(9), -2 ** 17, None), nb=(plain(7) + [7872], -NB, None), n0=(plain(12), -2 ** 23, None)"),
    ('val("na") * 2 ** 16', 'val("na") * 2 ** 17'), ('val("nb") * 2 ** 20 - val("n0") + val("ea") * 16', 'val("nb") * 2 ** 23 - val("n0") + val("ea") * 64'),
    ("np.rint(4096 * a", "np.rint(8192 * a"), ("* 2 ** 13 + rng", "* 2 ** 15 + rng"), ("rng.integers(0, 16, o.shape)) // 16", "rng.integers(0, 64, o.shape)) // 64"), ("o - 16 * o1", "o - 64 * o1"),
    ("(first + 2 ** 15) >> 16", "(first + 2 ** 16) >> 17"), ("(16 * first + second + 2 ** 19) >> 20", "(64 * first + second + 2 ** 22) >> 23"),
    ("first - (na << 16)", "first - (na << 17)"), ("16 * first + second - (n1 << 20)", "64 * first + second - (n1 << 23)")])
plays = changed("lasting_samples_relation", "_finer_plays", [
    ("from _lasting_samples_relation import *", "from _finer_core import *"), ('9 * st["kappa"] + rng.integers(-4, 5, 128)', '7 * st["kappa"] + rng.integers(-3, 4, 128)'),
    ("% 81 == 0", "% 49 == 0"), ("<= 81 * b * b", "<= 49 * b * b"), ("9 * math.isqrt(b * b - int((u * u).sum()) // 81)", "7 * math.isqrt(b * b - int((u * u).sum()) // 49)"), ("pow(P, -1, 81)", "pow(P, -1, 49)"),
    ("v % 81", "v % 49"), ('9 * (st["a"] * 4090 // 4096) + rng.integers(-4, 5, (4000, 257))', '7 * (st["a"] * 8180 // 8192) + rng.integers(-3, 4, (4000, 257))'), ("+ 40) % 81 - 40", "+ 24) % 49 - 24"),
    ("% 3 > 0", "% 7 > 0"), ("81 * (b * b // r.fmt.tau)", "49 * (b * b // r.fmt.tau)"), ("if (rest - t * t) % 3)", "if (rest - t * t) % 7)"), ("31, 9)", "31, 7)"), ("d=9, granted", "d=7, granted"),
    ("81 * NORM ** 2", "49 * NORM ** 2"), ("63, 9)", "63, 7)"), ("10 ** 6 << 16", "10 ** 6 << 17"), ("4094 * a", "8190 * a"), ("NA * 2.0 ** 16", "NA * 2.0 ** 17"), ("2.0 ** 34.9", "2.0 ** 37.2"),
    ("n_1 less one; eleven digits on n_0", "n_1 less two; 13 digits on n_0"), ("lambda t: t - 1))), lambda st: (wide(st, \"n0\", 11)", "lambda t: t - 2))), lambda st: (wide(st, \"n0\", 13)"),
    ("ninths", "sevenths"), ("P / 81", "P / 49"), ("4,200", "8,400")], upto='if __name__ == "__main__":')
