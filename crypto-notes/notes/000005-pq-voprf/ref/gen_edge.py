"""Writes vectors/edge.json and its files in bin/. Usage: python3 gen_edge.py [--check]."""
import sys
from edge_key import *


class Words(Stream):
    def __init__(self, words):
        self.w = list(words)

    def bytes(self, n):
        out, self.w = self.w[:n // 8], self.w[n // 8:]
        assert 8 * len(out) == n
        return b"".join(map(le64, out))


def given_words():
    """Functions on given stream words."""
    v, ones = {}, 2**64 - 1
    v["Shuffle"] = [{"words": hexw(w), "in": list(range(len(w))), "out": samplers.Shuffle(Words(w), range(len(w)))}
                    for w in ([0] * 9, [ones] * 9, [ones, 2**63 - 1, ones // 3, 2**62, ones // 5 + 1], [0, 2**63, ones // 3 + 1, 2**62 - 1, ones // 5])]
    v["Gauss"], v["Coset"] = [], []
    for name in params.NAMES:
        P = params.load(name)
        for lad in ("lad_r", "lad_w", "lad_y1", "lad_y2", "lad_beta", "lad_g"):
            steps = getattr(P.key if lad == "lad_g" else P, lad)
            for sign in (0, 1):  # every pool entry is 255 and every sample asks for one
                w = [ones] * 32 + [ones - (1 - sign) * (2**32 + 1)] * ((3 * (len(steps) + 1) + 1) // 2)
                v["Gauss"].append({"suite": name, "ladder": lad, "n": 3, "pool_word": hexw(w[:1]), "later_words": hexw(w[32:33]),
                                   "out": [str(x) for x in samplers.Gauss(steps, Words(w), 3)]})
        kb, La = P.kappa_beta, len(P.lad_beta) + 1
        for X in (2**(kb - 1), -2**(kb - 1), 0):  # X - top - up + 2^(kb-1) on both sides of a multiple of 2^kb
            c = [5 << (64 - kb)] * 2 + [2**(128 - kb) - 1] * 2 + [2**127 - 1, 2**127, 2**128 - 1, 0]
            w = gauss_words(P.lad_beta, [X] * len(c)) + [5, 4, ones, ones - 1, 0, 0, 0, 0]
            v["Coset"].append({"suite": name, "X": str(X), "words": hexw(w), "c": ["%032x" % u for u in c],
                               "out": [int(u) for u in samplers.Coset(P.lad_beta, kb, c, Words(w))]})
    return v


_todo = None


def _one(i):
    try:
        return check(*_todo[i])
    except Exception as ex:
        return "%s %s %s: %r" % (*(_todo[i][0][k] for k in ("suite", "op", "name")), ex)


def check(c, want, lenient):
    got = run(c)
    what, restarts = got, got.pop("all", got.get("restarts"))
    for k, x in want.items():
        if k == "first":
            x = [x] if isinstance(x, str) else x or []
            assert restarts[:len(x)] == x and (x or not restarts), what
        elif k == "len":
            assert got.get("request", got.get("pk"))["len"] == x, what
        else:
            assert got.get(k) == x, what
    if lenient:
        with lenient():
            assert not {"error", "finalize_error"} & set(run(c)), what
        got["only_failure"] = True
    return {**c, "expect": got}


def build(files):
    """files holds SUITE.json, or it is read from the directory."""
    global _todo
    _todo = []
    for name in params.NAMES:
        raw = files.get(name + ".json") or open(os.path.join(DIR, name + ".json"), "rb").read()
        c = Cases(Base(name, json.loads(raw)))
        BASE[name] = c.B
        for f in [inputs, bounds, blinds, challenges, key_bounds, loads, responses, cheats] + [tags] * (c.B.P.tau == 2) + [key_challenges] * (name == "V192"):
            f(c)
        _todo += c
    cases = core.pool_map(_one, range(len(_todo)))
    bad = [c for c in cases if isinstance(c, str)]
    assert not bad, "\n".join(bad)
    lines = lambda l: "[\n" + ",\n".join(" " + json.dumps(x) for x in l) + "]"
    words = ",\n".join(json.dumps(k) + ": " + lines(x) for k, x in given_words().items())
    files["edge.json"] = ('{"given_words": {\n%s},\n"cases": %s}\n' % (words, lines(cases))).encode()
    files.update(FILES)


if __name__ == "__main__":
    out = {}
    build(out)
    for f, d in out.items():
        if "--check" in sys.argv:
            assert open(os.path.join(DIR, f), "rb").read() == d, f
        else:
            open(os.path.join(DIR, f), "wb").write(d)
