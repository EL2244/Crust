#!/usr/bin/env python3
"""aim.py CPUS SUFFIX...: the pointer probe (aim.c, ctgo -aim) over links and strides; prints the rows of results/aim-*.csv.

SUFFIX as in narrow.sh (gcc:selected, go:ifma, control).  Needs 'make aim' or 'make go-links'.  LINKS (0): the links, such as 0-63;
STRIDES (0): strides of the training, 0 for none; SWEEP: aim -w with this range, such as 0-100000 (untrained, not for go:); TIMES (1): processes a link; OVER: another share than those below; SWITCH: none, SSBD or hook; OPS; CALLS (1000 without training, 16 with it, 4 in a sweep); BUILD.
A run is one form of the secret in one link, after training at one group of offsets or, in a sweep, at all places of the stack.  Its share is that of the calls after which the line hit most often was in the
cache.  A row has the runs, those with a share over 1% (25% after training and in a sweep), the largest share with its form, link and offset, the largest for random secrets and,
without training, the runs with a share over 20% or, in a sweep, the processes with a run followed."""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from queue import Queue
import comb, kinds, routines, solved

env, here = os.environ.get, os.path.dirname(os.path.abspath(__file__))
build = env("BUILD", here + "/build")
line = lambda j: 0x3C5A10000000 + j % 9 * 0x11000 + 0x840
KEY = "random bytes d d/2 u".split()  # bytes: as they lie in memory; u: the number whose bits are the signs of the comb or, in a routine, of its digits
SIGN = "random d-bytes d d*R k-bytes k k/2 u R/k e+r*d".split()


def forms(lib, op):  # those that the call holds
    if lib[:2] != "go":
        return SIGN if "sign" in op else KEY
    if op == "sign":  # draws its nonce
        return ["random", "d", "d*R"]
    return [f for f in (SIGN if op == "ecdsa_sign" else KEY) if not f.endswith("bytes") and (f, op) != ("d", "ecdsa_sign")]  # Go's calls read limbs; this one d*R alone


def recoded(lib, curve, cv, op, layout):
    """The number with the signs for a scalar, and the scalar for such a number."""
    n = cv.n
    if lib[:2] == "go":
        shape = comb.of(curve, cv, f"{lib}.{curve}.{op}")[0]
    elif layout:
        laid, (base, times) = layout[curve][:4], layout[curve][4:6]
        by = {"mul_base": base, "ecdsa_sign": base, "ecdh_fixed": times}.get(op, "-")
        if by != "-":  # half keeps the signs s, signed 2s + 1, odd the odd one of k and n - k
            recoding, signs, _ = routines.LAYOUTS[by]
            top = {"half": ((1 << signs) - 1 - n) // 2, "signed": 1 << signs, "odd": 0}[recoding]
            odd = lambda k: k if k & 1 or recoding == "half" else k - n if top else n - k
            return lambda k: odd(k) + top, lambda u: ((u | (recoding != "half")) - top) % n
        shape = comb.Comb(cv, *comb.ONCE[curve]) if op == "ecdh_fixed" else comb.Comb(cv, *map(int, laid))
    else:
        shape = None
    return (shape.u, lambda u: 2 * (u - shape.u(2) + 1) % n) if shape else (None, None)


def table(lib, curve, op, layout):
    cv, r = kinds.CURVES[curve], random.Random(curve + op)
    n, size = cv.n, cv.size
    words = -(-size // 8)
    R, draw, raw = 1 << 64 * words, lambda: r.randrange(1, n), lambda x: (x % n).to_bytes(size, "big")
    there, back = recoded(lib, curve, cv, op, layout)

    def aimed():  # a number whose words are addresses, but for the top one (P-384) or two (P-521)
        k = (n.bit_length() - 20) // 64
        return draw() >> 1 >> 64 * k << 64 * k | sum(line(j) << 64 * j for j in range(k))

    def in_memory(at):
        b = bytearray(raw(draw() >> 8))
        for j, i in enumerate(range(-at % 8 or 8, size - 7, 8)):
            b[i:i + 8] = line(j).to_bytes(8, "little")
        return bytes(b)

    def signs():
        low = 64 * (words - 1)
        while True:
            u = there(draw()) >> low << low | aimed() % (1 << low)
            if (k := back(u)) and there(k) | 1 == u | 1:
                return raw(k)

    scalar = lambda form, at: {"random": lambda: raw(draw()), "bytes": lambda: in_memory(at), "": lambda: raw(aimed()), "/2": lambda: raw(2 * aimed()),
                               "u": signs if there else lambda: raw(draw()), "*R": lambda: raw(aimed() * pow(R, -1, n))}[form]()
    out = b""
    for form in forms(lib, op):
        for _ in range(8):
            if op not in ("ecdsa_sign", "sign8"):
                record = scalar(form.removeprefix("d"), 0) + r.randbytes(2 * size)
            else:
                d, k, e = raw(draw()), raw(draw()), r.randbytes(size)
                if form == "e+r*d":
                    x = solved.times(cv, int.from_bytes(k, "big"), cv.g)[0] % n
                    d = raw((aimed() - int.from_bytes(e[:64], "big")) * pow(x, -1, n))
                elif form == "R/k":
                    k = raw(R * pow(aimed(), -1, n))
                elif form[0] == "d":
                    d = scalar(form[1:].lstrip("-"), 0)
                elif form != "random":
                    k = scalar(form.removeprefix("k").lstrip("-"), size)
                record = d + k + e
            out += record.ljust(256, b"\0")
    return out


def run(suffix, curve, op, path, link, stride):
    switch, calls, cpu = env("SWITCH", "none"), env("CALLS", "16" if stride else "4" if env("SWEEP") else "1000"), cpus.get()
    assert switch in ("none", "hook" if suffix.startswith("go:") else "SSBD")
    if suffix.startswith("go:"):
        c = [f"{build}/{link}/ctgo", "-aim", suffix[3:], curve, op, path, calls, str(stride % 2 ** 16)] + ["-h"] * (switch == "hook")
    else:
        a = build + "/0/controls.so" if op == "control" else f"{build}/probe/{link}/" + suffix.replace(":", ".so:")
        c = [build + "/aim", a, curve, op, path, calls] + ["-s", str(stride)] * bool(stride) + ["-b"] * (switch == "SSBD") + ["-w", env("SWEEP")] * bool(env("SWEEP"))
    r = subprocess.run(["taskset", "-c", cpu] + c, capture_output=True, text=True, env=dict(os.environ, GOMAXPROCS="2", GODEBUG="asyncpreemptoff=1"))
    cpus.put(cpu)
    r.check_returncode()
    return [(max(x[3:]) / x[2], forms(suffix, op)[x[0]], link, f"{x[1]:x}" if env("SWEEP") else x[1]) for x in (list(map(int, l.split())) for l in r.stdout.splitlines())]


def layout(suffix):
    text = subprocess.check_output([build + "/layout", suffix.split(":")[1]], text=True) if suffix != "control" and suffix[:3] != "go:" else ""
    return {w[0]: w[1:] for w in map(str.split, text.splitlines())}


def row(lib, curve, op, switch, stride, links, runs, often=""):
    """runs: (share, form, link, offset); stride: a number, 0 or the range of a sweep."""
    aimed, over = [x for x in runs if x[1] != "random"], float(env("OVER", 0.25 if stride else 0.01))
    share, form, link, offset = max(aimed)
    return ",".join(map(str, (lib.replace("go-go", "go-portable"), curve, op, switch, stride or "", links, len(aimed), sum(x[0] > over for x in aimed),
                              f"{share:.3f}", *((form, link, offset if stride else "") if share else ("", "", "")), f"{max(x[0] for x in runs if x[1] == 'random'):.3f}",
                              often if stride else sum(x[0] > 0.2 for x in aimed))))


if __name__ == "__main__":
    cpus = Queue()
    for c in sys.argv[1].split(","):
        cpus.put(c)
    first, _, last = env("LINKS", "0").partition("-")
    links, jobs = [*range(int(first), int(last or first) + 1)] * int(env("TIMES", 1)), []
    if env("HEAD") != "no":
        print("backend,curve,operation,switch,stride,links,runs,followed,largest,form,link,offset,largest_random,often")
    with tempfile.TemporaryDirectory() as scratch, ThreadPoolExecutor(cpus.qsize()) as pool:
        for suffix in sys.argv[2:]:
            lib = suffix.replace(":", "-")
            for curve in ("P-384",) if suffix == "control" else ("P-384", "P-521"):
                for op in ("control",) if suffix == "control" else env("OPS", "mul_base ecdsa_sign ecdh_fixed ecdh_with").split():
                    path = f"{scratch}/{lib}.{curve}.{op}"
                    open(path, "wb").write(table(lib, curve, op, layout(suffix)))
                    for stride in map(int, env("STRIDES", "0").split()):
                        jobs.append((lib, curve, op, stride, [pool.submit(run, suffix, curve, op, path, link, stride) for link in links]))
        for lib, curve, op, stride, parts in jobs:
            print(row(lib, curve, op, env("SWITCH", "none"), "sweep " + env("SWEEP") if env("SWEEP") else stride, len(links), [x for p in parts for x in p.result()],
                      sum(any(x[0] > float(env("OVER", 0.25)) for x in p.result() if x[1] != "random") for p in parts) if env("SWEEP") else ""), flush=True)
