#!/usr/bin/env python3
"""Makes or checks the test vectors in ../vectors.

Usage: vectors.py check | make. transcripts.jsonl and clear.jsonl hold whole honest runs, functions.jsonl single calls, and shaped.jsonl both.
A digest is the first 16 bytes of SHA3-256, in hex. A vector is digested as 32-bit little-endian integers in two's complement. An input
[HEX, M, LESS] stands for the vector whose entry p is the 32-bit integer at byte 4p of SHAKE256(HEX), mod M, less LESS.
"""
import hashlib
import json
import pathlib
import random
import sys
from dataclasses import replace
from multiprocessing import Pool

import numpy as np

import core
import fips
import keygen
import open_form
import shaped
import stamped
from core import Abort, Record, q
from honest import World
from suites import BOUND, FEWER, SUITES, WANTED, params, suite_of

FOLDER = pathlib.Path(__file__).resolve().parent.parent / "vectors"
x = bytes.fromhex


def digest(v): return "fail" if v is None else hashlib.sha3_256(v if isinstance(v, bytes) else np.asarray(v).astype("<i4").tobytes()).hexdigest()[:32]
def drawn(spec, count): return np.frombuffer(fips.shake256(x(spec[0])).read(4 * count), "<u4").astype(np.int64) % spec[1] - spec[2]
def label(text, size): return fips.shake256(text.encode()).read(size).hex()


def transcript(c):
    """Key generation, then signing. With host, in the order for two signers; with repair, on a repaired share."""
    world = World(x(c["seed"]))
    seeds, data = world.make_key(params(suite_of(c["suite"]), c["t"], c["n"], c.get("k", 0)))
    shares = {i: keygen.recover(seeds[i], world.description, data) for i in c["signers"]}
    if "repair" in c:
        shares[c["repair"]] = world.repair(seeds, world.confirm(seeds, data), c["repair"], c["helpers"])
    if "mode" in c:
        sig = world.sign_clear(seeds, shares, x(c["ctx"]), x(c["msg"]), c["mode"], c.get("attest", ()))
    else:
        sig = world.sign(shares, x(c["ctx"]), x(c["msg"]), c.get("host", c.get("local", 0)))
    return {"steps": [[step, len(b), digest(b)] for step, b in world.log], "pk": digest(keygen.check(data).pk), "sig": digest(sig)}


def shaped_line(c):
    """A whole run, or the functions of shaped nonces on the share Scale(L u) and on a key and label."""
    if "seed" in c:
        return transcript(c)
    P, key, lbl = params(suite_of(c["suite"]), c["t"], c["n"]), x(c["key"]), x(c["label"])
    s, V = core.scale(P, drawn(c["share"], P.n1 + P.n2)), P.places[0].V
    s[P.n1:P.n1 + c.get("peak", 0)] = 4 * c["share"][2]
    gram = shaped.gram_of(P, s)
    kappa, a, d = shaped.half_log_det(P, gram), shaped.short(key, lbl, P.shape[1]), shaped.dither(key, lbl, P.L, P.n1 + P.n2)
    y, ahead = shaped.shape(P, s, gram, kappa, core.sample(P, key, core.NONCE, lbl, (32 * V, 1), (V, 1)), a, d)
    return {"check": bool(shaped.key_check(P, P.places[0], s)), "kappa": str(kappa), "a": digest(a), "d": digest(d), "y": digest(y), "ahead": str(ahead),
            "e": str(shaped.exponent(P, fips.sample_in_ball(P.suite.level, x(c["ctilde"])), s, y, ahead))}


def shaped_cases():
    for name, T, N, width in (("shaped-65", 2, 2, 4), ("shaped-65", 2, 3, 9), ("shaped-65", 2, 3, 10), ("shaped-65", 3, 5, 38), ("shaped-65", 3, 5, 40),
                              ("shaped-87", 3, 5, 20), ("shaped-87", 3, 5, 22), ("shaped-87", 5, 5, 2), ("shaped-65", 4, 5, 11)):
        suite = SUITES[name]
        yield (last := {"suite": suite.byte + BOUND, "t": T, "n": N, "key": bytes(range(32)).hex(), "label": label(f"shaped {width}", 64),
               "share": ["0b", 2 * width + 1, width], "ctilde": label("ctilde 0", 48 + 16 * (suite.level == 87))})
    yield last | {"peak": 200}
    yield next(c for k in range(10**4) if int(shaped_line(c := last | {"label": label(f"wide {k}", 64)})["e"]) >= 2**63)


def tied(P, c):
    """Blocks from SHAKE256 in which, in string i, lanes i, i + 1, ... take the high bits of their thresholds."""
    G = (P.n1 + P.n2) // 64
    out = b""
    for i, string in enumerate(core.split(fips.shake256(x(c["blocks"])).read(G // 8 * 136 * 64), G // 8 * 136)):
        bits = core.num(string)
        for p in ((i + m) % G for m in range(c["ties"])):
            cell = sum((bits >> p + G * r & 1) << r for r in range(8))
            high = core.table(*c["var1" if p < P.n1 // 64 else "var2"])[0][cell] >> 60
            for r in range(36):
                bits = bits & ~(1 << 9 * G + p + G * r) | (high >> r & 1) << 9 * G + p + G * r
        out += core.le(bits, len(string))
    return out


def challenge(places):
    c = np.zeros(256, np.int64)
    c[places[0]], c[places[1]] = 1, -1
    return c


def function(c):
    P = "suite" in c and params(suite_of(c["suite"]), c["t"], c["n"])
    P = replace(P, tilt=c["tilt"], off=int(c["off"])) if "tilt" in c else P
    P = replace(P, places=(replace(P.places[0], nom=int(c["nom"])),)) if "nom" in c else P
    vec = lambda name, count: drawn(c[name], count)
    ball = lambda: fips.sample_in_ball(P.suite.level, x(c["ctilde"]))
    match c["fn"]:
        case "hk": out = core.HK(c["tag"].encode(), list(map(x, c["parts"])), c["size"]).hex()
        case "h": out = core.H(P, c["tag"].encode(), list(map(x, c["parts"])), c["size"]).hex()
        case "f": out = core.F(x(c["key"]), c["purpose"], c["counter"], x(c["label"])).hex()
        case "row":
            line = next(line for line in P.suite.table.splitlines() if line.split()[:2] == [str(P.T), str(P.N)])
            out = digest(" ".join(line.replace("|", " ").split() + [str(P.L)]).encode())
        case "table":
            threshold, alias = core.table(*c["variance"])
            out = [core.ladder(*c["variance"]), digest(b"".join(core.le(v, 16) for v in threshold)), digest(bytes(alias))]
        case "sample": out = digest(core.sample(P, x(c["key"]), c["purpose"], x(c["label"]), tuple(c["var1"]), tuple(c["var2"])))
        case "sample-tied": out = digest(core.sample_from(P, tied(P, c), tuple(c["var1"]), tuple(c["var2"])))
        case "mask": out = digest(core.mask(P, x(c["key"]), c["i"], c["j"], x(c["label"])))
        case "piece": out = digest(core.piece(P, x(c["seed"]), x(c["sid"]), tuple(c["set"])))
        case "key-check": out = core.key_check(P, P.places[c["rank"]], np.concatenate([vec("s1", P.n1), 4 * vec("s2", P.n2)]))
        case "log-mgf": out = str(core.log_mgf(c["tau"], core.big(vec("a", 127))))
        case "accept":
            s, y = np.concatenate([vec("s1", P.n1), 4 * vec("s2", P.n2)]), np.concatenate([vec("y1", P.n1), vec("y2", P.n2)])
            coins = [core.num(core.F(x(c["key"]), core.COIN, j, x(c["label"]))[:8]) for j in range(64)]
            out = [core.accept(P, ball(), s, y, coins), str(core.exponent(P, P.places[0], ball(), s, y)[0])]
        case "filter": out = core.passes_filter(P, challenge(c["c"]) if "c" in c else ball())
        case "open": out = digest(np.concatenate(core.opened(P, vec("sum", 2 * P.n2), [vec("pad", 2 * P.n2)])))
        case "cell": out = digest(core.top_bits(P, vec("w", P.n2)))
        case "steer":
            pick = core.steer(Record(P=P, rho=x(c["rho"]), t=vec("image", P.n2)), x(c["mu"]), vec("w", P.n2))
            out = pick and [pick.index, pick.ctilde.hex(), digest(pick.w1)]
        case "live": out = open_form.live(P, x(c["aud"]))
        case "rule": out = open_form.outcome(P.places[c["rank"]], *map(int, c["inputs"]))
        case "short": out = bool(open_form.short(P.places[c["rank"]], vec("z", P.n1), vec("res", P.n2)))
        case "aligned": out = open_form.aligned(P.places[c["rank"]], [(ball(), vec("z", P.n1), vec("res", P.n2))] * c["count"])
        case "digits": out = digest(np.concatenate(stamped.digits(P, Record(digest=x(c["digest"]), bind=x(c["bind"])), c["attempt"])))
        case "fresh": out = digest(stamped.fresh_offset(P, Record(digest=x(c["digest"]), bind=x(c["bind"])), c["attempt"]))
        case "narrow": out = stamped.narrow(P, [stamped.digits(P, Record(digest=x(c["digest"]), bind=x(c["bind"])), k) for k in range(P.K)])
    return {"out": out}


# The runs to record: suite, T, N, signers, and what else the run does.
RUNS = [
    ("masked-65", 2, 2, [1, 2], {}), ("masked-65", 2, 3, [1, 3], {}), ("masked-65", 2, 3, [2, 3], {"host": 3}), ("masked-65", 3, 5, [1, 3, 5], {}),
    ("masked-65", 5, 5, [1, 2, 3, 4, 5], {}), ("flags-65", 2, 2, [1, 2], {}), ("flags-65", 3, 5, [2, 3, 4], {}), ("masked-87", 2, 3, [1, 2], {"host": 1}),
    ("masked-87", 3, 5, [1, 4, 5], {}), ("flags-87", 3, 5, [1, 2, 5], {}), ("gaussian-65", 2, 2, [1, 2], {}), ("gaussian-65", 3, 4, [1, 2, 4], {}),
    ("gaussian-87", 3, 3, [1, 2, 3], {}), ("estimates-65", 4, 5, [1, 2, 4, 5], {"repair": 2, "helpers": [1, 3, 4, 5]}),
    ("estimates-65", 5, 7, [1, 2, 3, 6, 7], {}), ("estimates-87", 4, 7, [2, 3, 5, 7], {}), ("open-65", 2, 3, [1, 3], {}),
    ("open-65", 2, 2, [1, 2], {"host": 2}), ("open-65", 3, 4, [2, 3, 4], {}), ("stamped-87", 2, 3, [2, 3], {}), ("stamped-87", 3, 3, [1, 2, 3], {}),
    ("seeded-65", 2, 3, [1, 2], {"repair": 1, "helpers": [2, 3]}), ("seeded-87", 3, 5, [3, 4, 5], {"repair": 4, "helpers": [1, 2, 5]}),
    ("masked-65", 3, 5, [1, 3, 4], {"suite": 1 + BOUND}), ("flags-87", 2, 3, [1, 3], {"suite": 4 + BOUND, "host": 3}),
    ("plain-87", 2, 3, [1, 2], {}), ("plain-87", 3, 4, [1, 3, 4], {}),
    ("flags-65", 3, 3, [1, 2, 3], {"suite": 2 + BOUND}), ("masked-65", 3, 5, [1, 2, 3], {"suite": 1 + FEWER, "k": 28}),
    ("masked-65", 2, 3, [1, 2], {"suite": 1 + FEWER, "k": 6, "host": 2}), ("flags-65", 3, 5, [3, 4, 5], {"suite": 2 + FEWER, "k": 10}),
    ("masked-65", 3, 5, [2, 3, 5], {"suite": 1 + WANTED, "local": 3}),
    ("masked-87", 3, 4, [2, 3, 4], {"suite": 3 + BOUND + WANTED + FEWER, "local": 4, "k": 11}),
]
CLEAR_RUNS = [("clear-65", 2, 2, [1, 2], {"mode": 0}), ("clear-65", 2, 3, [1, 3], {"mode": 0}), ("clear-65", 3, 5, [1, 2, 5], {"mode": 1}),
              ("clear-87", 2, 3, [2, 3], {"mode": 1, "attest": [0, 1, 2, 3, 4, 5]}), ("clear-87", 3, 4, [1, 2, 4], {"mode": 0})]
SHAPED_RUNS = [("shaped-65", 2, 3, [1, 3], {"suite": 15 + BOUND}), ("shaped-flags-65", 3, 5, [1, 2, 5], {"suite": 18 + BOUND}),
               ("shaped-87", 2, 2, [1, 2], {"suite": 17 + BOUND}), ("shaped-flags-87", 3, 4, [1, 2, 4], {"suite": 19 + BOUND}),
               ("shaped-65", 2, 3, [2, 3], {"suite": 15 + BOUND, "host": 3}), ("shaped-flags-87", 2, 2, [1, 2], {"suite": 19 + BOUND, "host": 1})]


def first_transcript(run):
    """The first seed on which key generation passes its key checks."""
    name, T, N, signers, more = run
    for attempt in range(16):
        c = {"suite": SUITES[name].byte, "t": T, "n": N, "seed": label(f"{name} {T} {N} {signers} {attempt}", 32), "signers": signers,
             "ctx": b"context".hex(), "msg": b"message".hex(), **more}
        try:
            return c | transcript(c)
        except Abort:
            pass


def edge(passes, low, high):
    """The two neighbouring integers in [low, high] at which a monotone test turns."""
    while high - low > 1:
        low, high = ((low + high) // 2, high) if passes((low + high) // 2) else (low, (low + high) // 2)
    return low, high


def with_energy(P, above):
    """A challenge whose sum of squares is the largest that passes the filter, or the least that fails, found by a walk."""
    energy = lambda c: int((core.times(c, core.conj(c))[1:128]**2).sum())
    source, best = random.Random(P.filter), None
    c = fips.sample_in_ball(P.suite.level, bytes(P.dsa.ctilde))
    for _ in range(20000):
        d = c.copy()
        a, b = source.choice(np.flatnonzero(d)), source.choice(np.flatnonzero(d == 0))
        d[a], d[b] = 0, source.choice((1, -1))
        if abs(energy(d) - P.filter) <= max(abs(energy(c) - P.filter), 40):
            c = d
        if (energy(c) > P.filter) == above and (best is None or abs(energy(c) - P.filter) < abs(energy(best) - P.filter)):
            best = c
    return [np.flatnonzero(best == s).tolist() for s in (1, -1)]


def edges():
    """Lines at the exact points where a test turns."""
    for name, T, N in (("masked-65", 2, 2), ("masked-87", 2, 2), ("stamped-87", 2, 2)):
        P, at = params(SUITES[name], T, N), {"suite": SUITES[name].byte, "t": T, "n": N}
        yield from (at | {"fn": "filter", "c": with_energy(P, above)} for above in (False, True))
    for name in ("masked-65", "masked-87", "stamped-87"):
        for alone in ({}, {"tilt": 1, "off": str(-2**60)})[:1 + (name != "stamped-87")]:  # The second leaves the worst-case test alone.
            check = lambda nom: {"suite": SUITES[name].byte, "t": 3, "n": 5, "fn": "key-check", "rank": 0, "s1": ["0b", 61, 30],
                                 "s2": ["0c", 41, 20], "nom": str(nom)} | alone
            yield from map(check, edge(lambda nom: not function(check(nom))["out"], 2**26, 2**36))
    for name in ("masked-65", "masked-87"):
        V = params(SUITES[name], 2, 2).places[0].V
        yield from ({"suite": SUITES[name].byte, "t": 2, "n": 2, "fn": "sample-tied", "blocks": "0d", "ties": ties, "var1": v1, "var2": v2}
                    for ties in (3, 4) for v1, v2 in (([32 * V, 1], [V, 1]), ([14689, 256], [1372, 1])))
    place = params(SUITES["open-65"], 3, 5).places[1]
    level = 9350000000  # Near this exponent the chance to accept meets phi.
    for E, blur, U in ((level, 2**29, 0), (level // 2, 2**28, 2**64 - 1), (level - 2**28, 2**29, place.phi), (level + 2**28, -2**29, place.phi)):
        rule = lambda R: {"suite": 9, "t": 3, "n": 5, "fn": "rule", "rank": 1, "inputs": [str(v) for v in (E, place.ceiling // 2, blur, U, R)]}
        yield from map(rule, edge(lambda R: function(rule(R))["out"] == open_form.RESPOND, 0, 2**64 - 1))


def cases():
    key, lbl, rho, mu = bytes(range(32)).hex(), label("label", 64), label("rho", 32), label("mu", 64)
    yield {"fn": "hk", "tag": "view", "parts": [lbl, "0100", "", ""], "size": 64}
    yield {"fn": "f", "key": key, "purpose": 2, "counter": 319, "label": lbl}
    for variance in ([1, 4], [557, 256], [14689, 256], [1372, 1], [213400000, 1], [32 * 213400000, 1], [2**28, 1], [2**32 - 16, 1]):
        yield {"fn": "table", "variance": variance}
    for tau, size in ((49, 2**20), (49, 2**23), (49, 2**25), (60, 2**22), (60, 2**27)):
        yield {"fn": "log-mgf", "tau": tau, "a": ["0a", 2 * size + 1, size]}
    for suite in (s for s in SUITES.values() if s.form != "clear" and not s.shaped):
        rows = [P for T in range(2, 11) for N in range(T, 11) if (P := params(suite, T, N))]
        yield from ({"suite": suite.byte, "t": P.T, "n": P.N, "fn": "row"} for P in rows)
        for P in (rows[:suite.byte in (1, 9)] + rows[-1:]) * (suite.byte not in (2, 4, 11, 12)):  # These share rows with 1 and 3.
            at, place = {"suite": suite.byte, "t": P.T, "n": P.N}, P.places[-1]
            rank, V, ct = len(P.places) - 1, place.V, lambda k: label(f"ctilde {k}", P.dsa.ctilde)
            yield at | {"fn": "h", "tag": "commit", "parts": [lbl, "0200", key], "size": 80}
            yield at | {"fn": "sample", "key": key, "purpose": 2, "label": lbl, "var1": [32 * V, 1], "var2": [V, 1]}
            yield from [at | {"fn": "mask", "key": key, "i": 1, "j": P.N, "label": lbl}] * suite.stock
            yield at | {"fn": "piece", "seed": key, "sid": lbl, "set": list(range(2, P.T + 1))}
            if not P.mixes:
                yield at | {"fn": "cell", "w": ["01", q, 0]}
                yield at | {"fn": "open", "sum": ["02", 2**core.pad_bits(P), 0], "pad": ["03", 2**core.pad_bits(P), 0]}
            yield at | {"fn": "steer", "rho": rho, "image": ["04", q, 0], "mu": mu, "w": ["05", q, 0]}
            yield from (at | {"fn": "filter", "ctilde": ct(k)} for k in range(2) if suite.stock)
            # A share with a fixed second part, and the widths of the first part at which the key check turns.
            b = max(0, int((1.5 * place.nom / (32 * P.dsa.tau * P.n2)) ** 0.5))
            check = lambda a: at | {"fn": "key-check", "rank": rank, "s1": ["06", 2 * a + 1, a], "s2": ["07", 2 * b + 1, b]}
            widths = edge(lambda a: function(check(a))["out"], 0, 2**place.nb)
            yield from map(check, widths)
            if P.form != "open":
                y1, y2 = int((96 * V) ** 0.5), int((3 * V) ** 0.5)
                yield from (check(widths[0]) | {"fn": "accept", "y1": [f"1{k}", 2 * y1 + 1, y1], "y2": [f"2{k}", 2 * y2 + 1, y2], "ctilde": ct(k),
                                                "key": key, "label": label(f"coins {k} {suite.byte}", 64)} for k in range(4))
            else:
                yield at | {"fn": "live", "aud": key}
                for k in range(8):
                    a, b, c = map(int, drawn([f"3{k}", 2**31, 0], 3))
                    E, Q, blur = (a * place.lnMZ >> 29) - place.lnMZ // 2, b * place.ceiling >> 31, c - 2**30 >> 1
                    U, R = (core.num(x(label(f"coin {k} {m}", 8))) >> (k % 2) * (1 - m) for m in (0, 1))
                    R = 2**64 - 1 - k if k % 4 == 1 else R
                    yield at | {"fn": "rule", "rank": rank, "inputs": [str(v) for v in (E, Q, blur, U, R)]}
                wide = lambda a, b: {"rank": rank, "z": ["08", 2 * a + 1, a], "res": ["09", 2 * b + 1, b]}
                yield from (at | {"fn": "short"} | wide(a, 9) for a in edge(lambda a: function(at | {"fn": "short"} | wide(a, 9))["out"], 1, 2**20))
                yield from (at | {"fn": "short"} | wide(9, b) for b in edge(lambda b: function(at | {"fn": "short"} | wide(9, b))["out"], 1, 2**20))
                for pair in (lambda a: wide(a, 9), lambda a: wide(9, a)):
                    case = lambda a: at | {"fn": "aligned", "ctilde": ct(0), "count": 3} | pair(a)
                    yield from map(case, edge(lambda a: not function(case(a))["out"], 1, 2**20))
            if P.mixes:
                for k in range(4):
                    content = at | {"digest": lbl, "bind": label(f"mu {k}", 64 if P.form == "stamped" else 32), "attempt": k}
                    yield from (content | {"fn": name} for name in ("digits", "fresh", "narrow"))


def main(how):
    files = {"transcripts.jsonl": transcript, "functions.jsonl": function, "clear.jsonl": transcript, "shaped.jsonl": shaped_line}
    with Pool() as pool:
        if how == "make":
            FOLDER.mkdir(exist_ok=True)
            made = [pool.map(first_transcript, RUNS, 1), [c | function(c) for c in [*cases(), *edges()]],
                    pool.map(first_transcript, CLEAR_RUNS, 1),
                    pool.map(first_transcript, SHAPED_RUNS, 1) + [c | shaped_line(c) for c in shaped_cases()]]
            for name, lines in zip(files, made):
                (FOLDER / name).write_text("".join(json.dumps(c, separators=(",", ":")) + "\n" for c in lines))
        wrong = 0
        for name, run in files.items():
            lines = [json.loads(line) for line in (FOLDER / name).read_text().splitlines()]
            missed = [k for k, (c, mine) in enumerate(zip(lines, pool.map(run, lines, 1)), 1) if c | mine != c]
            print(f"{name}: {len(lines) - len(missed)} of {len(lines)} lines met" + f"; missed {missed}" * bool(missed))
            wrong += len(missed) + (not lines)
    return wrong > 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if sys.argv[1:] else "check"))
