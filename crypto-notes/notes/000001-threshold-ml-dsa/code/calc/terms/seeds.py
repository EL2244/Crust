#!/usr/bin/env python3
"""Terms of proofs/second-committees-seeds.md and proofs/resets-seeds.md that no other script prints, as base-2 logarithms.

Command: python3 calc/terms/seeds.py   (from code/; a few seconds; exit code 0 if each printed figure is met)

No attack is priced here. A secret of 32 bytes is priced as a search, as on both pages: 2^128 / 2^256 for classical calls, and 4DQ / 2^256 for
Q queries at depth D. Margins of masks, rates and bytes are read from the stored outputs named below, and the bounds of the engine are
the function bounds() of security/second-committees-engine.py.
"""
import ast
import json
import re
import sys
from math import ceil, comb, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
NOTE = CALC.parents[1]
ok = True


def want(name, got, printed):
    global ok
    ok &= got == printed
    print(f"  {name}: {got} {'ok' if got == printed else 'WRONG'}")


def read(path, pattern):
    return [float(x) for x in re.search(pattern, path.read_text()).groups()]


up = lambda x: "%.1f" % (ceil(x * 10 - 1e-9) / 10)      # bounds are rounded up
near = lambda x: "%.1f" % x
N, f, Q = 25, 8, 128
pairs = log2(N * (N - 1))                               # cells of one set-up on keys that serve one list
lasting = 10 + log2(N - 1)                              # the same for 2^10 lasting keys, each in all lists
priced = lambda D: 2 + D + Q - 256
search = lambda D: D + Q - 225                          # the search among challenges

print("1. second-committees-seeds.md, ML-KEM priced as a search, 8 of 25, 2^128 calls or queries")
want("control, one set-up at depth 2^64, the leading term of the priced static bound -52.4 in second-committees-engine.out", up(pairs + priced(64)), "-52.7")
print(" Frazil, Sizes: 2^20 lists with one set-up each, depths 2^40 and 2^64, search among challenges %d and %d" % (search(40), search(64)))
want("cells 2^%.1f, the term in (b)" % (20 + lasting), [up(20 + lasting + priced(D)) for D in (40, 64)], ["-51.4", "-27.4"])
want("cells 2^%.1f, lists that share no key" % (20 + pairs), [up(20 + pairs + priced(D)) for D in (40, 64)], ["-56.7", "-32.7"])
print(" Yedoma, Sizes: 2^10 lists with four set-ups each, classical")
want("cells 2^%.1f and 2^%.1f" % (12 + pairs, 12 + lasting), [near(12 + c + Q - 256) for c in (pairs, lasting)], ["-106.8", "-101.4"])
print(" Nunatak on cores, Sizes: 2^10 or 2^20 lists with four set-ups each, depth 2^64")
want("cells, keys that serve one list", [near(x + 2 + pairs) for x in (10, 20)], ["21.2", "31.2"])
kem = [x + 2 + pairs + priced(64) for x in (10, 20)]
want("the term", [up(x) for x in kem], ["-40.7", "-30.7"])
plain = [float(x) for x in re.findall(r"D = 2\^64, no outer set-up: coarse \S+, plain (\S+),", (CALC / "security/second-committees-nunatak-cores.out").read_text())[1:]]
want("it leads the oracle terms %s of the exact form, and passes the search" % plain, ([a > b for a, b in zip(kem, plain)], [a > search(64) for a in kem]), ([True, True], [False, True]))
want("cells, 2^10 lists, each of their 25 * 2^10 keys in all lists", near(log2(N * 2**10) + 12 + log2(N - 1)), "31.2")
want("decapsulations under one key at r = 2^64 (section 2, the cap c)", near(64 + log2(N - 1)), "68.6")

print("2. the same page, section 6: bits by which the masks of the exact form fall short at f = 8, 2^64 attempts of three terms")
W, I, V, J = map(int, re.search(r"\| 8 \| 4 \| [^|]* \| (\d+), (\d+), (\d+), (\d+) \|", (NOTE / "specs/nunatak-cores.md").read_text()).groups())
(room,) = read(CALC / "margins/masks.out", r"hash left alone, %d and %d values:.*quantum sieve ([\d.]+);" % (W * I, V * J))
short = log2(3 * 2**64) - room
want("masks on %d and %d values, %.2f bits in masks.out; one key" % (W * I, V * J, room), near(short), "3.6")
want("2^12 and 2^22 keys", [near(short + k) for k in (12, 22)], ["15.6", "25.6"])
want("the same with the factor C(25, 8) of Theorem 2", [near(short + k + log2(comb(N, f))) for k in (12, 22)], ["35.6", "45.6"])

print("3. the same page, section 6, one line foreign: attempts for the five polynomials of s1")
(need,) = read(CALC / "variants/cores_cut_toy.out", r"2\^21 attempts \((\d+) on a polynomial\): 256 and 256")
tries, found = read(NOTE / "code/experiments/attacks-nunatak/variants/cores-foreign-tag-keys.out", r"32 batches of 64: (\d+) releases.*; (\d+) bounds")
want("%d bounds for a polynomial, %d bounds in %d attempts" % (need, found, tries), near(log2(5 * need * tries / found)), "19.6")

print("4. the same page, section 7: bits by which n searches against one key lead the terms for ML-KEM of n set-ups, depth 2^64")
tree = ast.parse((CALC / "security/second-committees-engine.py").read_text())
keep = [x for x in tree.body if isinstance(x, ast.ImportFrom) or isinstance(x, ast.FunctionDef) and x.name in ("add", "root", "c_d", "hc", "bounds")
        or isinstance(x, ast.Assign) and ast.unparse(x.targets[0]) == "(q, p, DEL)"]
engine = {}
exec(compile(ast.Module(keep, []), "engine", "exec"), engine)
sets = log2(comb(N, f))
at = lambda cells, x, k, pr, named: engine["bounds"](Q, 64, cells + x, pairs + x, pairs + x, x + sets, pr, named)[k]
want("control, one set-up gives the printed -49.3 and -43.5 under falls", [up(at(pairs, 0, 2, pr, False)) for pr in (False, True)], ["-49.3", "-43.5"])
gaps = []
for keys, cells in (("keys for one list", pairs), ("2^10 lasting keys", lasting)):
    for name, k, pr, named in (("static, second form", 1, False, False), ("under falls", 2, False, False), ("under falls, priced", 2, True, False), ("the same, option 1", 2, True, True)):
        gap = [x + search(64) - at(cells, x, k, pr, named) for x in range(34)]
        gaps += gap
        print(f"  {keys}, {name}: {min(gap):.1f} to {max(gap):.1f} from 1 to 2^33 set-ups, where the searches reach 1")
want("all, in whole bits", (round(min(gaps)), round(max(gaps))), (5, 19))

print("5. resets-seeds.md, sections 5 and 1.4")
want("failures of ML-KEM-1024 (2^-174.8, FIPS 203) for the 600 ciphertexts of a name among 25", near(pairs - 174.8), "-165.6")
want("names at which 2^52 honest ciphertexts (security/machinery.md) are reached", round(52 - pairs), 43)
want("steps that keep 24 decapsulations each under 2^64", near(64 - log2(N - 1)), "59.4")
want("PRF terms priced as a search: one, 2^64 and 2^128 of them", [x + Q - 256 for x in (0, 64, 128)], [-128, -64, 0])
blocks = 2**25 / 12 + 8 * 2**25 * 3 / 1024              # twelve values modulo p = 1021 in a block, and eight blocks of spares for a string of p or more (specs/seed-engine.md)
want("2^25 values modulo p take 2^%.1f blocks, with spares at their mean count; under 2^22" % log2(blocks), blocks < 2**22, True)
want("m^2 / 2^129 at m = 2^22 (proofs/seed-engine-cipher.md)", 2 * 22 - 129, -85)
want("seeds of a holder among 25 at f = 12, and calls for 2^128 steps", [near(x + log2(comb(24, 12))) for x in (0, 128)], ["21.4", "149.4"])
rows = [json.loads(x) for x in (NOTE / "benchmarks/rows/yedoma.jsonl").read_text().splitlines()]
sent = {(r["setting"]["n"], r["setting"].get("guards")): r["value"] for r in rows
        if r["what"] == "bytes-keygen" and r["setting"]["slots"] > 1 and r["setting"]["at-once"] == 1 and r["setting"]["ahead"] == "no"}
for guards, name, printed in (("yes", "by seals", ["6.1", "12.3", "25.0"]), ("lean", "under Corollary 1", ["0.3", "0.6", "1.8"])):
    want(f"kB that the crate adds to key generation on slots among 4, 7 and 13, {name} (benchmarks/rows/yedoma.jsonl)", [near((sent[n, guards] - sent[n, None]) / 1000) for n in (4, 7, 13)], printed)
sys.exit(0 if ok else 1)
