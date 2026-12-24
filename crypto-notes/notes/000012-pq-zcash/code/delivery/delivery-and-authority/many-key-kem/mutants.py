"""Plants one fault at a time in the sources and runs the quick tests and the vectors on each."""
import os
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
FAULTS = [
    ("fast.c", "u is not compared", "-(same_u & same_v)", "-same_v"),
    ("fast.c", "v is not compared", "-(same_u & same_v)", "-same_u"),
    ("fast.c", "the scope is not checked", " & in_scope;", ";"),
    ("fast.c", "the seed is not zeroed", "t->mu[i] & ok", "t->mu[i]"),
    ("fast.c", "d is not zeroed", "d[i] & ok", "d[i]"),
    ("fast.c", "the last row is not compared", "Y du = y_dup(0), dv = du;\n    for (int i = 0; i < 64;",
     "Y du = y_dup(0), dv = du;\n    for (int i = 0; i < 63;"),
    ("fast.c", "the top bit of v is not compared", "(dv, mine), y_dup(15))", "(dv, mine), y_dup(7))"),
    ("fast.c", "the first ranking ignores the pad", "N(sub)(N(dup32)(c->v[i]), pad)", "N(dup32)(c->v[i])"),
    ("fast.c", "the first ranking ignores the dither", "N(add)(twice_y, N(dup32)(c->z[i]))", "twice_y"),
    ("fast.c", "half of the scored places are dropped", "for (int w = 0; w < 8; w++)", "for (int w = 0; w < 4; w++)"),
    ("fast.c", "a finalist is not taken out", "S(and)(EQ32(order[i], index), top)", "N(dup)(0)"),
    ("fast.c", "scores are filed under other keys", "(l & 4 ? HALF : 0)", "(l & 4 ? 0 : HALF)"),
    ("fast.c", "the second ranking takes the last finalist", "below(t->score256[f], least)", "below(f, 4)"),
    ("fast.c", "a batch reuses its first cell", "&c[b].e[k][0]", "&c[0].e[k][0]"),
    ("fast.c", "the private offset is dropped", "y_add(_mm256_slli_epi16(x, 4), beta)", "_mm256_slli_epi16(x, 4)"),
    ("fast.c", "rounding of u: no correction", "k = y_add(k, _mm256_cmpgt_epi16(y_dup(-(Q / 2)), rest));", ""),
    ("fast.c", "the decision threshold is off by one", "y_dup(BIT_THRESHOLD)", "y_dup(BIT_THRESHOLD + 1)"),
    ("fast.c", "e2 is dropped", "y_add(_mm256_permute4x64_epi64(v[i], 0), e2)", "_mm256_permute4x64_epi64(v[i], 0)"),
    ("fast.c", "e1 is dropped", "y_add(u[i], e1[i])", "u[i]"),
    ("fast.c", "e repeats s", "secret_rows(e, sd, j, 1)", "secret_rows(e, sd, j, 0)"),
    ("lanes.h", "no reduction inside the inverse transform", "shrink && i < 4", "0"),
    ("lanes.h", "six rounds of BLAKE3", "r < 7", "r < 6"),
    ("common.c", "the code corrects nothing", "(flip & here)", "0"),
    ("common.c", "the parity check is left out", "c[0] |= parity(s);", ""),
    ("common.c", "the coins ignore the tag", "memcpy(in + 80, sg, 32)", "memset(in + 80, 0, 32)"),
    ("common.c", "the coins ignore the key", "memcpy(in + 112, h, 32)", "memset(in + 112, 0, 32)"),
    ("common.c", "the coins ignore the label", "memcpy(in + 32, ad, 32), memcpy(in + 64", "memset(in + 32, 0, 32), memcpy(in + 64"),
    ("common.c", "the pad's point ignores the label", "memcpy(in, ad, 32), memcpy(in + 32, u", "memset(in, 0, 32), memcpy(in + 32, u"),
    ("common.c", "the mask ignores the label", "memcpy(x + 32, ad, 32)", "memset(x + 32, 0, 32)"),
    ("common.c", "the matrix is transposed", "p->A[i][j], rho, j, i", "p->A[i][j], rho, i, j"),
    ("common.c", "keys are not checked against q", "return ok;", "return 1;"),
    ("common.c", "decoding keeps the check positions", "(flip & here)) & DATA[i]", "(flip & here))"),
    ("ref.c", "the reference ranks on other places", "c % 4 ? 0 : e * e", "c % 4 == 1 ? e * e : 0"),
]


def run(fault):
    name, what, old, new = fault
    with tempfile.TemporaryDirectory() as t:
        for f in ("kem.h", "lanes.h", "common.c", "ref.c", "fast.c"):
            shutil.copy(HERE / f, t)
        text = Path(t, name).read_text()
        assert text.count(old) == 1, what
        Path(t, name).write_text(text.replace(old, new))
        env = dict(os.environ, SRC=t, OUT=t, PROGRAMS="test")
        subprocess.run(["sh", HERE / "build.sh"], env=env, check=True, capture_output=True)
        tests = subprocess.run([f"{t}/test", "quick"], capture_output=True).returncode != 0
        out = subprocess.run([f"{t}/test", "vectors"], capture_output=True, text=True).stdout
        return tests, out != (HERE / "vectors.txt").read_text()


with ThreadPoolExecutor(4) as pool:
    results = list(pool.map(run, FAULTS))
for (_, what, _, _), (tests, vectors) in zip(FAULTS, results):
    by = " and ".join(n for n, hit in (("tests", tests), ("vectors", vectors)) if hit)
    print(f"{what}: {'caught by ' + by if by else 'NOT CAUGHT'}")
print(f"{sum(any(r) for r in results)} of {len(FAULTS)} caught")
raise SystemExit(0 if all(any(r) for r in results) else 1)
