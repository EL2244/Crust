#!/usr/bin/env python3
"""Counts the faulty SHRINCS verifiers that each set of tests lets through (Chapter 14).

There are three sets of tests:
  - the specification's vectors;
  - those, plus every shrincs_verify call that its unit, integration and fuzz tests make;
  - verify.csv.

There are three kinds of fault: changes to verify.c written by hand, automatic changes to verify.c,
and automatic changes to the reference verifier. A crash or timeout counts as caught.

Each change that no set catches is listed under its reason; any other is an error. Those in C that
overrun a buffer are found by a rerun without spare bytes under AddressSanitizer.

    SHRINCS_BIP=/path/to/shrincs-bip python3 faults.py    (about ten minutes; faults.out)
    python3 faults.py                                     (a few minutes; faults_own.out)

The second form needs no checkout of the specification. It tests verify.csv alone, and makes the
automatic changes to our Python verifier, ../shrincs/shrincs.py. Both forms need GCC 12 or later
and OpenSSL.
"""

import csv
import hashlib
import io
import math
import multiprocessing
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, "../shrincs")
from changes import c_changes, explain, python_changes
from reference import load, source

if BIP := os.environ.get("SHRINCS_BIP"):
    BIP = os.path.abspath(BIP)
    sys.path.insert(0, BIP)
    from impl import shrincs as S  # the module that the specification's tests call
else:
    S = load()

EXACT, PY = open("verify.c").read(), source()
# Every buffer gets 64 spare bytes and starts as zeros, so that a change that overruns one by a little
# behaves alike under every compiler.
C = re.sub(r"(?m)^  uint8_t .*", lambda m: re.sub(r"\[(\d+)\]", r"[\1 + 64]", m[0]), EXACT)
BUFFERS = "^  uint8_t "  # the lines that declare them are not changed
GCC = "gcc -w -O1 -fwrapv -ftrivial-auto-var-init=zero -fno-stack-protector -U_FORTIFY_SOURCE -xc - -lcrypto -o".split()

# Each fault replaces one piece of verify.c: (old text, new text).
SUM, RANGE = "if (sum != 240) return 0;", "if (depth < 64 && index >= (uint64_t)1 << depth) return 0;"
SF, SL = "memcmp(node, pk + 32, 16) == 0", "memcmp(node, pk + 16, 16) == 0"
LENGTH, KEY = "sig.n != 531 + width + 16 * depth", "if (pk.n != 48) return 0;"
BY_HAND = {
    "no digit-sum check": (SUM, ""),
    "digit sum at least 240": ("sum != 240", "sum < 240"),
    "no index range check": (RANGE, ""),
    "index masked, not checked": (RANGE, "if (depth < 64) index %= (uint64_t)1 << depth;"),
    "index bound off by one": ("index >= (", "index > ("),
    "range check shifts by 64 or more": (RANGE, "if (index >> depth % 64) return 0;"),
    "path shifts by 64 or more": ("16 * j, index & 1", "16 * j, get(sig.p + 17, width) >> j % 64 & 1"),
    "32-bit index": ("uint64_t index = get", "uint32_t index = get"),
    "signed 64-bit index": ("uint64_t index = get", "int64_t index = get"),
    "index width depth/8 + 1": ("(depth + 7) / 8", "depth / 8 + 1"),
    "only the two standard shapes": (RANGE, RANGE + "if (depth > 64 && index > 1) return 0;"),
    "one-byte counter": ("{zeros, 8}, {p, 2}", "{zeros, 9}, {p + 1, 1}"),
    "least counter required": (
        SUM,
        SUM + """for (int c = 0; c < get(p, 2); c++) { uint8_t e[32]; put(head, c, 2);
        HASH(ground, {pk, 16}, {zeros, 48}, {adrs, 10}, {digest, 32}, {zeros, 8}, {head, 2});
        if (to_digits(e, ground) == 240) return 0; }""",
    ),
    "stateful trailing bytes ignored": (LENGTH, LENGTH.replace("!=", "<")),
    "stateless trailing bytes ignored": ("sig.n != 5777", "sig.n < 5777"),
    "depth taken from the length": (
        f"if ({LENGTH}) return 0;",
        "if (sig.n < 547 + width || sig.n > 4619 || "
        "(sig.n - 531 - width) % 16) return 0; depth = (sig.n - 531 - width) / 16;",
    ),
    "mode taken from the length": ("sig.p[0] == 255", "sig.n == 5777"),
    "depth 0 allowed": ("sig.p[0] == 255", "sig.p[0] == 255 && sig.n == 5777"),
    "long keys allowed": ("pk.n != 48", "pk.n < 48"),
    "zero stateful root refused": (KEY, KEY + "if (!memcmp(pk.p + 32, zeros, 16)) return 0;"),
    "context length wraps": ("if (ctx.n > 255) return 0;", ""),
    "255-byte context refused": ("ctx.n > 255", "ctx.n >= 255"),
    "context ignored": (KEY, KEY + "ctx.n = 0;"),
    "one-byte checksum": ("uint32_t checksum", "uint8_t checksum"),
    "32-bit hypertree index": ("uint64_t tree", "uint32_t tree"),
    "stateful root compared in 8 bytes": (SF, SF.replace("16)", "8)")),
    "stateless root compared in 8 bytes": (SL, SL.replace("16)", "8)")),
    "root compared as a string": (SF, "strncmp((char *)node, (char *)pk + 32, 16) == 0"),
    "root differences combined by XOR": (
        SF,
        "!(get(node, 8) ^ get(pk + 32, 8) ^ get(node + 8, 8) ^ get(pk + 40, 8))",
    ),
    "either root accepted": (SF, SF + " || " + SL),
    **{
        f"zero root returned on a wrong {name}": (
            check,
            check.replace("return 0", f"return !memcmp(pk + {root}, zeros, 16)"),
        )
        for name, check, root in [
            ("digit sum", SUM, 32),
            ("index", RANGE, 32),
            ("stateful length", f"if ({LENGTH}) return 0;", 32),
            ("stateless length", "if (sig.n != 5777) return 0;", 16),
        ]
    },
}


# Why the automatic changes that pass alter no result, by the pattern of their names.
WHY_C = {
    "The 64 bits are the same, and are written out, below 2^63 or made unsigned again": (
        r"\bint64_t (index;|x|get|tree)|\(int64_t\)1"
    ),
    "The value fits the narrower type": r"w1; u?int8_t w2|(: |\()(uint8_t (height|depth|j)|u?int8_t width) =",
    "The counter meets its bound exactly": r"for .*; [\w.]+ != \w+;",
    "The index takes eight bytes at every depth from 57 on": r"width = depth (< 63|< 65|<= 64)",
    "A digit sum is at most 480, below 240 + 256": r"uint8_t sum = to_digits",
    "The value is never beyond the bound": r"sig\.n <= 0|p\[0\] >= 255",
}
WHY_OURS = {
    "The value is never beyond the bound": r"signature\) <= 0:|height >= FXMSS_HEIGHT:",
    "The index takes eight bytes at every depth from 57 on": r"FXMSS_INDEX_BITS - 1",
    "The extra byte is never read": r"\[:\((SPHX_XMSS_SIGNATURE|FORS_DIGEST)_SIZE \+ 1\)\]",
    "Only the first ten bytes of this address are hashed": r"SF_WOTS_C_GRIND, (1, 0, 0|0, 1, 0|0, 0, 1)",
}
WHY_REFERENCE = {  # by line, column and new value
    reason: "|".join("^line %s: column %s, .* %s\\)?$" % tuple(re.escape(x) for x in at.split(":")) for at in places.split(", "))
    for reason, places in {
        "The value is never beyond the bound": (
            "1927:6:LtE, 1933:6:GtE, 1938:3:True, 1938:8:LtE LtE, 1938:8:LtE NotEq, 1938:8:-1, 1938:25:+ 1, "
            "1364:8:LtE, 1547:10:GtE, 87:40:GtE, 87:40:NotEq, 1120:8:GtE"
        ),
        "The branch is never reached, since a byte is at most 255": "1975:12:True",
        "A later check rejects the same inputs": "1940:5:False, 1967:5:False, 1940:12:- 1, 1940:63:+ 1",
        "The index takes eight bytes at every depth from 57 on": "1946:47:- 1",
        "From depth 64 on, every eight-byte index is in range": "1950:8:LtE, 1950:8:NotEq, 1950:21:+ 1",
        "The slice already ends where the data does": "1925:31:49, 1676:62:+ 1, 1113:47:+ 1",
        "The extra bytes or digits are never read": (
            "1349:28:3, 1349:30:+ 1, 1675:35:17, 1675:40:+ 1, 1529:57:+ 1, 1196:66:+ 1, 1196:61:2, 1581:25:+ 1, "
            "446:64:17, 1112:28:+ 1, 495:106:17, 702:28:+ 1"
        ),
        "The extra digit is zero, and no chain uses it": "849:48:+ 1",
        "The extra entry is empty, and adds nothing when the list is joined": "990:21:+ 1, 1531:19:+ 1, 816:21:+ 1",
        "The extra leading byte goes when the index is reduced to its width": "1583:30:- 1, 1585:30:- 1, 1585:49:- 1",
        "The first value is overwritten before it is read": "81:12:-1, 81:12:1, 702:23:-1, 702:23:1",
        "Reading a byte early leaves the digits the same": "87:57:7, 87:54:1",
        "The input always holds enough bits, so padding is never used": "88:39:LtE, 88:39:NotEq, 88:55:-1, 88:55:1",
    }.items()
}


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def passes_c(source):
    """For each set of tests, whether this C verifier gets every result right."""
    # A change can shift by the width of the type or more, which C leaves undefined. We reduce the shift count.
    source = re.sub(r"(\(\w+\)\d+) << depth", r"\1 << depth % (8 * sizeof(+\1))", source)
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(
            [*GCC, d + "/v"], input=source, text=True, check=True
        )
        return [
            subprocess.run(
                ["timeout", str(5 + len(s) // 200), d + "/v"],
                stdin=open(f"{WORK}/{i}.csv"),
                capture_output=True,
            ).returncode
            == 0
            for i, s in enumerate(SETS)
        ]


def overruns(source):
    """Whether AddressSanitizer stops this C verifier on verify.csv."""
    with tempfile.TemporaryDirectory() as d:
        flags = "-w -O0 -fwrapv -fsanitize=address -DSLACK=0 -xc - -lcrypto -o".split()
        subprocess.run(["gcc", *flags, d + "/v"], input=source, text=True, check=True)
        run = subprocess.run(d + "/v", stdin=open("verify.csv"), capture_output=True, text=True)
        assert run.returncode == 0 or "AddressSanitizer" in run.stderr, run.stdout
        return run.returncode != 0


def explain_c(names, caught):
    exact = dict(c_changes(EXACT, skip=BUFFERS))
    with multiprocessing.get_context("fork").Pool(4) as pool:
        over = [name for name, o in zip(names, pool.map(overruns, [exact[name] for name in names], 1)) if o]
    print(f"    Overruns a buffer, and passes because of the spare bytes: {len(over)}", *over, sep="\n      ")
    explain([name for name in names if name not in over], WHY_C, "    ", caught)


def passes_python(mutant):
    """The same, for the Python verifier with one function replaced."""
    name, code = mutant
    original, results = getattr(S, name), []
    exec(code, vars(S))
    for tests in SETS:
        try:
            results.append(all(S.shrincs_verify(m, s, c, k) == valid for k, m, c, s, valid in tests))
        except Exception:
            results.append(False)
    setattr(S, name, original)
    return results


def read(path):
    return [
        (
            *(bytes.fromhex(r[c]) for c in ("pubkey", "message", "ctx", "signature")),
            r.get("result", "TRUE") == "TRUE",
        )
        for r in csv.DictReader(open(path))
    ]


def specification_vectors():
    """Generates the specification's vectors, and checks them against its fingerprint."""
    subprocess.run(
        [sys.executable, "-B", "-m", "tools.gen_test_vectors"],
        cwd=WORK,
        env={**os.environ, "PYTHONPATH": BIP},
        check=True,
    )
    name = "/vectors/signatures_valid.csv"
    assert open(WORK + name + ".fp").read() == open(BIP + name + ".fp").read()
    return read(WORK + name)


def specification_test_calls():
    """Runs the specification's tests, and records each call that they make to the verifier."""
    calls, original = [], S.shrincs_verify

    def record(message, signature, ctx, pubkey):
        calls.append((pubkey, message, ctx, signature, original(message, signature, ctx, pubkey)))
        return calls[-1][-1]

    S.shrincs_verify = record
    assert (
        unittest.TextTestRunner(io.StringIO())
        .run(unittest.TestLoader().discover(BIP + "/tests", top_level_dir=BIP))
        .wasSuccessful()
    )
    S.shrincs_verify = original
    return calls


def start_weakened_tests():
    """Runs the specification's own tests on a copy whose verifier, but not its signer, has three faults."""
    assert hashlib.sha256(PY.encode()).hexdigest().startswith("37fd6d8a771bafaf"), "SHRINCS_BIP is not at the pinned commit"
    lines = PY.split("\n")
    # Each row puts new text at columns start to end - 1, from 0: no digit-sum check, no index range check, a 32-bit index.
    for line, start, end, new in (984, 12, 29, "unchecked"), (1950, 41, 68, "False"), (1947, 63, 63, " % 2**32"):
        lines[line - 1] = lines[line - 1][:start] + new + lines[line - 1][end:]
    lines.append("unchecked = lambda s, m, h, i, c: base_2b(H_grind(s, WotsCGrind(h, i), m, c), 4, 32)\n")
    shutil.copytree(BIP, WORK + "/weak")
    with open(WORK + "/weak/impl/shrincs.py", "w") as f:
        f.write("\n".join(lines))
    return subprocess.Popen(
        [sys.executable, *"-m unittest discover -s tests -t .".split()],
        cwd=WORK + "/weak",
        stderr=subprocess.PIPE,
        text=True,
    )


def report(title, mutants, passes, explain):
    with multiprocessing.get_context("fork").Pool(4) as pool:
        results = pool.map(passes, [m for _, m in mutants], 1)
    having = lambda want: [name for (name, _), r in zip(mutants, results) if r[-len(want) :] == want]
    if not BIP:
        print(f"\n{title}: {len(mutants)}. Passing verify.csv: {len(having([True]))}")
        return explain(having([True]), having([False]))
    print(
        f"\n{title}: {len(mutants)}. Passing the specification's vectors, its tests, and verify.csv:",
        *map(sum, zip(*results)),
    )
    for heading, want in [
        ("Caught only by verify.csv", [True, False]),
        ("Caught only by the specification's tests", [False, True]),
    ]:
        print(f"  {heading}: {len(having(want))}", *having(want), sep="\n    ", flush=True)
    print(f"  Caught by neither: {len(having([True, True]))}")
    explain(having([True, True]), having([False]))


with tempfile.TemporaryDirectory() as WORK:
    named = {"verify.csv": read("verify.csv")}
    if BIP:
        weakened = start_weakened_tests()
        vectors = specification_vectors()
        calls = specification_test_calls()
        named = {"The specification's vectors": vectors, "With its tests' calls": vectors + calls, **named}
    SETS = list(named.values())
    for i, (name, tests) in enumerate(named.items()):
        print(f"{name}: {len(tests)}, of which {sum(t[4] for t in tests)} valid")
        with open(f"{WORK}/{i}.csv", "w") as f:
            f.writelines(["header\n"] + [",".join(x.hex() for x in t[:4]) + f",{t[4]}\n" for t in tests])
    assert all(passes_c(C)) and not overruns(EXACT)
    if BIP:
        print("verify.c agrees with the reference verifier on all of them.")
        log = weakened.communicate()[1]
        print(
            "The specification's tests, with no digit-sum check, no index range check and a 32-bit index:",
            re.search(r"Ran \d+ tests", log)[0].lower() + ",",
            log.split("\n")[-2],
        )
    else:
        assert all(S.shrincs_verify(m, s, c, k) == valid for k, m, c, s, valid in SETS[0])
        print("verify.c and shrincs.py get every result right.")
    # Without the digit-sum check, a forger needs a digest with no digit below the signed one.
    samples = ([int(c, 16) for c in hashlib.sha256(b"%d" % i).hexdigest()[:32]] for i in range(400_000))
    costs = [sum(math.log2(16 / (16 - x)) for x in d) for d in samples if sum(d) == 240]
    print(
        f"Median work to forge from one signature without the digit-sum check: 2^{statistics.median(costs):.1f}"
    )
    report(
        "Faults written by hand",
        [(name, replace_once(C, *change)) for name, change in BY_HAND.items()],
        passes_c,
        lambda names, _: explain(names, {}),
    )
    report("Automatic changes to verify.c", list(c_changes(C, skip=BUFFERS)), passes_c, explain_c)
    report(
        f"Automatic changes to {'the reference verifier' if BIP else 'shrincs.py'}",
        list(python_changes(PY, ["shrincs_verify"], vars(S), quote=not BIP)),
        passes_python,
        lambda names, caught: explain(names, WHY_REFERENCE if BIP else WHY_OURS, "    ", caught),
    )
