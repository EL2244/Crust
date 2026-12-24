#!/usr/bin/env python3
"""Further changes to verify.c, of kinds that faults.py does not make, run against the vectors (Chapter 14).

Operators are exchanged, masks and hash inputs dropped, integers and lengths narrowed, the roots
compared in part, and checks made only in some cases. A crash or timeout counts as caught. Each
change that passes is listed under the reason in WHY that covers it, and any other is an error.

    python3 wider.py    (about a minute; needs GCC and OpenSSL)
"""

import multiprocessing
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from changes import OPERATORS, c_changes, explain

C = open("verify.c").read()


def comparisons(text):
    root = re.search(r"pk \+ (\d+)", text)[1]
    high, low = f"get(node, 8), get(pk + {root}, 8)", f"get(node + 8, 8), get(pk + {root} + 8, 8)"
    loop = "({{int s = 0; for (int i = 0; i < 16; i++) s {}; s == 0;}})".format
    return [
        *(
            f"!(memcmp(node, pk + {root}, {a}) | memcmp(node + {a + 4}, pk + {root} + {a + 4}, {12 - a}))"
            for a in (0, 4, 8, 12)
        ),
        high.replace("), ", ") - ") + " + " + low.replace("), ", ") - ") + " == 0",
        high.replace("), ", ") == ") + " || " + low.replace("), ", ") == "),
        f"memcmp(node, pk + {root}, 16) <= 0",
        f"memcmp(node, pk + {root}, 16) >= 0",
        loop(f"+= node[i] - pk[{root} + i]"),
        loop(f"|= (node[i] ^ pk[{root} + i]) & 127"),
        loop(f"|= (node[i] ^ pk[{root} + i]) & 254"),
    ]


RULES = [
    OPERATORS,
    (r" % [^;,]*(?=;)| & \d+|, \{[^{}]*\}(?=[,)])|, (ctx|msg)(?=[,)])", lambda t: [""]),
    (r"uint(32|64)_t", lambda t: ["uint16_t", "int16_t", "int32_t"]),
    (r"size_t", lambda t: ["uint8_t", "uint16_t"]),
    (r"\b(sig|pk|ctx)\.n\b", lambda t: [f"({kind}){t}" for kind in ("uint8_t", "int8_t", "uint16_t")]),
    (r"memcmp\(node, pk \+ \d+, 16\) == 0", comparisons),
]
SUM, KEY, LENGTH, RANGE = "sum != 240", "pk.n != 48", "sig.n != 5777", "index >= (uint64_t)1 << depth"
BY_HAND = [
    *((SUM, new) for new in ("sum % 16", "sum / 2 != 120", "sum / 4 != 60", "sum < 232 || sum > 248")),
    *((SUM, f"{SUM} && {case}") for case in ("depth == 1", "depth < 64", "get(p, 2)")),
    *(("ctx.n > 255", f"ctx.n > 255 && sig.n && sig.p[0] {test} 255") for test in ("==", "!=")),
    (KEY, "pk.n < 48 || pk.n % 16"),
    (KEY, KEY + " && pk.n != 64"),
    (KEY, KEY + " || msg.n > 1024"),
    (KEY, KEY + " || (msg.n > 256 && sig.p[0] == 255)"),
    (KEY, KEY + " || (!memcmp(pk.p + 16, pk.p + 32, 16) && sig.p[0] == 255)"),
    (LENGTH, "sig.n < 5777 || sig.n % 16 != 1"),
    (LENGTH, LENGTH + " && !(sig.n == 5778 && sig.p[5777])"),
    (LENGTH, LENGTH + " || !memcmp(sig.p + 1, zeros, 16)"),
    (RANGE, "(index >> depth & 1)"),
    (RANGE, "index >> depth >> 1"),
    ("depth < 64 &&", "depth < 32 &&"),
]
WHY = {
    "The value fits the narrower type": (
        r"\b(u?int16_t (w[12]|to_digits|sum|key|checksum|height|depth|width|j)|uint16_t n|d, uint8_t n"
        r"|int32_t (w\d|to_digits|sum|leaf|key|checksum|height|depth|width|j))\b"
    ),
    "The context is already known to have at most 255 bytes": r"put\(head, (ctx\.n,|\()",
    "No valid signature's length is a multiple of 256": r"sig\.n == 0",
    "The low byte is zero after the shift": r"x << 8 \^",
}


def changes():
    yield from c_changes(C, RULES)
    for old, new in BY_HAND:
        assert C.count(old) == 1, old
        yield new, C.replace(old, new)


def passes(source):
    """How many of the two files in turn this verifier gets right, or None if it does not compile."""
    with tempfile.TemporaryDirectory() as d:
        command = ["gcc", "-w", "-O1", "-xc", "-", "-lcrypto", "-o", d + "/v"]
        if subprocess.run(command, input=source, text=True, capture_output=True).returncode:
            return None
        for n, name in enumerate(["verify.csv", "verify_long.csv"]):
            if subprocess.run(["timeout", "5", d + "/v"], stdin=open(name), capture_output=True).returncode:
                return n
        return 2


names, sources = zip(*changes())
with multiprocessing.get_context("fork").Pool(4) as pool:
    results = pool.map(passes, sources, 1)
long, left = ([name for name, result in zip(names, results) if result == n] for n in (1, 2))
print(f"{len(names) - results.count(None)} changes compile, and {len(long) + len(left)} pass verify.csv")
print(f"  Caught by verify_long.csv: {len(long)}", *long, sep="\n    ")
explain(left, WHY, caught=[name for name, result in zip(names, results) if result in (0, 1)])
