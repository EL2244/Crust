#!/usr/bin/env python3
"""Compare our FAEST with version 3.0.3 of the reference code (Appendix J, Chapter 17).

    git clone https://github.com/faest-sign/faest-ref && cd faest-ref
    git checkout cd6593aea15b0c0cee8ce7562f1b770dca37570b
    meson setup build --buildtype=release && ninja -C build
    python3 reference.py path/to/faest-ref > reference.out

The reference signs the inputs of test.c's known answers and of further random cases, and every
byte is compared. It also verifies our signatures made with the second valid counter.
"""

import contextlib
import ctypes
import hashlib
import platform
import random
import re
import subprocess
import sys
import tempfile
from ctypes import byref, c_size_t, create_string_buffer as buffer
from pathlib import Path

import crt
from params import STANDARD

CASES = 250
source = Path(__file__).resolve().parent
theirs = ctypes.CDLL(str(Path(sys.argv[1]).resolve() / "build" / "libfaest.so"))
SIGNER = """
static int skip;
#include "voleith.h"
static scheme *s;
int setup(int em, int tau, int grind, int t_open) {
  if (!s) primitives_init(), relations_init();
  return (s = scheme_new(RELATIONS + em, tau, grind, t_open))->size;
}
void our_sign(u8 *sig, u8 *key, const u8 *k, const u8 *msg, int len, const u8 *rho, int skipped) {
  witness w = {0};
  s->rel->run(s->rel->em, &w, k, key), skip = skipped, sign(s, sig, &w, key, (span){msg, len}, rho, 0);
}
int our_verify(const u8 *sig, const u8 *key, const u8 *msg, int len) { return verify(s, sig, key, (span){msg, len}); }
"""


def their(name, suffix):
    return getattr(theirs, f"{name.lower().replace('-', '_')}_{suffix}")


def their_sign(name, k, x, msg, rho):
    out, length = buffer(1 << 15), c_size_t(1 << 15)
    arguments = x + k, msg, c_size_t(len(msg)), rho, c_size_t(16), out, byref(length)
    assert their(name, "sign_with_randomness")(*arguments) == 0
    return out.raw[: length.value]


def their_verify(name, key, msg, sig):
    return their(name, "verify")(key, msg, c_size_t(len(msg)), sig, c_size_t(len(sig))) == 0


def our_sign(k, x, msg, rho, skip=0):
    sig, key = buffer(1 << 15), buffer(x, 96)
    ours.our_sign(sig, key, k, msg, len(msg), rho, skip)
    return sig.raw[:size], key.raw[:32]


text = (source / "test.c").read_text().split("vectors[12] = {")[1].split("};")[0]
known = [bytes.fromhex(re.sub(r'[^0-9a-f]', "", v)) for v in text.split('",')]
fresh = random.Random(2)

with tempfile.TemporaryDirectory() as tmp, contextlib.chdir(tmp):
    before, after = (source / "voleith.h").read_text().split(") return ctr + l;")
    Path("voleith.h").write_text(before + " && !skip--) return ctr + l;" + after)
    Path("signer.c").write_text(SIGNER)
    flags = "-maes -mpclmul -mavx2" if platform.machine() == "x86_64" else "-DPORTABLE"
    subprocess.run([*f"gcc -O2 {flags} -shared -fPIC signer.c -o signer.so -I".split(), source], check=True)
    ours = ctypes.CDLL("./signer.so")
    crt.write(11, 7), crt.write(17, 8)
    print(f"{'':16}{'known answers':>16}{'same bytes':>16}{'both reject':>16}{'next counter':>16}")
    for n, (name, (relation, *parameters)) in enumerate(STANDARD.items()):
        size = ours.setup(relation == "em", *parameters)
        answers = same = rejected = second = 0
        for v in known[3 * n : 3 * n + 3]:
            k, x, rho, digest, msg = v[:16], v[16:32], v[32:48], v[48:56], v[56:]
            sig = their_sign(name, k, x, msg, rho)
            answers += hashlib.shake_128(sig).digest(8) == digest and sig == our_sign(k, x, msg, rho)[0]
        for i in range(CASES):
            k, x, msg = fresh.randbytes(16), fresh.randbytes(16), fresh.randbytes(fresh.randrange(400))
            k, rho = bytes([k[0] & ~(1 + i % 2)]) + k[1:], fresh.randbytes(16) if i % 5 else bytes(16)
            sig, key = our_sign(k, x, msg, rho)
            same += sig == their_sign(name, k, x, msg, rho)
            bad, at = bytearray(sig), fresh.randrange(8 * size)
            bad[at // 8] ^= 1 << at % 8
            rejected += not their_verify(name, key, msg, bytes(bad)) and not ours.our_verify(bytes(bad), key, msg, len(msg))
            other = our_sign(k, x, msg, rho, 1)[0]
            second += other != sig and their_verify(name, key, msg, other)
        print(f"{name:16}{answers:>11} of 3" + "".join(f"{c:>9} of {CASES}" for c in (same, rejected, second)))
print(
    "\n'both reject' flips one random bit of a signature. 'next counter' counts signatures of ours, made with\n"
    "the second valid counter, that the reference accepts."
)
