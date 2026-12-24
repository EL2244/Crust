#!/usr/bin/env python3
"""native.py KERNEL.s CASES.json: assembles a kernel with its registers allocated and runs the stored cases. Needs nothing of the generator."""
import ctypes
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

CALL = """
	.text
	.globl call_kernel
call_kernel:
	pushq %rbx; pushq %rbp; pushq %r12; pushq %r13; pushq %r14; pushq %r15
	subq $8, %rsp
	stmxcsr (%rsp)
	movl $0x1fbf, 4(%rsp)
	ldmxcsr 4(%rsp)
	call NAME
	ldmxcsr (%rsp)
	addq $8, %rsp
	popq %r15; popq %r14; popq %r13; popq %r12; popq %rbp; popq %rbx
	ret
"""


def load(text, keep=None, mxcsr="0x1fbf"):
    name = re.search(r"#@ func (\w+)", text).group(1)
    with tempfile.TemporaryDirectory() as d:
        open(d + "/k.s", "w").write(CALL.replace("NAME", name).replace("0x1fbf", mxcsr) + text + '\t.section .note.GNU-stack,"",@progbits\n')
        subprocess.run([os.environ.get("CC", "cc"), "-shared", "-o", d + "/k.so", d + "/k.s"], check=True)
        if keep:
            shutil.copy(d + "/k.so", keep)
        return ctypes.CDLL(d + "/k.so").call_kernel


def wrong(text, cases, keep=None):
    """The number of cases whose results differ from the stored words."""
    f, bad = load(text, keep), 0
    for c in cases["cases"]:
        n = cases["words"]
        raw = (ctypes.c_uint64 * (n + 8))()
        skip = -ctypes.addressof(raw) % 64 // 8
        for i, w in enumerate(c["in"]):
            raw[skip + i] = w
        f(ctypes.c_void_p(ctypes.addressof(raw) + 8 * skip), ctypes.c_long(c["turns"]))
        bad += any(w is not None and raw[skip + i] != w for i, w in enumerate(c["out"]))
    return bad


def traps(text, cases, turns=300):
    """Whether a long run with the exceptions unmasked (all but rounding) meets a subnormal, infinite or invalid double."""
    f, pid = load(text, None, "0x1020"), os.fork()
    if pid == 0:
        for c in cases["cases"]:
            raw = (ctypes.c_uint64 * (cases["words"] + 8))()
            skip = -ctypes.addressof(raw) % 64 // 8
            raw[skip:skip + len(c["in"])] = c["in"]
            f(ctypes.c_void_p(ctypes.addressof(raw) + 8 * skip), ctypes.c_long(turns))
        os._exit(0)
    return os.waitpid(pid, 0)[1] != 0


if __name__ == "__main__":
    n = wrong(open(sys.argv[1]).read(), json.load(open(sys.argv[2])))
    print("wrong in %d cases" % n if n else "right")
    sys.exit(bool(n))
