#!/usr/bin/env python3
"""count.py SMALL: bytes and vector operations that the shared assembly executes in its IFMA and AVX2 code. SMALL is the folder code/small.

listing.py says what an operation is. Needs numpy, binutils, a C compiler and a processor with AVX-512 IFMA and VBMI2."""
import functools, glob, os, sys, tempfile
import numpy as np
from listing import listing, run

small = sys.argv[1]
IFMA, MULX, AVX2, PACED, WIDE, SPACED, SHORT, MIXED, NARROW, ROUTINES = 1, 2, 32, 64, 128, 512, 1024, 8192, 16384, 65536  # c/fastp.h
WORDS = {  # the backends without routines, and the feature words of c/cpu.c (Zen 2 differs from Zen 3 in ECDH on P-384, which it runs in general registers)
    "ifma": IFMA | MULX, "ifma, 512 bits": IFMA | MULX | WIDE, "ifma128": IFMA | MULX | NARROW, "avx2": MULX | AVX2,
    "Ice Lake": IFMA | MULX | ROUTINES, "Sapphire Rapids": IFMA | MULX | ROUTINES | SPACED | PACED, "Emerald Rapids": IFMA | MULX | ROUTINES | SPACED | MIXED,
    "Granite Rapids": IFMA | MULX | ROUTINES | SPACED | SHORT, "Zen 3": MULX | ROUTINES | AVX2,
    "Zen 4": IFMA | MULX | ROUTINES | AVX2, "Zen 5": IFMA | MULX | ROUTINES | AVX2 | WIDE}

with tempfile.TemporaryDirectory() as t:
    here = os.path.dirname(os.path.abspath(__file__))
    run("cc", "-O2", "-static", "-mno-red-zone", "-D_DEFAULT_SOURCE", "-I" + small + "/c", here + "/step.c", *sorted(glob.glob(small + "/c/*.c")),
        small + "/asm/machine_x86_64.S", "-o", t + "/step")
    at, size, what, name, masked, symbol = listing(t + "/step")

    @functools.cache
    def trace(call, bits, word):
        run(t + "/step", call, str(bits), str(WORDS[word]), t + "/trace")
        rip = np.fromfile(t + "/trace", dtype=np.uint64).astype(np.int64)
        i = np.searchsorted(at, rip); assert (at[i] == rip).all()
        return i

    def routine(i, label):
        """from the label to the next return"""
        a = np.flatnonzero(at[i] == symbol[label])[0]
        return i[a:a + 1 + np.flatnonzero(name[i[a:]] == "ret")[0]]

    def turn(i, label):
        """one turn of the loop that starts at the label: the shortest way from a visit to the next"""
        visits = np.flatnonzero(at[i] == symbol[label]); k = np.diff(visits).argmin()
        return i[visits[k]:visits[k + 1]]

    # Ice Lake: at 512 bits two ports, shifts on one of them; below, three ports, two of which multiply, shift and add in floating point
    def row(label, i, wide=False):
        n = [(what[i] == k).sum() for k in range(5)]; o = sum(n[1:])
        bound = max(o / 2, n[3]) if wide else max(o / 3, sum(n[2:]) / 2)
        print(f"{label:66}{len(i):13}{size[i].sum():8}{o:11}{n[2]:12}{n[3]:7}{(masked[i] & (what[i] > 0)).sum():7}{(what[i] < 0).sum():5}{bound:7.1f}{size[i].sum() / o:10.1f}")

    print("Multiplications and loops. masked: operations under a mask; idle: moves of a register to itself; bound: by the ports of Ice Lake, in cycles")
    print(f"{'':66}{'instructions':>13}{'bytes':>8}{'operations':>11}{'multiplying':>12}{'shifts':>7}{'masked':>7}{'idle':>5}{'bound':>7}{'bytes/op':>10}")
    for b in (384, 521):
        four, eight, two = (trace("ecdh", b, w) for w in ("ifma", "ifma, 512 bits", "ifma128"))
        row(f"P-{b} ifma, shared body of the multiplication", routine(four, f"Lifma{b}product4"))
        row(f"P-{b} ifma, four multiplications", turn(four, f"Lifma{b}mul4_block"))
        row(f"P-{b} ifma, eight multiplications in 512 bits", turn(eight, f"Lifma{b}mul8_block"), True)
        row(f"P-{b} ifma, doubling in the slope plane", turn(four, f"Lifma{b}twice_loop"))
        row(f"P-{b} ifma, doubling in the slope plane in 512 bits", turn(eight, f"Lifma{b}twice8_loop"), True)
        row(f"P-{b} ifma, column step", turn(four, f"Lifma{b}step_loop"))
        row(f"P-{b} ifma, column step in 512 bits", turn(eight, f"Lifma{b}step8_loop"), True)
        row(f"P-{b} ifma128, two multiplications", turn(two, f"Lifma128{b}mul_block"))
        row(f"P-{b} ifma128, two squarings", turn(two, f"Lifma128{b}sqr_block"))
        row(f"P-{b} ifma128, doubling in the slope plane", turn(two, f"Lifma128{b}twice_loop"))
        row(f"P-{b} ifma128, column step", turn(two, f"Lifma128{b}step_loop"))
    row("P-521 ifma, shared body of the squaring", routine(trace("ecdh", 521, "ifma"), "Lifma521square4"))
    for b in (384, 521):
        four = trace("ecdh", b, "avx2")
        row(f"P-{b} avx2, four multiplications", turn(four, f"Lavx2{b}mul_four"))
        row(f"P-{b} avx2, doubling in the slope plane", turn(four, f"Lavx2{b}twice_loop"))
        row(f"P-{b} avx2, column step", turn(four, f"Lavx2{b}step_loop"))
    row("P-384 routine for [k]P, doubling in the slope plane", turn(trace("ecdh", 384, "Sapphire Rapids"), "Ltimes384plane_loop"))
    row("P-384 routine for [k]P, doubling across lanes", turn(trace("ecdh", 384, "Sapphire Rapids"), "Ltimes384double_loop"))
    row("P-521 routine for [k]P, doubling across lanes", turn(trace("ecdh", 521, "Sapphire Rapids"), "Lifma521double_loop"))
    row("P-521 routine for [k]P in AVX2, four multiplications", routine(trace("ecdh", 521, "Zen 3"), "Lavx2lanes521mul"))
    row("P-384 routines in floating point, four multiplications", routine(trace("verify", 384, "Zen 3"), "Lopen384mul"))
    print("\nWhole calls, by the feature word of a backend without routines or of a core")
    print(f"{'':34}{'instructions':>13}{'bytes':>10}{'operations':>11}{'bytes per operation':>21}")
    for call in ("ecdh", "key"):
        for word in WORDS:
            for b in (384, 521):
                i = trace(call, b, word); o = (what[i] > 0).sum()
                print(f"{call + ', P-' + str(b) + ', ' + word:34}{len(i):13}{size[i].sum():10}{o:11}{size[i].sum() / o:21.1f}")
