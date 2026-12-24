"""Time the prototype and plain recursion on one core, and print the medians that Section J quotes.

Build seal/, ../../shared/escrow-ledger-seal (both with --features w512) and ../../shared/blake3-proof first.
Run it pinned to one idle core, for example with: taskset -c 2 python3 timings.py
"""
import os
import re
import subprocess
import sys
from statistics import median

RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 3
LEDGER = "../../shared/escrow-ledger-seal/target/release/"
DEMO = "seal/target/release/"
PLAIN = "../../shared/blake3-proof/target/release/"
LEVELS = "19 16 6,2,22,0,5,5,20,0,4,7,18,0 2 1"
LEAF = "11,49,1,1,8,0,512,6,12,48,18,4,12,28,19"
WIDE = "15,51,1,0,0,0,400,6,12,106,18,4,11,54,18,4,10,35,15"
TREE = (f"{LEAF} 2:1:0:2:16:{WIDE} 3:2:1:2:8:{WIDE} 4:2:1:2:1:12,52,1,0,0,0,404,6,15,33,24,5,15,20,22 "
        "8:4:0:3:1:11,52,1,0,0,1,344,6,18,21,24,4,17,17,21")
SKIP = {"SKIP": "2,60,146,4,74,10,10,7,7,6,6,6,6,6,6:2", "SLACK": "14"}


def run(command, env={}):
    """Output and peak memory in MB of each run."""
    outs = []
    for _ in range(RUNS):
        p = subprocess.Popen(command.split(), stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                             env={**os.environ, "RAYON_NUM_THREADS": "1", **env})
        text = p.stdout.read()
        _, status, use = os.wait4(p.pid, 0)
        assert status == 0, command
        outs.append((text, use.ru_maxrss / 1000))
    return outs


def mid(outs, pattern, index=0):
    """Median over the runs of match number index."""
    return median(float(re.findall(pattern, text)[index]) for text, _ in outs)


def peak(outs):
    return median(m for _, m in outs)


cpu = re.search(r"model name\s*: (.*)", open("/proc/cpuinfo").read()).group(1)
print(f"{cpu}, one core, medians of {RUNS} runs")

for name, args in (("registered key, TurboSHAKE128 pads", "0 42"), ("registered key, TurboSHAKE256 pads", "0 34"),
                   ("key per proof, TurboSHAKE256 pads", "1 34")):
    leaf = run(f"{LEDGER}leaf {args} 0 65535 90 18 2 5")
    seal = run(f"{LEDGER}seal {args} 0 65535 90 4 1 0 {LEVELS}")
    calls, grind = mid(leaf, r"sealcalls (\d+)"), mid(leaf, r"grind ns/try (\d+)")
    second = mid(seal, r"total ([\d.]+)", 1)
    print(f"\nprototype, {name}")
    print(f"  upload {mid(leaf, r'KB total (\d+)'):.0f} kB, wallet {mid(leaf, r'no grind. ([\d.]+)'):.0f} ms and "
          f"{peak(leaf):.0f} MB, grind of 22 bits {grind * 2**22 / 1e9:.2f} s at {grind:.0f} ns per try")
    print(f"  aggregator per wallet proof {second:.1f} ms (first proof of a run "
          f"{mid(seal, r'total ([\d.]+)'):.1f}), {1000 * second / calls:.0f} us for each of {calls:.0f} "
          f"proved calls, {peak(seal) / 128:.0f} MB")
    part = [median(float(re.findall(r"finish\] \[(.*?)\]", text)[1].split(",")[i]) for text, _ in seal)
            for i in range(11)]
    table = 16 * (mid(seal, r" V (\d+)") + mid(seal, r" vb (\d+)"))
    print(f"  of which admission {part[0]:.1f} ms, first commitment {part[1]:.1f} ms for {table / 1e6:.2f} MB, or "
          f"{1e6 * mid(seal, r'D1 commit ([\d.]+)', 1) / (4 * table):.1f} ns per encoded byte, and checks (C1) to (C4) "
          f"with their sumchecks {part[6] + part[7] + part[9]:.1f} ms")
    print(f"  block proof for 128: {mid(seal, r'seal (\d+) B') / 1000:.0f} kB, verified in "
          f"{mid(seal, r'alg ([\d.]+) back', 1) + mid(seal, r'back ([\d.]+)', 1):.1f} ms and "
          f"{1000 * mid(seal, r'rec ([\d.]+) alg', 1) / 128:.0f} us per record")

reg = run(DEMO + "tests")
grind = mid(reg, r"grind ns/try (\d+)")
print(f"\nregistration: {mid(reg, r'registration bytes (\d+)'):.0f} bytes, proved in "
      f"{mid(reg, r'prove ([\d.]+)'):.1f} ms and a grind of 22 bits in {grind * 2**22 / 1e9:.2f} s, "
      f"verified in {mid(reg, r'verify ([\d.]+)'):.1f} ms")

pay, tree = run(PLAIN + "bench S 2 2 auto", SKIP), run(f"{PLAIN}aggregate {TREE}")
ms = [mid(tree, r"prove (\d+) ms", i) for i in range(5)]
print("\nplain recursion")
print(f"  the payment's wallet proof: {mid(pay, r'calls (\d+) '):.0f} calls, {mid(pay, r'(\d+) B, verify') / 1000:.0f} kB, "
      f"proved in {mid(pay, r'prove (\d+) ms'):.0f} ms and {peak(pay):.0f} MB, "
      f"verified in {mid(pay, r'verify ([\d.]+) ms'):.1f} ms")
for i, name in enumerate(("16 to 1", "8 to 1", "8 to 1", "first wrap", "second wrap")):
    size = mid(tree, r"bytes (\d+)", i) + mid(tree, r"acc (\d+)", i)
    print(f"  {name}: {ms[i]:.0f} ms, {size / 1000:.0f} kB, verified in {mid(tree, r'verify ([\d.]+) ms', i):.1f} ms")
merged = (64 * ms[0] + 8 * ms[1] + ms[2]) / 1024
print(f"  per wallet proof in a tree of 1,024: {merged:.1f} ms, and {(ms[3] + ms[4]) / 1024:.1f} ms for the wraps")
