"""The time for one piece of a value modulo 2^n, which the counts of work on seeds take as a unit (proofs/serac.md, section 6).

Run:  python3 ring_piece_times.py           (a few seconds; it needs a C compiler)
      python3 ring_piece_times.py --time    times the kernel on this machine and writes _ring_piece_times.txt

A point of such a value lies in a Galois ring with five to eight coordinates, so each piece from a seed is multiplied by each coordinate of
a weight and added to a plane. A residue modulo q or P takes one product in a wider word. The kernel is a plain loop on 1,280 pieces that stand in memory, on one core, and it draws no stream.
The default run tests the kernel against exact sums, reads the stored times and sets them beside the units of moulin_cores_costs.py.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from statistics import median

HERE, bad = Path(__file__).resolve().parent, []
STORED, FLAGS, ROUNDS, RUNS = HERE / "_ring_piece_times.txt", ["-O3", "-march=native"], 200000, 9


def stored():
    """Median nanoseconds by coordinates and bits."""
    rows = [x.split() for x in STORED.read_text().splitlines() if x[0].isdigit()]
    return {(int(w), int(b)): median(map(float, t)) for w, b, *t in rows}


def units():
    """The units of moulin_cores_costs.py, whose 7,000 bits of stream stand for 42 pieces of 64 bits on eight coordinates, and 1 and 4 ns for residues."""
    from _cores import AES
    text = (HERE / "moulin_cores_costs.py").read_text()
    a, b, c, d = map(float, re.search(r"times = \(4 \* ([\d.]+) \+ 2.2 \* ([\d.]+) if .* else 4 \* ([\d.]+) \+ 2.2 \* ([\d.]+)\)", text).groups())
    return {(8, 16): a, (8, 32): b, (5, 16): c, (5, 32): d, (8, 64): int(re.search(r"\+ 49 \+ (\d+)\)", text)[1]) / AES / 42 * 1e9, (1, 23): 1.0, (1, 49): 4.0}


def exact(w, bits, rounds, used):
    """The sum that the kernel prints, over the first planes. One plane holds residues, whose sums are wider and lose their low bits."""
    piece, top, low = {23: (23, 64, 16), 49: (64, 128, 32)}.get(bits, (bits, bits, 0))
    s, step = 1, lambda s: (s * 6364136223846793005 + 1442695040888963407) % 2 ** 64
    x, planes = [], [[0] * 1280 for _ in range(w)]
    for _ in range(1280):
        s = step(s)
        x.append(s >> 64 - piece)
    for r in range(rounds):
        for k in range(w):
            s = step(s)
            planes[k] = [(p + (s >> 64 - bits) * v) % 2 ** top for p, v in zip(planes[k], x)]
        x[r % 1280] ^= s >> 64 - piece
    return sum(p >> low for plane in planes[:used] for p in plane) % 2 ** 64


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        subprocess.run(["cc", *FLAGS, "-o", folder + "/k", str(HERE / "_ring_piece_times.c")], check=True)
        run = lambda rounds: [x.split() for x in subprocess.run([folder + "/k", str(rounds)], capture_output=True, text=True, check=True).stdout.splitlines()]
        if "--time" in sys.argv:
            runs = [run(ROUNDS) for _ in range(RUNS)]
            name = next(x.split(":")[1].strip() for x in Path("/proc/cpuinfo").read_text().splitlines() if x.startswith("model name"))
            cc = subprocess.run(["cc", "--version"], capture_output=True, text=True).stdout.splitlines()[0]
            head = f"# python3 ring_piece_times.py --time\n# {name}; {cc}, {' '.join(FLAGS)}; coordinates, bits, and ns for a piece in {RUNS} runs of {ROUNDS} rounds\n"
            STORED.write_text(head + "".join(f"{x[0][0]} {x[0][1]} {' '.join(y[2] for y in x)}\n" for x in zip(*runs)))
        got = run(12)
    check("the kernel gives the exact sums on all eleven sizes", all(int(x[3]) == exact(int(x[0]), int(x[1]), 12, 8) for x in got) and len(got) == 11)
    check("control: with one coordinate left out no sum is met", all(int(x[3]) != exact(int(x[0]), int(x[1]), 12, int(x[0]) - 1) for x in got))
    print(STORED.read_text().splitlines()[1][2:])
    times, unit = stored(), units()
    for w in (5, 6, 8):
        print(f"   {w} coordinates, medians on 16, 32 and 64 bits:", ", ".join("%.2f" % times[w, b] for b in (16, 32, 64)),
              "| units of the counts:", ", ".join("%.2f" % unit[w, b] if (w, b) in unit else "-" for b in (16, 32, 64)))
    print("   residues modulo q and P: %.2f, %.2f | units: %.2f, %.2f" % (times[1, 23], times[1, 49], unit[1, 23], unit[1, 49]))
    print("   measured over unit: %.2f to %.2f" % (min(times[k] / unit[k] for k in unit), max(times[k] / unit[k] for k in unit)))
    sys.exit(1 if bad else 0)
