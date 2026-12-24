#!/usr/bin/env python3
"""controls.py CPUS CTGO: two checks with the controls of the Go sampler.  The calibration has to time the first record of a table, although the others
return early, and the finer test has to flag branch_rare, in which one secret in 32 is always late, without leaving out a process."""
import json, os, random, re, statistics, struct, subprocess, sys, tempfile

cpus, sampler = sys.argv[1:]
run = lambda *c: subprocess.run(c, stdout=subprocess.PIPE, text=True).stdout
r, n = random.Random(1), max(4, len(cpus.split(",")))


def call(first, others):
    """The calibrated time of a call, in five processes, with these values of byte 22."""
    records = [b"\0" + r.randbytes(22) + bytes([others if i else first]) + r.randbytes(25) for i in range(64)]
    open(f"{scratch}/table", "wb").write(struct.pack("<II", 64, 48) + b"".join(records))
    for seed in range(5):
        run(sampler, "early", "P-384", "early", f"{scratch}/table", f"{scratch}/raw", "-s", "0.1", "-r", str(seed), "-c", cpus.split(",")[0], "-p")
        yield json.loads(open(f"{scratch}/raw", "rb").readline())["call"]


with tempfile.TemporaryDirectory() as scratch:
    whole, half, first = (statistics.median(call(*x)) for x in ((1, 1), (0, 0), (1, 0)))
    line = run(sys.executable, os.path.dirname(os.path.abspath(__file__)) + "/follow.py", scratch, "control", "P-384", "branch_rare", "--sample", sampler, "--only", "sample",
               "--records", "256", "--processes", str(n), "--seconds", "2", "--cpus", cpus, "--no-smt", "--options=-p")
found = re.search(r": (\d+) processes; .* z (\S+)\)", line)
calibrated, flagged = half < 0.75 * whole < first, bool(found) and int(found[1]) == n and float(found[2]) > 4.5
print(f"calibration: {whole} cycles, {half} if all records return early, {first} if all but the first do:", "ok" if calibrated else "wrong")
print(f"finer test: {line.split(';')[0].split(': ')[-1] or 'no'} of {n}, z {found[2] if found else '-'}:", "ok" if flagged else "wrong")
sys.exit(not (calibrated and flagged))
