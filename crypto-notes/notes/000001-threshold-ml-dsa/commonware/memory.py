"""The memory that the largest runs of two crates take, as the peak of resident memory in GB of 10^9 bytes. Linux only.

Run, from this folder: python3 memory.py relay > relay/runs/memory.txt, and the same for sim.
  relay     the benchmark at 100 validators. Each scene has a process on one core, so its forms run one at a time.
  sim       runs on the table clock and seed 1: the cells of the benchmark's group table at 100 validators, and two forms at
            smaller sizes in the runs of 68 s of the group stress, each also in MB for a pair of validators.
The word time after the name adds the processor time of each run.
Up to JOBS processes run side by side (4 unless set), and one can take 14 GB.
"""
import os
import queue
import re
import statistics
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORES = queue.Queue()
for core in sorted(os.sched_getaffinity(0))[: int(os.environ.get("JOBS", 4))]:
    CORES.put(core)


def measure(command, pinned=True):
    """The peak in GB and the processor time in seconds of a command, with the processes for which it waits."""
    core = CORES.get()
    child = subprocess.Popen((["taskset", "-c", str(core)] if pinned else []) + command, cwd=HERE, stdout=subprocess.DEVNULL)
    _, status, used = os.wait4(child.pid, 0)
    CORES.put(core)
    assert status == 0, command
    print(*command[-3:], used.ru_maxrss, "kB", round(used.ru_utime + used.ru_stime), "s", file=sys.stderr)
    return used.ru_maxrss * 1024 / 1e9, used.ru_utime + used.ru_stime


def each(command, cells):
    with ThreadPoolExecutor(CORES.qsize()) as pool:
        return list(zip(cells, pool.map(lambda cell: measure(command + cell.split()), cells)))


def cargo(what, crate, *more):
    return ["cargo", what, "--locked", "--quiet", "-p", crate, *more]


def text(path, pattern):
    return re.findall(pattern, (HERE / path).read_text(), re.M | re.S)


def sim_cells():
    forms = re.sub(r"[\\\s]", "", text("sim/benches/rows.rs", r'const ALL: &str = "(.*?)"')[0]).split(",")
    cells = [f"n=100 form={form} block={block}" for form in forms for block in (1000, 100000)]
    cells.append("n=100 form=list-certificate+ library=ml-dsa")
    return cells + [f"n={n} form={form} warm=8 seconds=60 fault=mute" for n in (64, 37, 25) for form in ("list-certificate", "prepared-lists+")]


what, timed = sys.argv[1], "time" in sys.argv[2:]
model = re.search(r"(?m)^Model name: *(.*)$", subprocess.run(["lscpu"], capture_output=True, text=True, env={"LC_ALL": "C", "PATH": os.environ["PATH"]}).stdout)[1]
rustc = subprocess.run(["rustc", "-V"], cwd=HERE, capture_output=True, text=True).stdout.split()[1]
print(f"$ python3 memory.py {' '.join(sys.argv[1:])}    # {model}; rustc {rustc}; {os.confstr('CS_GNU_LIBC_VERSION')}")
fill = lambda gb: measure([sys.executable, "-c", f"bytearray(b'x') * {gb * 10**9}"])[0]
assert abs(fill(1) - 1) < 0.05 and fill(0) < 0.05, "a process that fills 1 GB shows it, and one that fills none does not"

if what == "relay":
    bench = cargo("bench", "chain-relay", "--bench", "rows")
    subprocess.run(bench + ["--no-run"], cwd=HERE, check=True)
    body = text("relay/benches/rows.rs", r"^fn scenes.*?^}")[0]
    found = each(bench + ["--", "67-of-100"], ["scene=" + x for x in re.findall(r'^ *\(?"([a-z-]+)",', body, re.M)])
else:
    subprocess.run(cargo("build", "chain-sim", "--release"), cwd=HERE, check=True)
    found = each(cargo("run", "chain-sim", "--release", "--", "threads=1", "seed=1"), sim_cells())

for name, (gb, seconds) in found:
    pair = f" {gb * 1000 / int(name.split()[0][2:]) ** 2:5.2f} MB a pair" if what == "sim" else ""
    print(f"{name:{60 if pair else 44}} {gb:5.1f} GB" + pair + f" {seconds:5.0f} s" * timed)
found = [x for name, x in found if what != "sim" or name.startswith("n=100")]
print(f"least {min(x[0] for x in found):.1f} GB, most {max(x[0] for x in found):.1f} GB" + " at 100 validators" * (what == "sim"))
if timed:
    print("least %.0f s, median %.0f s, most %.0f s" % tuple(pick(x[1] for x in found) for pick in (min, statistics.median, max)))
