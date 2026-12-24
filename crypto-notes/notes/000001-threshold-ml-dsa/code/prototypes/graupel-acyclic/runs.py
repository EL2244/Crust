#!/usr/bin/env python3
"""Patches a copy of the folder code, builds it with the flags of the benchmarks, and writes one of the two parts of runs.txt again.

Run: python3 runs.py times           two idle cores, 10 GB, half an hour
     python3 runs.py checks JOBS     five core-hours, 6 GB for each job
The reports serve security/generator-rings.md and, through calc/graupel/acyclic_costs.py, security/generator.md and generator-lock.md. All seeds and counts of runs are fixed here.
The part on times drops the figures on noise, and the part on checks drops the seconds, since its jobs share cores.
"""
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median

if platform.machine() != "x86_64":
    print("not run: this script needs x86-64", file=sys.stderr)
    sys.exit(3)

HERE = Path(__file__).resolve().parent
CODE = HERE.parents[1]
FLAGS = "-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false"
NEW, RUNS, BLOCKS = "MALLOC_MMAP_THRESHOLD_=1000000 ", 5, 3
say = lambda command, at=CODE: subprocess.run(command, shell=True, cwd=at, check=True, capture_output=True, text=True).stdout.strip()
find = lambda pattern, text: [float(x) for x in re.findall(pattern, text, re.M)]


def build(copy):
    """Gives the first lines of a report."""
    shutil.copytree(CODE, copy, ignore=shutil.ignore_patterns("target"))
    os.environ.setdefault("CARGO_TARGET_DIR", str(copy / "target"))
    os.environ.update(RUSTFLAGS=FLAGS, RAYON_NUM_THREADS="1", PATH=os.environ["CARGO_TARGET_DIR"] + "/release/examples:" + os.environ["PATH"])
    os.environ.pop("MALLOC_ARENA_MAX", None)
    say("patch -p1 < prototypes/graupel-acyclic/keyed.patch", copy)
    say("cargo build --locked --release -p graupel-fhe --features keyed --example keyed", copy)
    say("cargo build --locked --release -p graupel --features keyed --example whole_load --example keyed_sign --example clear_rate", copy)
    say("%s calc/graupel/_acyclic_program.py chain.txt; %s graupel/fhe/examples/base_list.py graupel/fhe/vectors > base.txt" % (2 * (sys.executable,)), copy)
    return ["Reports of keyed.patch on the list with digest %s (chain.txt) and on the base list (base.txt), written by runs.py." %
            re.search(r"^digest (\w{8})", (CODE / "calc/graupel/_acyclic_keys.txt").read_text(), re.M)[1],
            "Processor: %s. Compiler: %s, with the flags %s." % (re.search(r"model name\s*: (.*)", Path("/proc/cpuinfo").read_text())[1], " ".join(say("rustc -V").split()[:2]), FLAGS)]


def run(command, core=None):
    """A command that ends in a remark on a fault must exit with 1."""
    done = subprocess.run(("taskset -c %d env " % core if core is not None else "") + command.split("    ")[0], shell=True, cwd=COPY, capture_output=True, text=True)
    assert done.returncode == ("must be unsound" in command), (command, done.stdout, done.stderr)
    return done.stdout.strip()


def times(out):
    siblings = lambda c: Path("/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list" % c).read_text()
    cores = sorted(os.sched_getaffinity(0))
    cores = [cores[0], next(c for c in cores if siblings(c) != siblings(cores[0]))]
    out += ["Seconds are processor time on one thread, and those of the crate's inner products and look-ups are read on the clock. The two commands of a pair ran side by side on two cores, which they swapped from pair to pair.", ""]

    def pairs(a, b, after=lambda: None):
        got = []
        for n in range(RUNS):
            with ThreadPoolExecutor(2) as pool:
                got.append(list(pool.map(run, (a, b), cores[::1 - 2 * (n % 2)])))
            after()
        for command, texts in zip((a, b), zip(*got)):
            out.append("$ %s    (%d runs)" % (command, RUNS))
            texts = [t.splitlines()[-1] if "blocks=0" in command else t for t in texts]
            out.extend(re.sub(r"; slack .*\(pass (\w+)\).*\(sound (\w+)\)", r"; pass \1, sound \2", t) + "\n" * ("\n" in t) for t in texts)
            out.extend([""] * bool(out[-1][-1:] != "\n"))
        return list(zip(*got))

    profile = {"base": [], "chain": []}
    keep = lambda: [profile[k].append({(op, l): (float(s), int(n)) for op, l, s, n in re.findall(r"^# (\w+) at (\d+): ([\d.]+) s, (\d+)", (COPY / k).read_text(), re.M)}) for k in profile]
    base, chain = pairs("keyed base.txt blocks=%d retire=0 report=base" % BLOCKS, "keyed chain.txt keep blocks=%d report=chain" % BLOCKS, keep)
    out += ["The load where the allocator returns the dealer's pages to the system, so that the loader touches new ones.", ""]
    fresh = pairs(NEW + "keyed base.txt blocks=0", NEW + "keyed chain.txt keep blocks=0")
    out += ["The crate's load from the bytes of its table.", ""]
    whole = pairs("whole_load", NEW + "whole_load")

    each = lambda pattern, texts, skip=0: [median(find(pattern, t)[skip:]) for t in texts]
    over = lambda a, b: [x / y for x, y in zip(a, b)]
    line = lambda what, x, form="%.1f": out.append(("%s: " + form + " (" + form + " to " + form + ")") % (what, median(x), min(x), max(x)))
    out += ["Medians over the %d runs, with the least and the largest. A run counts with the median of its blocks, and the crate with its blocks after the first. "
            "Ratios are taken within a pair or a run." % RUNS, ""]
    b, c, crate = each(r"^block \d: ([\d.]+) s", base), each(r"^block \d: ([\d.]+) s", chain), each(r"the crate took ([\d.]+) s", base, 1)
    line("a block of the base list, s", b)
    line("a block of the chain, s", c)
    line("chain over base list", over(c, b), "%.3f")
    line("a block of the crate, s", crate)
    line("the replay of the base list over the crate", over(b, crate), "%.3f")
    line("the replay of the chain over the crate", over(c, crate), "%.3f")
    line("the share of inner products and look-ups in a block of the crate", over(each(r"look-ups took ([\d.]+) s", base, 1), crate), "%.3f")
    for what, (x, y) in (("freed", (base, chain)), ("new", fresh)):
        x, y = each(r"^load ([\d.]+) s", x), each(r"^load ([\d.]+) s", y)
        line("load of the base list on %s pages, s" % what, x, "%.2f")
        line("load of the chain on %s pages, s" % what, y, "%.2f")
        line("chain over base list in the load on %s pages" % what, over(y, x), "%.3f")
    for what, x in zip(("freed", "new"), whole):
        total, part = each(r"load ([\d.]+) s", x), [sum(find(r"([\d.]+) s for", t)) for t in x]
        line("the crate's load from bytes on %s pages, s" % what, total, "%.2f")
        line("of it rows and hash on %s pages, s" % what, part, "%.2f")
        line("share of rows and hash on %s pages" % what, over(part, total), "%.3f")
    out += ["", "Calls and seconds of one block by kind of call and level, as medians over the runs.", ""]
    out += ["%s %s %s %d %.4f" % (k, op, l, p[0][op, l][1] // BLOCKS, median(x[op, l][0] for x in p) / BLOCKS) for k, p in profile.items() for op, l in p[0]]


def checks(out, jobs):
    opened = ["keyed chain.txt keep table=1 blocks=4 check=25", "keyed chain.txt keep table=2 blocks=4 check=25", "keyed chain.txt keep table=7 blocks=3",
              "keyed chain.txt table=3 errors=aimed check=1", "keyed chain.txt table=4 errors=wide check=5", "keyed chain.txt table=8 errors=aimed check=1",
              "keyed chain.txt table=9 errors=wide check=1"]
    base = ["keyed base.txt blocks=3 retire=0", "keyed base.txt retire=0 check=1", "keyed base.txt table=3 errors=aimed check=1", "keyed base.txt table=4 errors=wide check=1"]
    faults = [x + "    (must be unsound)" for x in ("keyed chain.txt check=10 plant=1", "keyed chain.txt check=10 wrong=M3.m481_0_0_0.M4",
                                                     "keyed base.txt retire=0 plant=2", "keyed chain.txt check=1 plant=3")]
    peaks = ["keyed chain.txt keep peak", "RAYON_NUM_THREADS=8 keyed chain.txt keep peak"]
    # Keys, blocks for each key, T, N and the first key. Each key runs as a job of its own.
    sign = [(3, 6, 2, 3, 0), (1, 10, 17, 25, 0), (4, 6, 2, 3, 10), (2, 10, 17, 25, 20), (4, 10, 2, 3, 30), (4, 10, 3, 5, 40), (4, 12, 2, 3, 60), (4, 12, 3, 5, 70)]
    keys = lambda s: ["keyed_sign chain.txt 1 %d %d %d %d" % (*s[1:4], k) for k in range(s[4], s[4] + s[0])]
    clear = ["clear_rate 48 20 150 10", "clear_rate 3 20 150 10"]
    todo = clear + [k for s in reversed(sign) for k in keys(s)] + opened + base + faults + peaks
    with ThreadPoolExecutor(jobs) as pool:
        got = dict(zip(todo, pool.map(run, todo)))
    seconds = (r"^(seconds and counts|the crate's inner).*\n", ""), (r"[\d.]+ s, beside .*? tests; ", ""), (r"the crate took .*?; ", ""), (r"^load [\d.]+ s; ", "")
    for pattern, nothing in seconds:
        got = {k: re.sub(pattern, nothing, t, flags=re.M) for k, t in got.items()}
    part = lambda head, commands: out.extend([head, ""] + ["$ %s\n%s\n" % (c, got[c]) for c in commands])
    out += ["Slack and room are in bits, and 1 kB of memory is 1,024 bytes.", ""]
    part("Blocks of the chain, opened against the model in the clear.", opened)
    part("Blocks of the base list.", base)
    part("Faults.", faults)
    part("The memory of a party, on one thread and on eight.", peaks)
    out += ["Signing. Each returned value must equal the model's.", ""]
    out += ["$ keyed_sign chain.txt %d %d %d %d %d\n%s\n" % (*s, "\n".join(got[k] for k in keys(s))) for s in sign]
    part("The test in the clear, on 48 seed rows and on three.", clear)

    least = lambda commands, at: [min(x) for x in zip(*(map(float, re.findall(r"\[(.*?)\]", l)[at].split(",")) for c in commands for l in got[c].splitlines() if l.startswith("block")))]
    signed = "\n".join(got[k] for s in sign for k in keys(s))
    shown, blocks = sum(got[c].count("(pass true)") for c in opened), sum(find(r"(\d+) blocks passed", signed))
    good, tries = sum(find(r"(\d+) signatures", signed)), sum(find(r"of (\d+) attempts", signed))
    tables = {re.search(r"table=(\d+)", c)[1] for c in opened} | {50 + k for k in find(r"^key (\d+)", signed)}
    rate = lambda t, n: find(r"%d of %d: accept ([\d.]+)" % (t, n), (CODE / "calc/graupel/costs.out").read_text())[0]
    design = sum(s[0] * s[1] * 7 * rate(*s[2:4]) for s in sign) / tries
    assert shown == sum(got[c].count("(sound true)") for c in opened) == sum(got[c].count("\nblock") + got[c].startswith("block") for c in opened)
    out += ["In all.", "",
            "blocks of the chain that passed: %d on %d tables, of them %d opened against the model" % (shown + blocks, len(tables), shown),
            "least slack under the thresholds on u, head, one-hot, nonce: chain %s; base list %s with honest errors and %s with all" % (least(opened, 0)[:4], least(base[:2], 0)[:4], least(base, 0)[:4]),
            "so on u the chain lies %.2f under the 2^-104.8 of the trial block in key generation, half a bit below the threshold of signing" % (least(opened, 0)[0] - 0.5),
            "least room of true noise under the bounds: chain %.1f; base list %.1f" % (min(least(opened, 1)), min(least(base, 1))),
            "signatures: %d in %d attempts, a rate of %.3f +- %.3f, which lies %.1f deviations from the %.3f of calc/graupel/costs.out" %
            (good, tries, good / tries, 0.5 / tries**0.5, (good / tries - design) / (0.5 / tries**0.5), design),
            "passed and signed, passed and unsigned, refused and signed, refused and unsigned: %s" % [sum(x) for x in zip(*(map(int, t.split(",")) for t in re.findall(r"\[(.*?)\]", signed)))],
            "peak of a party's memory, GB: %.2f on one thread and %.2f on eight" % tuple(find(r"peak of (\d+) kB after", got[c])[0] * 1024 / 1e9 for c in peaks)]


with tempfile.TemporaryDirectory() as folder:
    COPY = Path(folder) / "code"
    report = build(COPY)
    times(report) if sys.argv[1] == "times" else checks(report, int(sys.argv[2]))
    parts = dict(re.findall(r"^# (\w+)\n\n(.*?)\n*(?=^# |\Z)", (HERE / "runs.txt").read_text(), re.M | re.S))
    parts[sys.argv[1]] = "\n".join(report)
    (HERE / "runs.txt").write_text("\n".join("# %s\n\n%s\n" % x for x in sorted(parts.items(), reverse=True)))
