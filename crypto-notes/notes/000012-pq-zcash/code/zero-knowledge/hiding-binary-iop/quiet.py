"""Runs a program on idle cores, and runs it again, up to three times in all, if their sibling threads were busy meanwhile."""

import glob, os, re, subprocess, time

CORES = sorted(
    {
        tuple(map(int, re.split("[,-]", open(p).read())))
        for p in glob.glob("/sys/devices/system/cpu/cpu[0-9]*/topology/thread_siblings_list")
    }
)


def ticks():
    rows = [l.split() for l in open("/proc/stat") if re.match(r"cpu\d", l)]
    return {int(r[0][3:]): (sum(map(int, r[1:9])), int(r[4]) + int(r[5])) for r in rows}


def busy(before, after, cpus):
    return max([1 - (after[c][1] - before[c][1]) / max(1, after[c][0] - before[c][0]) for c in cpus], default=0)


# The allocator keeps freed memory, as it would in a long-running prover.
KEEP = dict(MALLOC_ARENA_MAX="1", MALLOC_MMAP_MAX_="0", MALLOC_TRIM_THRESHOLD_=str(2**34))


def run(cmd, jobs=1, threads=1, **env):
    """Runs copies of cmd at once, each on its own cores. Returns each copy's output, peak memory in MB and processor seconds."""
    allowed = [c for c in CORES if c[0] in os.sched_getaffinity(0)]
    for _ in range(3):
        before = ticks()
        time.sleep(0.5)
        after = ticks()
        cores = sorted(allowed, key=lambda c: busy(before, after, c))[: jobs * threads]
        procs = [
            subprocess.Popen(
                cmd,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                preexec_fn=lambda: os.sched_setaffinity(0, [c[0] for c in cores[j::jobs]]),
                env=dict(os.environ, RAYON_NUM_THREADS=str(threads), **KEEP, **env),
            )
            for j in range(jobs)
        ]
        results = []
        for p in procs:
            out = p.stdout.read()
            _, status, use = os.wait4(p.pid, 0)
            assert status == 0, out
            results.append((out, use.ru_maxrss * 1024 / 1e6, use.ru_utime + use.ru_stime))
        if busy(after, ticks(), [s for c in cores for s in c[1:]]) < 0.05:
            break
    return results


def processor():
    return re.search(r"model name\s*: (.*)", open("/proc/cpuinfo").read())[1]


def num(key, text):
    """The number after a key in a program's output."""
    return float(re.search(r"(?<![\w(])" + key + r":? ([\d.]+)", text)[1])
