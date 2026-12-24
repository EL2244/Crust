#!/usr/bin/env python3
"""follow.py CACHE ADAPTER CURVE OP [options]: does the time of an operation follow a word that it stores?

Times the operation on one table of random inputs in several processes (build/sample), traces the same inputs
once (build/stores, kept in CACHE), and tests the low six bits of every word stored on the stack or in the work area, and of every input byte, against each
input's mean time: each bit, and whether consecutive accesses of 8, 16 or 32 bytes at that word, read as an
address and moved by a multiple of 8, would cross a cache line.  Processes are joined by their mean and, since the sign
can change with the placement, by their sum of squares."""
import argparse, bisect, os, pickle, random, re, shlex, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from scipy import stats
sys.path.append(os.environ.get("CT", os.path.dirname(os.path.abspath(__file__)) + "/../../../../tools/ct"))
import classes, inputs, judge, kinds

ap = argparse.ArgumentParser(description=__doc__)
for name in "cache adapter curve op".split():
    ap.add_argument(name)
ap.add_argument("--traced", help="the adapter to trace, if another with the same values (default: the same)")
ap.add_argument("--sample", default=os.path.dirname(os.path.abspath(__file__)) + "/build/sample", help="the shared sampler, or ctgo with an @ for the link")
ap.add_argument("--records", type=int, default=1024)
ap.add_argument("--fixed", type=int, help="number of an input that is the same in all records (use another CACHE)")
ap.add_argument("--processes", type=int, default=8)
ap.add_argument("--seconds", type=float, default=10)
ap.add_argument("--cpus", default=",".join(map(str, sorted(os.sched_getaffinity(0)))))
ap.add_argument("--options", default="", help="passed on to sample")
ap.add_argument("--no-smt", action="store_true")
ap.add_argument("--times", help="file of the means: written after sampling, read if it exists")
ap.add_argument("--halves", help="file for within.py: the means in two halves of each process (alternate sixteenths of its calls), and its link")
ap.add_argument("--links", type=int, default=8, help="links of the sampler or the adapter, for @ in their paths")
ap.add_argument("--only", choices=("sample", "trace"), help="do this part alone")
ap.add_argument("--show", type=int, default=5, help="one less than the most words printed")
a = ap.parse_args()
cpus, traced = a.cpus.split(","), a.traced or a.adapter
run = lambda *c, **k: subprocess.run(c, check=True, capture_output=True, text=True, **k).stdout
listed = next(l.split()[3] for l in run(a.sample.replace("@", "0"), traced.replace("@", "0")).splitlines() if l.split()[1:3] == [a.curve, a.op])
os.makedirs(a.cache, exist_ok=True)
table = f"{a.cache}/{a.curve}.{a.op}.{a.records}.table"
if not os.path.exists(table):
    r = random.Random(listed)
    draw = ([c["random"] for _, c in inputs.draws(a.curve, a.op, listed, r, classes)] if ":" in listed else  # the shared sampler names its inputs, ctgo gives letters
            [kinds.classes(k.upper(), kinds.CURVES[a.curve], r)["random"] for k in listed])
    if a.fixed is not None:
        draw[a.fixed] = lambda one=draw[a.fixed](): one
    open(table, "wb").write(inputs.pack([b"\0" + b"".join(f() for f in draw) for _ in range(a.records)]))


def sample(i):
    seed = random.randrange(1 << 30)
    raw = f"{a.cache}/raw.{os.getpid()}.{i}.{seed % a.links}"
    run(a.sample.replace("@", str(seed % a.links)), a.adapter.replace("@", str(seed % a.links)), a.curve, a.op, table, raw, "-s", str(a.seconds), "-n", "8000000", "-r", str(seed),
        "-c", cpus[i % len(cpus)], "-m", ("1f80", "1fa0")[i % 2], *shlex.split(a.options))
    return raw


def means(raw, alone):
    y = judge.means(raw, alone)
    os.remove(raw)
    return y and (*y, int(raw.split(".")[-1]))


if a.times and os.path.exists(a.times):
    Y = np.load(a.times)
elif a.only != "trace":
    Y = []
    for first in range(0, a.processes, len(cpus)):
        with ThreadPoolExecutor(len(cpus)) as pool:
            raws = list(pool.map(sample, range(first, min(first + len(cpus), a.processes))))
            alone = np.inf if a.no_smt else judge.alone(raws)
            Y += [y for y in pool.map(lambda r: means(r, alone), raws) if y is not None]
    if len(Y) < a.processes:
        print(f"{a.adapter.split('/')[-1]} {a.curve} {a.op}: {a.processes - len(Y)} of {a.processes} processes left out, with too few quiet calls", file=sys.stderr)
    if a.halves:
        np.savez(a.halves, halves=np.array([y[1] for y in Y], np.float32), link=[y[2] for y in Y])
    Y = np.array([y[0] for y in Y], np.float32)
    if a.times:
        np.save(a.times, Y)
if a.only != "trace":  # do inputs differ at all?  No trace is needed for this
    if len(Y) < 3:
        sys.exit(f"{a.adapter.split('/')[-1]} {a.curve} {a.op} {a.options}: too few processes with enough quiet calls")
    f, Y = judge.finer([(y, (y, y)) for y in Y.astype(float)]), Y - Y.mean(axis=1, keepdims=True)
    differ = f"{a.adapter.split('/')[-1]} {a.curve} {a.op} {a.options}: {len(Y)} processes; inputs differ by {f['differ']:.3f} cycles (limit {f['limit']:.3f}; z {f['z']:.1f})"
if a.only == "sample":
    sys.exit(print(differ + "; deviation by process", *(f"{s:.2g}" for s in Y.std(axis=1))))

traced = traced.replace("@", "0")
library, suffix = traced.split(":")
area = next(f"0x{w[0]},0x{w[1]}" for w in map(str.split, run("nm", "-S", library).splitlines()) if w[-1] == "work")  # of adapter.c
trace = f"{a.cache}/{suffix}.{a.curve}.{a.op}.{a.records}.trace"
if not os.path.exists(trace):
    data = open(table, "rb").read()
    x = np.frombuffer(data[8:], np.uint8).reshape(a.records, -1)[:, 1:]

    def part(j):  # every part begins with the same three records, so that all find the same places
        some, name = np.concatenate([x[:3], x[j::len(cpus)]]), f"{trace}.{j}"
        open(name, "wb").write(np.array(some.shape, np.uint32).tobytes() + some.tobytes())
        run("taskset", "-c", cpus[j], os.path.dirname(a.sample) + "/stores", traced, a.curve, a.op, name, name + ".out",
            env=dict(os.environ, AREA=area))
        raw = np.fromfile(name + ".out", np.uint8)
        os.remove(name), os.remove(name + ".out")
        n = int(raw[:8].view(np.uint64)[0])
        return raw[8:8 + 16 * n].view([("ip", "u8"), ("step", "u4"), ("below", "u4")]), raw[8 + 16 * n:].reshape(-1, n)[3:] & 63
    parts = list(ThreadPoolExecutor(len(cpus)).map(part, range(len(cpus))))
    assert len({len(p) for p, _ in parts}) == 1, "the traces differ"
    v = np.empty((a.records, len(parts[0][0])), np.uint8)
    for j, (_, b) in enumerate(parts):
        v[j::len(cpus)] = b
    v = np.hstack([v, x & 63])  # and the bytes of the inputs
    parts[0] = np.concatenate([parts[0][0], np.array([(0, 0, 1 << 30 | i) for i in range(x.shape[1])], parts[0][0].dtype)]), None
    weights = np.random.default_rng(0).integers(1 << 40, size=a.records)
    _, first, copies = np.unique(np.concatenate([weights @ v[:, i:i + 8192] for i in range(0, v.shape[1], 8192)]), return_index=True, return_counts=True)
    keep = (v[:, first] != v[:1, first]).mean(axis=0) > 0.02  # one place for each sequence of values that vary
    symbols = sorted((int(s[0], 16), s[2]) for s in map(str.split, run("nm", "--defined-only", library).splitlines()) if s[1] in "tT")
    find = lambda ip: symbols[max(0, bisect.bisect_right(symbols, (ip, "~")) - 1)]
    where = lambda b: f"input byte {b & 4095}" if b >> 30 == 1 else f"work area byte {b % (1 << 29)}" if b >> 29 else f"{b} down"
    names = [f"step {p['step']}, {find(int(p['ip']))[1]}+{int(p['ip']) - find(int(p['ip']))[0]:#x}, {where(int(p['below']))}, {c} places"
             for p, c in zip(parts[0][0][first[keep]], copies[keep])]
    pickle.dump((names, np.ascontiguousarray(v[:, first[keep]])), open(trace, "wb"))
if a.only == "trace":
    sys.exit()

names, v = pickle.load(open(trace, "rb"))
low = np.arange(64)
tests = {f"bit {b}": low >> b & 1 for b in range(6)}
tests |= {f"{k} words from +{8 * s} cross": (low & 7 != 0) & ((low + 8 * s) % 64 > 64 - 8 * k) for k in range(1, 8) for s in range(8)}
tests |= {f"{k} times {w} bytes from +{8 * s} cross": ((low + 8 * s) % w != 0) & ((low + 8 * s) % 64 > 64 - w * k) for w, k in ((16, 1), (16, 2), (16, 3), (32, 1)) for s in range(8)}


keys = [n.split(", ", 1)[1].rsplit(", ", 1)[0] for n in names]  # the same place in the code and on the stack, at any step
order = sorted(range(len(names)), key=keys.__getitem__)
names, keys, v = [names[i] for i in order], [keys[i] for i in order], v[:, order]
edges = [i for i in range(len(keys)) if not i or keys[i] != keys[i - 1]] + [len(keys)]
blocks = [[0]]
for e in edges[1:]:
    blocks[-1].append(e)
    if e - blocks[-1][0] > 4096 and e < len(keys):
        blocks.append([e])


def best(Y):
    """The strongest test, of one word or of the count over all words of a place: by the weighted mean of the
    processes, or by the sum of squares of their deviations from it."""
    sd = Y.std(axis=1, keepdims=True)
    pooled, top, tried = (1 / sd[:, 0] ** 2) / (1 / sd[:, 0] ** 2).sum() @ Y, (0,), 0
    sd = (Y - pooled).std(axis=1, keepdims=True)  # what all processes share is tested once, in the mean
    both = np.vstack([pooled / pooled.std(), (Y - pooled) / sd])
    for block in blocks:
        at, starts = block[0], np.array(block[:-1]) - block[0]
        many = np.flatnonzero(np.diff(block) > 2)
        for test, member in tests.items():
            t = member.astype(np.float32)[v[:, at:block[-1]]]
            for x, label in ((t, lambda i: names[at + i]), (np.add.reduceat(t, starts, axis=1)[:, many], lambda i: f"{np.diff(block)[many[i]]} words at {keys[block[many[i]]]}")):
                if x.shape[1]:
                    scale = x.std(axis=0) * a.records ** 0.5
                    z = both @ x / np.maximum(scale, 1e-9) * (scale > 0.17 * a.records ** 0.5)
                    squares = np.minimum(z[1:] ** 2, 36).sum(axis=0)
                    tried += x.shape[1]
                    for i in (abs(z[0]).argmax(), squares.argmax()):
                        rms = stats.norm.isf(max(stats.chi2.sf(squares[i], len(Y)), 1e-300))
                        if max(abs(z[0, i]), rms) > top[0]:
                            top = (max(abs(z[0, i]), rms), z[0, i], rms, z[0, i] * pooled.std() / scale[i], test, label(i),
                                   (z[0, i] * pooled.std() + z[1:, i] * sd[:, 0]) / scale[i], x[:, i].copy(), v[:, at + i].copy() if x is t else None)
    return top, stats.norm.isf(0.001 / 2 / tried), pooled.std()


found = []
while len(found) <= a.show:  # what a word explains is taken out before the next is sought
    top, bar, spread = best(Y)
    if top[0] < bar:
        break
    found.append(top)
    x = top[7] - top[7].mean()
    Y = Y - np.outer(Y @ x / (x @ x), x)
    if top[8] is not None and not top[4].startswith("bit"):
        group = top[8] >> 3 << 1 | (top[8] & 7 != 0)
        Y = Y - np.array([(np.bincount(group, y, 16) / np.maximum(np.bincount(group, None, 16), 1))[group] for y in Y], np.float32)
print(differ + f"; {len(names)} words, {len(found)} found,"
      f" limit {(bar + 1.3) * 2 * spread / a.records ** 0.5:.3f} cycles (z {bar:.1f}; strongest left {top[0]:.1f})")
for _, z, rms, size, test, label, each, *_ in found:
    print(f"  z {z:+.1f}, squares {rms:.1f}, {size:+.3f} cycles ({each.min():+.2f} to {each.max():+.2f}): {test}; {label}")
