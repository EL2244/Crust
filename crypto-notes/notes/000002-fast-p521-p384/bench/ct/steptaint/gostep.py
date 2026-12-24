#!/usr/bin/env python3
"""gostep.py BUILD LIB... [--only REGEX] [--cold]: steptaint on each operation of BUILD/ctgo (make go; LIB: go, avx2, ifma, control).
--cold puts allocation and the growth of the stack between the marks.  Exit status 1 if anything is reported but a disclosed branch or the index of bzhi
in the inversions, or if a copy of the key or the nonce is left (records.HOLDS)."""
import argparse, collections, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import records

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("build"); ap.add_argument("libs", nargs="+"); ap.add_argument("--only", default="."); ap.add_argument("--cold", action="store_true")
ap.add_argument("--tool", help="steptaint; default: in BUILD"); ap.add_argument("--workers", type=int, default=4)
a = ap.parse_args()
exe = a.build + "/ctgo"
nm = {n: v for v, _, n in (l.split(None, 2) for l in subprocess.check_output(["go", "tool", "nm", exe], text=True).splitlines() if len(l.split()) > 2)}
# results that are public from here on: function, registers with address and length (rax rcx rdx rbx rsp rbp rsi rdi)
PUBLIC = [("crypto/ecdsa.ParseUncompressedPublicKey", 1, 7), ("fastp.writeDER", 7, 6)]


def text(place):
    f, n = place.rsplit(":", 1)
    try: return open(f).read().split("\n")[int(n) - 1].strip()
    except (OSError, ValueError, IndexError): return ""


def run(job):
    lib, curve, op, kinds = job
    recs = records.records(*job)
    env = dict(os.environ, GODEBUG="asyncpreemptoff=1", GOMAXPROCS="1", GOSTEP_END=nm["main.end.abi0"], GOSTEP_BETWEEN=nm["main.between.abi0"],
               GOSTEP_PUBLIC=",".join(f"{nm[f]}:{p}:{n}" for f, p, n in PUBLIC), **({"CT_COLD": "1"} if a.cold else {}))
    with tempfile.NamedTemporaryFile() as f:
        f.write(records.table(recs)), f.flush()
        for _ in range(8):  # 75: the two processes collide in memory, or the goroutine was asked to yield
            r = subprocess.run([a.tool or a.build + "/steptaint", "--go", exe, lib.removeprefix("go-"), curve, op, f.name], capture_output=True, text=True, env=env)
            if r.returncode != 75: break
    if r.returncode:
        print(f"FAIL {lib} {curve} {op}: stopped, {r.returncode}\n     {r.stderr.strip()[-400:]}", flush=True)
        return 1, 0
    rows = [l.split("|") for l in r.stdout.splitlines()]
    head, found = next(x for x in rows if x[0] == "head"), [x for x in rows if x[0] == "found" and x[1] not in ("plain load", "loaded word")]
    where = subprocess.run(["go", "tool", "addr2line", exe], input="".join(f"0x{x[2]}\n" for x in found), text=True, capture_output=True).stdout.splitlines()
    bad, told, index = [], set(), set()
    for (_, what, _, n, ins), fn, place in zip(found, where[::2], where[1::2]):
        if what == "disclosed" or what == "branch" and re.search(records.DISCLOSED, text(place)): told.add(os.path.basename(place) if what == "branch" else fn)
        elif what == "index of bzhi" and re.search(r"\.s:", place) and re.search("divide30|group", fn): index.add(os.path.basename(place).split(":")[0])  # the inversions in assembly
        else: bad.append(f"     {what}: {fn} {os.path.basename(place)} [{ins}; {n} times] {text(place)[:70]}\n")
    left = collections.defaultdict(bytes)
    for _, place, b in (x for x in rows if x[0] == "left"): left[place] += bytes.fromhex(b)
    copies = records.copies(curve, kinds, recs[0], left)
    if copies and not re.match(records.HOLDS, op): bad.append(f"     copy left: {copies}\n")
    print(f"{'FAIL' if bad else 'ok  '} {lib} {curve} {op}{' cold' * a.cold}: {head[1]} instructions at {head[2]} places, {head[4]} trials, output {head[5]} bytes tainted, discloses {sorted(told)}, secret index of bzhi in {sorted(index)}, "
          f"left: registers {head[6]}, { {k: len(v) for k, v in sorted(left.items())} }, copies {copies}\n" + "".join(bad), end="", flush=True)
    return int(bool(bad)), int(head[1])


jobs = [l.split() for lib in a.libs for l in subprocess.check_output([exe, "-step", lib], text=True).splitlines() if re.search(a.only, l)]
with ThreadPoolExecutor(a.workers) as pool: results = list(pool.map(run, jobs))
print(f"{len(results)} operations, {sum(n for _, n in results)} instructions a run, {sum(s for s, _ in results)} with reports")
sys.exit(any(s for s, _ in results) or not results)
