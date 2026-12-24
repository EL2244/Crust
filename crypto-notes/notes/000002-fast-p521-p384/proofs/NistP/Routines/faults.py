#!/usr/bin/env python3
"""faults.py [LIST..] (from faults.sh): seeds the faults of the lists *faults.txt one at a time, each in a copy of the tree, searches anew and builds in draft.
Every fault has to be refused, and the text as it is has to pass.  A search that does not end, also one inside Lean, refuses nothing: Lean then gets the text with the old certificates.
A list names the text, the search, what brings the text to the old certificates (kept; if given, also after a search that fails) and the top module.
A fault is a name, a label, a pattern, its replacement and the number of the match behind the label (0 if none), with TAB between."""
import glob, os, re, shutil, signal, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.realpath(__file__)); root = os.path.realpath(here + "/../../.."); work = os.path.realpath(os.environ.get("WORK", root + "/.."))
def seeded(s, label, a, b, n=0):
    i = re.search(label + ":", s).start() if label else 0; m = list(re.compile(a).finditer(s, i))[int(n)]; t = s[:m.start()] + m.expand(b) + s[m.end():]
    assert t != s, a; return t
def sh(c, d, limit, **e):
    p = subprocess.Popen(c, shell=True, cwd=d, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", start_new_session=True, env={**os.environ, **e})
    try: return p.communicate(timeout=limit)[0], p.returncode
    except subprocess.TimeoutExpired: os.killpg(p.pid, signal.SIGKILL); p.communicate(); return "", None
def run(job):
    f, say, (name, *fault) = job; d = os.path.dirname(os.path.relpath(f, root)); t = "%s/fault-%s-%s" % (work, os.path.relpath(f, here)[:-4].replace("/", "-"), name)
    def lay():      # what is written is copied, the rest linked
        for x in [d] + ["proofs/.lake/build/%s/%s" % (x, d[7:]) for x in ("lib/lean", "ir")]: shutil.rmtree(t + "/" + x); shutil.copytree(root + "/" + x, t + "/" + x)
        p = os.path.normpath("%s/%s/%s" % (t, d, say["text"])); s = open(root + p[len(t):]).read(); os.remove(p); open(p, "w").write(seeded(s, *fault) if fault else s)
    env = dict(P=t + "/proofs", LEAN_NUM_THREADS="3")
    shutil.rmtree(t, True); subprocess.run(["cp", "-al", root, t], check=True)
    for how, by in ((say["search"], "the search"), (say.get("kept", "true"), "the symbolic run"))[:1 + (bool(fault) and ("kept" in say or ".lake" not in say["text"]))]:
        lay(); out, rc = sh(how, t + "/" + d, 900, **env)
        if rc == 0:
            out, rc = sh("python3 tools-kernel/intree.py {0} > /dev/null && ONLY={1}/ python3 tools-machine/fresh.py && echo laid && lake build {0}".format(say["top"], d[13:]), t + "/proofs", 1200, NISTP_DRAFT="1", LEAN_STACK_SIZE_KB="8000000", **env)
            by = "Lean" + ", old certificates" * (by != "the search")
            if not out.startswith("laid") or rc and not re.search(r"(?m)^error: \S+lean:[\d:]+ (?!.*(deep recursion|timeout|memory))", out): rc = None
        if rc is not None and rc >= 0 and not (rc and by == "the search" and "kept" in say): break
    why = [l[:130] for l in out.split("\n") if re.search(r"^error|Error|FAIL|NOT P|step \d|failed|segment|check false|not inside|exception", l)][:1] or [out.strip()[-130:].replace("\n", " ")] * bool(rc)
    shutil.rmtree(t); good = bool(rc) and rc > 0 if fault else rc == 0
    print(os.path.relpath(f, here), name, "passes" if rc == 0 else "no verdict" if rc is None or rc < 0 else "refused by " + by, *why, "" if good else "WRONG", flush=True)
    return good
if __name__ == "__main__":
    jobs = []
    for f in map(os.path.realpath, sys.argv[1:] or sorted(glob.glob(here + "/**/*faults.txt", recursive=True))):
        t = open(f).read(); say = dict(re.findall(r"(?m)^# (text|search|kept|top): (.*)", t))
        jobs += [(f, say, r) for r in [["control"]] + [l.split("\t") for l in t.split("\n") if l[:1] not in ("#", "")] if re.search(os.environ.get("ONLY", ""), r[0])]
    sys.exit(not all(list(ThreadPoolExecutor(int(os.environ.get("JOBS", 8))).map(run, jobs))))
