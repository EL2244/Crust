#!/usr/bin/env python3
"""test.py: on a small kernel (test.s, on named and on virtual registers) random moves give checked text, and injected faults and a line lost
on the way into the file are refused."""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.realpath(__file__))
LOSS = "import ksearch; real = ksearch.rewrite; ksearch.rewrite = lambda *x: real(*x).replace('  vpmadd52', '# vpmadd52', 1); ksearch.main()"


def kernel(virtual):
    with tempfile.TemporaryDirectory() as t:
        text = open(HERE + "/test.s").read()
        open(t + "/k.s", "w").write(re.sub(r"mm(\d+)", lambda m: f"mm{int(m[1]) + 30}", re.sub(r"\)\{%k1\}", ")", text)) if virtual else text)
        run = lambda *x, **env: subprocess.run([sys.executable, *x, t + "/k.s", "--core", "zen4", "--seed", "1", "--out", t + "/out"], cwd=HERE, capture_output=True, text=True,
                                               env=os.environ | env).stdout
        seeded = run("ksearch.py", KS_FAULTS="200")      # without random moves, which leave loads and stores that nothing needs
        return ["random moves did not give checked text"] * ("written" not in run("ksearch.py", KS_FUZZ="2000")) + re.findall(r"passed: \{.+\} \[.+\]", seeded) + \
               ["no fault was seeded"] * ("'lifted'" not in seeded) + ["a lost line was not noticed"] * ("written" in run("-c", LOSS))


if "avx512ifma" not in open("/proc/cpuinfo").read(): sys.exit("test.s needs AVX-512 IFMA")
bad = kernel(True) + kernel(False)
print(*bad, f"{len(bad)} faults", sep="\n")
sys.exit(len(bad) > 0)
