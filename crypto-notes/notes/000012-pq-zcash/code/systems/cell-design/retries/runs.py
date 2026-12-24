"""python3 runs.py [RUNS]: the model under the full rules, then with one rule deleted at a time.

Exits with an error if a clause of Lemma Y breaks under the full rules."""
import sys
from collections import Counter
from multiprocessing import Pool

from model import Run


def play(job):
    return Run(*job).play()


def total(pool, n, off=()):
    t = [Counter(), Counter()]
    for lossy, c in pool.imap(play, [(s, off) for s in range(n)], 50):
        t[lossy].update(c)
    return t


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    with Pool() as pool:
        t = total(pool, n)
        print(f"{'all rules':80}{'intact':>8}{'accidents':>10}")
        for k in sorted(t[0] + t[1] + Counter(k for k in t[1] if k.startswith("broken"))):
            print(f"{k:80}{t[0][k]:8}{t[1][k]:10}")
        bad = sum(v for x in t for k, v in x.items() if k.startswith("broken") and "V2" not in k or "violation" in k)
        print(f"\none rule deleted, {n // 10} runs: clauses of Lemma Y broken")
        for rule in ("Y1", "Y2 inputs", "Y2 heirs", "Y2 wait", "Y3", "Prove block", "Prove anchor"):
            t = sum(total(pool, n // 10, (rule,)), Counter())
            hit = {k[7:]: v for k, v in sorted(t.items()) if k.startswith("broken") and "V2" not in k}
            print(f"{rule:14}{hit or 'none'}")
    sys.exit(bad > 0)
