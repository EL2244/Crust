"""Fits one row of Rime's parameters with stock pieces, and prices both session forms.

Run: python3 fit.py [SET T N]   (default 65 2 3; one to ten minutes on one core)
     python3 fit.py --all _jobs.json OUT.json [PROCESSES]   (every row, as _rows.json was made)
Each job is [set, null, T, N, keys, pass quantile, false, nonce ratio, "masked"].
"""
import json
import sys
from multiprocessing import Pool

from _fit import fit

if __name__ == "__main__":
    if sys.argv[1:2] == ["--all"]:
        jobs = [tuple(tuple(x) if isinstance(x, list) else x for x in j) for j in json.load(open(sys.argv[2]))]
        with Pool(int(sys.argv[4]) if len(sys.argv) > 4 else None) as pool:
            json.dump(pool.map(fit, jobs, 1), open(sys.argv[3], "w"), indent=0)
        sys.exit(0)
    name, t, n = (int(x) for x in sys.argv[1:4]) if len(sys.argv) > 3 else (65, 2, 3)
    r = fit((name, None, t, n, 1500, 0.987, False, 4 if name == 44 else 32, "masked"), quiet=True)
    m, f = r["masked10"], r["flags"]
    print(f"ML-DSA-{name}, {t} of {n}, stock pieces")
    print(f"line: {r['line']}")
    print(f"M {r['m']:.4f}, rate of combining {r['c']:.3f}, fresh keys passed {r['passed']} of {r['keys']}")
    print(f"Lambda {r['lam']:.0f}, b0 {r['b0']:.4f}, b_max {r['b_max']:.4f}")
    print(f"masked: K {m['k']}, kB up {m['up'] / 1e3:.1f}, down {m['down'] / 1e3:.1f}, failure {m['fail']:.4f}")
    print(f"accept bits first: K {f['k']}, kB up {f['up'] / 1e3:.1f}, down {f['down'] / 1e3:.1f}, "
          f"rounds {f['rounds']:.2f}, failure {f['fail']:.3f}")
