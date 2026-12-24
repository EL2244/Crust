"""How attempts of the crate graupel end, beside the rates that the design gives.

Run: python3 rates.py
It reads _rates.txt, the lines that graupel/core/examples/rates.rs prints, one for each dealt key: engine, T, key and
blocks; ten counts; passes by place in the block; opened values by range; the summed lean of signed nonces along their
shifts, the summed lengths of these shifts and the width of the nonce; the largest noise bounds. The arguments were
fhe 2 100 100 2000, fhe 3 80 100 2100, fhe 17 40 60 2200, fhe 67 20 30 2300, fhe 128 16 20 2400 and clear 2 400 250 3000,
which take about 250 core-hours (fhe 2 1 1 9000, one key with one block, takes about 70 core-seconds). The losses of the model come from attempts_finer.out. The tests: each z lies within
3.5 in size and each p over 0.001. Control: the same counts fail against a rate 0.01 lower, and against the lean of a
signer that refuses nothing.
"""
import math
import re
from collections import defaultdict
from pathlib import Path
from statistics import mean, pstdev

from scipy.stats import chi2

from _window import accept, noise_terms

HERE, P, DESIGN = Path(__file__).parent, 769, accept(noise_terms(), 7661000000, 5, 25)
MODEL = (HERE / "attempts_finer.out").read_text().split("lopsided")[0]
FIT = {int(t): float(fit) for t, fit in re.findall(r"T = (\d+): .*; fit ([\d.]+)", MODEL)}
CAPS = [-104.3, -120.5, -123.0, -121.5]
NAMES = "refused attempts no_pick passed signed unfit shut opened both pairs".split()
SHARE = [sum(32 * d // P == r for d in range(P)) / P for r in range(32)]


def read(line):
    head, *parts = line.split("|")
    engine, t, key, blocks = head.split()
    counts, places, ranges, lean, bounds = ([float(x) for x in part.split()] for part in parts)
    return dict(zip(NAMES, counts), engine=engine, t=int(t), key=int(key), blocks=int(blocks), places=places,
                ranges=ranges, lean=lean[0], length=lean[1], width=lean[2], bounds=bounds)


def interval(k, n):
    """The rate and Wilson's interval at 95%."""
    p, z = k / n, 1.96
    middle, half = (p + z * z / (2 * n)) / (1 + z * z / n), z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / (1 + z * z / n)
    return p, middle - half, middle + half


def tests(keys, rate):
    total = lambda name: sum(key[name] for key in keys)
    column = lambda name: [sum(x) for x in zip(*(key[name] for key in keys))]
    picked, spread = total("attempts") - total("no_pick"), rate * (1 - rate)
    each = lambda counts, sizes: chi2.sf(sum((k - n * rate) ** 2 / (n * spread) for k, n in zip(counts, sizes)), len(counts))
    # Neighbours share an attempt, so five of six pairs in a block add a covariance each way.
    pairs = rate**2 * (1 - rate**2) + 5 / 3 * rate**3 * (1 - rate)
    return {
        "z of the rate": (total("passed") - picked * rate) / math.sqrt(picked * spread),
        "z of neighbours": (total("both") - total("pairs") * rate**2) / math.sqrt(total("pairs") * pairs),
        "z of the lean": total("lean") / math.sqrt(total("signed")),
        "p by key": each([key["passed"] for key in keys], [key["attempts"] - key["no_pick"] for key in keys]),
        "p by place": each(column("places"), [picked / 7] * 7),
        "p by range": chi2.sf(sum((k - picked * s) ** 2 / (picked * s) for k, s in zip(column("ranges"), SHARE)), 31),
    }


holds = lambda found: all(abs(x) < 3.5 if name[0] == "z" else x > 0.001 for name, x in found.items())
keys, groups = [read(line) for line in (HERE / "_rates.txt").open()], defaultdict(list)
assert len({key["key"] for key in keys}) == len(keys)
for key in keys:
    groups[key["engine"], key["t"]].append(key)
    if key["engine"] == "fhe":
        groups["fhe", "all"].append(key)
print(f"by design the test passes {DESIGN:.4f}")
for (engine, t), keys in sorted(groups.items(), key=lambda group: (group[0][0], group[0][1] == "all", group[0][1])):
    total = lambda name: int(sum(key[name] for key in keys))
    picked, found = total("attempts") - total("no_pick"), tests(keys, DESIGN)
    print(f"{engine}, T = {t}: {len(keys)} keys, {total('blocks'):,} blocks, {total('refused')} refused; {total('attempts'):,} attempts, {total('no_pick')} with no pick")
    print("  passed {:,}: {:.4f} ({:.4f} to {:.4f})".format(total("passed"), *interval(total("passed"), picked)),
          "| signed {:,}: {:.4f} ({:.4f} to {:.4f})".format(total("signed"), *interval(total("signed"), total("attempts"))))
    lost = [100 * x for x in interval(total("passed") - total("signed"), total("passed"))]
    print(f"  passed and lost {lost[0]:.2f}% ({lost[1]:.2f} to {lost[2]:.2f}): {total('unfit')} unfit, {total('shut')} with a shut lock;",
          f"refused and opened {total('opened')}" + (f"; the model loses {100 * (1 - FIT[t]):.2f}%" if t in FIT else ""))
    print("  " + ", ".join(f"{name} {x:.2f}" for name, x in found.items()), "| all hold" if holds(found) else "| ONE IS OUT")
    if t == "all" or engine == "clear":
        lean, length, error = total("lean") / total("signed"), total("length") / total("signed"), total("signed") ** -0.5
        print(f"  lean {lean:.4f} +- {error:.4f}, and {length:.4f} with no test; width of the nonce {sum(key['width'] for key in keys) / len(keys):,.0f}")
        print("  largest log2 bounds on u, E + r, the cell and the nonce:", [max(x) for x in zip(*(key["bounds"] for key in keys))])
        if engine == "fhe":
            by_key = list(zip(*(key["bounds"] for key in keys)))
            print("  their caps:", CAPS, "| mean and deviation of a key's largest:", [(round(mean(x), 2), round(pstdev(x), 3)) for x in by_key])
            under = lambda n: 1 / (1 - 0.05 ** (1 / n))
            print(f"  with no refusal, its chance lies at 95% under 1/{under(total('blocks')):,.0f} if blocks are independent, and under 1/{under(len(keys)):,.0f} by keys alone;",
                  "keys needed for", ", ".join(f"1/{m:,}: {math.ceil(math.log(0.05) / math.log(1 - 1 / m)):,}" for m in (1800, 360000)))
        assert total("opened") == 0 and not holds(tests(keys, DESIGN - 0.01)) and length - lean > 5 * error
