#!/usr/bin/env python3
"""Time hash-based signatures and FAEST v3 at matched costs (Chapter 15 and Appendix J).

    compare.py            print the tables and draw the figure from the saved timings.json
    compare.py measure    build, test and time everything afresh (about 12 minutes), then report
    compare.py more       add further rounds to the saved timings, then report

Cost models choose the parameter sets, and every chosen set is then timed. A first round of timings
sets the limits, as multiples of SHRINCS's times, and FAEST's model. Times are minima over shuffled
rounds. Searches by the signer are charged as expected tries times measured time per try.
Needs GCC on x86-64, numpy and matplotlib. Set OPENSSL to version 3.5 or later for the cross-check.
"""

import atexit
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path += [str(HERE.parent), str(HERE.parent / "faest")]
import crt
import machine
import params as faest
import search
from search import SHRINCS, SLH_DSA_128S, Params

ROUNDS = 16
BUILDS = {
    "hash_optimized": "g++ -O3 -mavx2 -mbmi2 hashsig.cpp",
    "hash_portable": "g++ -O3 -fno-tree-vectorize hashsig.cpp",
    "faest_optimized": "gcc -O3 -maes -mpclmul -mavx2 -mbmi -mbmi2 -mtune=skylake ../faest/bench.c",
    "faest_portable": "gcc -O3 -fno-tree-vectorize -DPORTABLE ../faest/bench.c",
}
# Repetitions and grinding bits at which FAEST is timed for its model, from 1,600 to 131,072 leaves.
PROBES = [(17, 18), (17, 8), (15, 14), (14, 15), (14, 10), (13, 9), (12, 10), (11, 14), (11, 7)]
PROBES += [(10, 8), (9, 14), (8, 16)]
# SHA-256 compressions that cost as much as one Taproot signature check.
TAPROOT_CHECK = {
    "the SHRINCS specification": 127,
    "Kudinov and Nick, ePrint 2025/2203, section 13.3": 28 / 0.168,
}
# The largest signature that fits a channel's fee payment: ../channel/costs.out's 3367 bytes,
# plus 16 for FAEST's shorter key.
FEE_INPUT = 3383
SLH_DSA_20 = Params(20, 2, 16, 35, 0, 12, 12 << 13, 0)  # from search.out


def key(p):
    return " ".join(map(str, p))


def size(p):
    return search.cost(p)[0] if isinstance(p, Params) else faest.size(*p)


@cache
def work():
    """A temporary directory with the four programs in it."""
    tmp = Path(tempfile.mkdtemp())
    atexit.register(shutil.rmtree, tmp)
    for name, build in BUILDS.items():
        subprocess.check_call([*build.split(), "-o", tmp / name], cwd=HERE)
    return tmp


@cache
def tables(tau, grind):
    crt.write(tau, grind, work())


def run(command):
    return subprocess.check_output(command, shell=True, cwd=work(), text=True)


def once(job):
    build, p = job
    if isinstance(p, Params):
        return {k: float(v) for k, v in (x.split("=") for x in run(f"./hash_{build} bench {key(p)}").split())}
    return json.loads(run(f"./faest_{build} {key(p)} {0.3 + min(1.2, faest.leaves(*p[1:3]) / 2e4)}"))


def time_all(jobs, into):
    """Run the jobs ROUNDS times in random order, and keep the minima."""
    for _, p in jobs:
        if not isinstance(p, Params):
            tables(*p[1:3])
    jobs = random.sample(jobs * ROUNDS, len(jobs) * ROUNDS)
    for (build, p), new in zip(
        jobs, ThreadPoolExecutor(min(6, len(os.sched_getaffinity(0)))).map(once, jobs)
    ):
        assert new["bytes"] == size(p)
        old = into.setdefault(f"{build} {key(p)}", {})
        for k, v in new.items():
            old[k] = (
                old.get(k, 0) + v if k in ("runs", "total", "wots_trials", "pors_trials") else min(old.get(k, v), v)
            )
    return into


def taproot_block(portable_verify, each):
    """Seconds for 80,000 Taproot checks, scaled by portable SHA-256."""
    return 80 * each * portable_verify / search.cost(SHRINCS, 1)[2]


mode = sys.argv[1] if len(sys.argv) > 1 else "report"
if mode not in ("report", "measure", "more"):
    sys.exit(__doc__)
if mode == "measure":
    saved = {"machine": machine.describe(*BUILDS.values())}
    probes = [SHRINCS] * 4 + [(r, *p, 100) for r in ("aes", "em") for p in PROBES]
    saved["model"] = time_all([(b, p) for p in probes for b in ("optimized", "portable")], {})
else:
    saved = json.loads((HERE / "timings.json").read_text())
MODEL = saved["model"]

# SHRINCS's times in ms, to three digits: the limits used to choose sets.
SIGN, VERIFY = (float(f"{MODEL['optimized ' + key(SHRINCS)][k]:.3g}") for k in ("fixed", "verify"))
# Near this verification time, a block of portable FAEST checks costs as much as one of Taproot's.
LOOSE = round(3.4 * VERIFY, 3)
# Seconds for 80,000 Taproot checks, by the higher of our two estimates.
WORST_BLOCK = round(taproot_block(MODEL["portable " + key(SHRINCS)]["verify"], max(TAPROOT_CHECK.values())), 1)


def hash_set(log_signatures, sign, verify):
    """The smallest custom hash-based set within these times, in ms."""
    _, s, v = search.cost(SHRINCS)
    return search.smallest(log_signatures, s * sign / SIGN, v * verify / VERIFY)


def modelled(build, relation, leaves):
    """A line of bench.c's output, interpolated between the probes by the number of leaves."""
    probes = sorted((MODEL[f"{build} {relation} {key(p)} 100"] for p in PROBES), key=lambda t: t["leaves"])
    assert probes[0]["leaves"] <= leaves <= probes[-1]["leaves"]
    return {k: np.interp(leaves, [t["leaves"] for t in probes], [t[k] for t in probes]) for k in probes[0]}


@cache
def faest_options(relation):
    """(bytes, verify ms, sign ms, portable block s, parameters), from the model."""
    rows = []
    for tau in range(8, 27):
        for grind in (g for g in range(1, 24) if crt.tree_moduli(tau, g)):
            if faest.leaves(tau, grind) > faest.leaves(*PROBES[-1]):
                continue  # far too slow to verify
            t, portable = (modelled(b, relation, faest.leaves(tau, grind)) for b in ("optimized", "portable"))
            for t_open in range(60, 129):
                p = relation, tau, grind, t_open
                block = 4000 * portable["verify_ms"] / faest.size(*p)
                rows.append((faest.size(*p), t["verify_ms"], faest.sign_ms(t, *p[1:]), block, p))
    return sorted(rows)


def faest_set(relation, sign, verify, block=1e9):
    """The smallest FAEST set within these times, or None. The relation is "aes" or "em"."""
    return next(
        (p for _, v, s, b, p in faest_options(relation) if v <= verify and s <= sign and b <= block), None
    )


def fastest(relation, most_bytes=1e9):
    """The FAEST set that verifies fastest, among those that sign as fast as SHRINCS."""
    return min((v, n, p) for n, v, s, _, p in faest_options(relation) if s <= SIGN and n <= most_bytes)[2]


def pick(family, sign, verify):
    return (hash_set if isinstance(family, int) else faest_set)(family, sign, verify)


def curve(family, limits):
    return [p for p in dict.fromkeys(pick(family, *x) for x in limits) if p and size(p) < 7800]


# Custom hash-based sets, by log2 of their signature limit, and then FAEST's two forms.
FAMILIES = [20, 30, 40, 64, "aes", "em"]
SWEPT = [20, 40, "aes", "em"]
LIMITS = [(SIGN, VERIFY), (SIGN, LOOSE), (SIGN, LOOSE * 10), (SIGN / 10, LOOSE), (SIGN * 10, LOOSE)]
GRID = {f: [pick(f, *x) for x in LIMITS] for f in FAMILIES}
QUICKEST = [modelled("optimized", r, faest.leaves(*fastest(r)[1:3]))["verify_ms"] for r in ("aes", "em")]
STEPS = sorted([*QUICKEST, LOOSE, LOOSE * 10, *VERIFY * 2 ** (np.arange(-6, 16) / 3)])
BY_VERIFY = {f: curve(f, [(SIGN, v) for v in STEPS]) for f in SWEPT}
BY_SIGN = {f: curve(f, [(s, LOOSE) for s in SIGN * 10 ** (np.arange(-9, 5) / 4)]) for f in SWEPT}
TABLE = {
    "SHRINCS, stateless (less its mode byte)": SHRINCS,
    "SLH-DSA's algorithms, 2^20": SLH_DSA_20,
    "SLH-DSA-SHA2-128s": SLH_DSA_128S,
    "Kudinov-Nick, w = 16": Params(44, 4, 16, 32, 240, 8, 8 << 16, 97),
    **{f"custom, 2^{q}, costs of SHRINCS": GRID[q][0] for q in (40, 30, 20)},
    **faest.STANDARD,
    **{f"FAEST {r}, fastest verifier": fastest(r) for r in ("aes", "em")},
    **{
        f"FAEST {r}, portable block <= {WORST_BLOCK} s": faest_set(r, SIGN, 1e9, WORST_BLOCK)
        for r in ("aes", "em")
    },
    "FAEST em, fastest that fits a fee input": fastest("em", FEE_INPUT),
    "FAEST em, twice the times of SHRINCS": faest_set("em", 2 * SIGN, 2 * VERIFY),
}
TABLE = {name: p for name, p in TABLE.items() if p}


def measure():
    """Test the sets of table 1, and merge new timings into 'saved' and timings.json."""
    for p in TABLE.values():
        if isinstance(p, Params):
            run(f"./hash_optimized test {key(p)}")
            assert run(f"./hash_optimized vector {key(p)}") == run(f"./hash_portable vector {key(p)}")
        else:
            tables(*p[1:3])
            whole = json.loads(run(f"./faest_optimized {key(p)} 0 300"))
            saved.setdefault("whole", {})[key(p)] = whole["mean_sign_ms"]
    # SHRINCS's stateless mode signs the stateful root and the message, here 32 zero bytes in all.
    v = run(f"./hash_optimized vector {key(SHRINCS)}").strip()
    subprocess.check_call(["gcc", "-O2", HERE.parent / "vectors" / "verify.c", "-lcrypto", "-o", work() / "verify"])
    assert run(f"printf '\\n{v[:64] + 32 * '0'},{28 * '0'},,ff{v[64:]},TRUE\\n' | ./verify") == "1 vectors pass\n"
    saved["checks"] = [
        "Each set in table 1 signs and verifies.",
        "Both hash builds give the same signatures, and a change to any byte is rejected.",
        "../vectors/verify.c accepts our stateless SHRINCS signature.",
    ]
    if "OPENSSL" in os.environ:
        v = bytes.fromhex(run(f"./hash_optimized vector {key(SLH_DSA_128S)}"))
        (work() / "pk").write_bytes(bytes.fromhex("3030300b0609608648016503040314032100") + v[:32])
        (work() / "sig").write_bytes(v[32:])
        (work() / "msg").write_bytes(bytes(32))
        saved["checks"].append(
            " ".join(run('"$OPENSSL" version').split()[:2])
            + ", on our SLH-DSA-SHA2-128s signature: "
            + run(
                '"$OPENSSL" pkeyutl -verify -pubin -keyform DER -inkey pk -rawin -in msg -sigfile sig'
                " -pkeyopt message-encoding:0"
            ).strip()
        )
    sets = {p for group in (GRID, BY_VERIFY, BY_SIGN) for ps in group.values() for p in ps if p}
    jobs = [("optimized", p) for p in sets]
    jobs += [(build, p) for p in TABLE.values() for build in ("optimized", "portable")]
    jobs += [("portable", p) for p in TABLE.values() if not isinstance(p, Params)] * 6  # the noisiest
    time_all(jobs, saved)
    (HERE / "timings.json").write_text(
        "{\n" + ",\n".join(f"{json.dumps(k)}: {json.dumps(v)}" for k, v in sorted(saved.items())) + "\n}\n"
    )


def times(p, build="optimized"):
    """(expected signing, worst-case verification) in ms."""
    t = saved[f"{build} {key(p)}"]
    if not isinstance(p, Params):
        # These three do not depend on the number of nodes opened, so sets that differ only in it share them.
        alike = [u for k, u in saved.items() if k.startswith(f"{build} {key(p[:3])} ")]
        t = {**t, **{k: min(u[k] for u in alike) for k in ("verify_ms", "sign_base_ms", "try_ns")}}
        return faest.sign_ms(t, *p[1:]), t["verify_ms"]
    grind = p.m and t["wots_try"] * p.d * search.wots_trials(*p[2:5]) + t["pors_try"] * search.pors_trials(
        *p[5:]
    )
    return t["fixed"] + grind, t["verify"]


def report():
    print(*saved["machine"], *saved["checks"], sep="\n")
    print(f"Sets timed: {sum(k.startswith('optimized') for k in saved)}")
    print(f"Fastest uninterrupted SHRINCS signature: {saved['optimized ' + key(SHRINCS)]['whole']:.0f} ms")
    ran = [(p, saved["optimized " + key(p)]) for q in FAMILIES[:4] for p in GRID[q] if p]
    wots = sum(t["wots_trials"] / p.d / search.wots_trials(*p[2:5]) for p, t in ran)
    pors = sum(t["pors_trials"] / search.pors_trials(*p[5:]) for p, t in ran)
    runs = sum(t["runs"] for _, t in ran)
    print(
        f"Observed / predicted tries over {runs:.0f} signatures: WOTS+C {wots / runs:.2f}, PORS+FP {pors / runs:.2f}"
    )

    print("\n1. Optimized / portable. A block is 4 MB of signatures, on one core.")
    print(f"{'':40} bytes      sign ms        verify ms      block s    parameters")
    for name, p in TABLE.items():
        (s, v), (ps, pv), n = times(p), times(p, "portable"), size(p)
        print(
            f"{name:40} {n:5} {s:6.2f} /{ps:7.1f} {v:7.3f} /{pv:6.2f} {4000 * v / n:6.2f} /{4000 * pv / n:5.1f}  {key(p)}"
        )
    print("Optimized signing in ms: as above, and the mean of whole runs, with any interruptions")
    for name, p in TABLE.items():
        t = saved["optimized " + key(p)]
        mean = t["total"] / t["runs"] if isinstance(p, Params) else saved["whole"][key(p)]
        print(f"{name:40} {times(p)[0]:6.2f} {mean:6.2f}")
    print("A block that exhausts Taproot's budget of 80,000 signature checks, scaled by portable SHA-256:")
    for source, each in TAPROOT_CHECK.items():
        seconds = taproot_block(times(SHRINCS, "portable")[1], each)
        print(f"  {seconds:.1f} s, at {each:.0f} compressions per check ({source})")

    print("\n2. Smallest set under each pair of limits: bytes (measured ms to sign, verify)")
    print("The limits are 1/10, 1 or 10 times SHRINCS's signing, and 1, 3.4 or 34 times its verification.")
    for i, limit in enumerate(LIMITS):
        print("sign <= %g ms, verify <= %g ms" % limit)
        for f in FAMILIES:
            p = GRID[f][i]
            print(f"  {f:>3}:", p and f"{size(p)} (%.1f, %.3f)  {key(p)}" % times(p))

    print("\n3. Size as one time limit varies: bytes (measured ms to sign, verify)")
    for varied, curves in (("verification", BY_VERIFY), ("signing", BY_SIGN)):
        for f, ps in curves.items():
            print(f"{varied}, {f}:", ", ".join(f"{size(p)} (%.1f, %.3f)" % times(p) for p in ps))

    print("\n4. Sensitivity, from the cost models: bytes for custom 2^40, FAEST, FAEST-EM")
    for name, verify, speedup in [
        ("costs of SHRINCS", VERIFY, 1),
        ("the same, FAEST twice as fast", VERIFY, 2),
    ]:
        sets = [pick(40, SIGN, verify)] + [pick(r, speedup * SIGN, speedup * verify) for r in ("aes", "em")]
        print(f"  {name}:", *(p and size(p) for p in sets))

    print("\n5. Bits of security of the 2^20 sets when overused")
    for p in (SLH_DSA_20, GRID[20][0]):
        print(
            f"  {size(p)} bytes:",
            ", ".join(f"2^{q}: {search.security(q - p.h, p.k, p.t, p.m > 0):.0f}" for q in range(20, 31, 2)),
        )

    print("\n6. Ratios")
    s, v = times(SHRINCS)
    for name, p in faest.STANDARD.items():
        print(
            f"  {name} against SHRINCS: {1 - size(p) / 5777:.0%} smaller, signs {s / times(p)[0]:.0f} times "
            f"as fast, verifies in {times(p)[1] / v:.1f} times the time"
        )
    a, b = times(TABLE["Kudinov-Nick, w = 16"]), times(GRID[40][0])
    print(f"  Kudinov-Nick against custom 2^40: sign {a[0] / b[0]:.1f}, verify {a[1] / b[1]:.2f}")
    for name, i in ("signer", 4), ("verifier", 2):
        saving = (f"{f} {1 - size(GRID[f][i]) / size(GRID[f][1]):.0%}" for f in FAMILIES)
        print(f"  Bytes saved by ten times as long for the {name}:", ", ".join(saving))
    error = [
        modelled("optimized", p[0], faest.leaves(*p[1:3]))["verify_ms"] / times(p)[1] - 1
        for r in ("aes", "em")
        for p in BY_VERIFY[r] + BY_SIGN[r]
    ]
    print(f"  Error of the model in FAEST's verification times: {min(error):+.0%} to {max(error):+.0%}")
    few = [faest.leaves(*p) for p in PROBES if p[0] == 17]
    fixed = (np.polyfit(few, [modelled("optimized", r, n)["verify_ms"] for n in few], 1)[1] for r in ("aes", "em"))
    print(
        f"  Seeds: fewest in the search {min(faest.leaves(*p[1:3]) for *_, p in faest_options('aes'))}, "
        f"fast sets {faest.leaves(17, 8)}, small sets {faest.leaves(11, 7)}"
    )
    print("  Verification ms at no seeds, on a line through the probes with 17 repetitions: aes %.2f, em %.2f" % tuple(fixed))


def draw():
    """Chapter 15's figure, written to ../../figures/frontier.svg or to the directory $FIGURES."""
    import matplotlib.pyplot as plt

    plt.rcdefaults()  # so that a local matplotlibrc does not change the figure
    plt.rcParams.update(
        {
            "font.size": 9.5,
            "axes.titlesize": 9.5,
            "svg.hashsalt": "fixed",
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )
    style = {
        40: ("Custom hash-based, $2^{40}$ signatures", "#0072B2", "o"),
        "aes": ("FAEST", "#D55E00", "s"),
        "em": ("FAEST-EM", "#E69F00", "D"),
    }
    fig, (left, right) = plt.subplots(1, 2, figsize=(7, 3.8), sharey=True, layout="constrained")
    fig.suptitle("The smallest stateless signatures that we found", fontweight="bold", fontsize=10.5)
    left.set(
        title=f"More time for the signer\n(verifying within about {LOOSE:.2g} ms)",
        xlabel="Signing time (ms)",
        xlim=(SIGN / 150, SIGN * 12.5),
        ylabel="Signature size (bytes)",
        ylim=(2900, 7400),
    )
    right.set(
        title="More time for the verifier\n(signing as fast as SHRINCS)",
        xlabel="Verification time (ms)",
        xlim=(VERIFY / 3.7, LOOSE * 14),
    )
    for ax, curves, axis, ticks in (
        (left, BY_SIGN, 0, [1, 3, 10, 30, 100, 300]),
        (right, BY_VERIFY, 1, [0.1, 0.3, 1, 3]),
    ):
        for f, (label, color, marker) in style.items():
            x, y = zip(*sorted((times(p)[axis], size(p)) for p in curves[f]))
            ax.plot(x, y, color=color, marker=marker, markersize=3, linewidth=1.3, label=label)
            if ax is right and f == 40:
                ax.plot([x[-1], LOOSE * 14], [y[-1]] * 2, color=color, linewidth=1.3, linestyle=":")
                ax.annotate(
                    "no further gain",
                    (LOOSE * 14, y[-1]),
                    (-3, 5),
                    textcoords="offset points",
                    ha="right",
                    color=color,
                )
        shrincs = times(SHRINCS)[axis], 5777
        ax.plot(*shrincs, "k*", markersize=9)
        ax.annotate("SHRINCS", shrincs, (8, 0), textcoords="offset points", va="center")
        ax.set_xscale("log")
        ax.set_xticks(ticks, map(str, ticks))
        ax.minorticks_off()
        ax.yaxis.set_major_formatter("{x:,.0f}")
        ax.grid(color="0.92", linewidth=0.6)
    fig.legend(*left.get_legend_handles_labels(), loc="outside lower center", ncols=3, frameon=False)
    fig.savefig(Path(os.environ.get("FIGURES", HERE.parent.parent / "figures"), "frontier.svg"), metadata={"Date": None})


if mode in ("measure", "more"):
    measure()
report()
draw()
