"""Derives from the records in results/ every measured value that the note quotes.

    python3 scripts/values.py numbers    ../tex/numbers.tex
    python3 scripts/values.py table      ../tex/tab-measured.tex
    python3 scripts/values.py readme     the rows of the table in ../README.md
    python3 scripts/values.py stages     results/stages.out: traffic by stage against code/costs.out

The statistics are those of tools/tables.py in note 000006.
"""
import json
import lzma
import re
import sys
from pathlib import Path

RUST = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(RUST / "../../000006-faest/potluck/rust/tools"))
from tables import summarise

FAST, SHORT, FAEST = "gf16-fast-ct", "gf16-short-ct", "EM-128f"
LEAST_TRAFFIC, DEFAULT, FEWER_ROUNDS = "0", "low", "high"   # values of the round price
CORES = {"AMD EPYC 9R14": "Zen~4"}

SUMMARIES = [summary for name in ("mqom", "potluck")
             for summary in summarise(map(json.loads, lzma.open(RUST / f"results/{name}.jsonl.xz", "rt")))]


def case(params, threshold=2, price=DEFAULT, network="lan", protocol="two-round"):
    wanted = dict(params=params, threshold=threshold, round_price=price, network=network, protocol=protocol, batch=1)
    [summary] = [s for s in SUMMARIES if wanted.items() <= s["case"].items()]
    return summary


def median(summary, command, cost):
    return summary[command][cost]["median"]


def presigning(params, threshold, price):
    """Rounds, megabytes and seconds on the two networks. Rounds and bytes do not depend on the network."""
    lan, wan = (case(params, threshold, price, network) for network in ("lan", "wan"))
    rounds, sent = median(lan, "presign", "rounds"), median(lan, "presign", "sent")
    assert (rounds, sent) == (median(wan, "presign", "rounds"), median(wan, "presign", "sent"))
    return (f"{rounds:.0f}", f"{sent / 1e6:.1f} MB",
            f"{median(lan, 'presign', 'wall'):.2f} s", f"{median(wan, 'presign', 'wall'):.1f} s")


def numbers():
    fast, faest = case(FAST), case(FAEST)
    compact = {t: case(FAEST, t, protocol="two-round+sketch") for t in (2, 3)}
    [processor] = {s["build"]["processor"] for s in SUMMARIES}
    model, _, clock = re.sub(r"\((R|TM)\)| Processor| CPU", "", processor).partition(" @ ")
    values = {
        "Rounds": presigning(FAST, 2, DEFAULT)[0],
        "Traffic": presigning(FAST, 2, DEFAULT)[1],
        "PotRounds": presigning(FAEST, 2, DEFAULT)[0],
        "PotTraffic": presigning(FAEST, 2, DEFAULT)[1],
        "PotCompactTraffic": f"{median(compact[2], 'presign', 'sent') / 1e6:.1f} MB",
        "PotCompactTrafficFive": f"{median(compact[3], 'presign', 'sent') / 1e6:.1f} MB",
        "Online": f"{median(fast, 'sign', 'sent') / 1e3:.1f} kB",
        "OnlineLAN": f"about {median(fast, 'sign', 'wall') * 1e3:.0f} ms",
        "OnlineWAN": f"{median(case(FAST, network='wan'), 'sign', 'wall') * 1e3:.0f} ms",
        "PotOnlineLAN": f"about {median(faest, 'sign', 'wall') * 1e3:.0f} ms",
        "PotOnlineWAN": f"{median(case(FAEST, network='wan'), 'sign', 'wall') * 1e3:.0f} ms",
        "StoreCoord": f"{fast['presignature_bytes'] / 1e3:.1f} kB",
        "StoreSigner": re.search(r"record: (\d+ bytes)", (RUST / "results/reference.out").read_text())[1],
        "PotStoreCoord": f"{compact[2]['presignature_bytes'] / 1e3:.1f} kB",
        "KeygenRounds": f"{median(fast, 'keygen', 'rounds'):.0f}",
        "KeygenTraffic": f"{median(fast, 'keygen', 'sent') / 1e3:.1f} kB",
        "Machine": f"an {model} processor" + (" at " + clock.replace("GHz", " GHz") if clock else "")
                   + (f" ({CORES[model]})" if model in CORES else ""),
    }
    print("% Measured values, written by rust/scripts/values.py from rust/results.")
    for name, value in values.items():
        print(r"\newcommand{\num%s}{%s}" % (name, thin_space(value)))


def thin_space(text):
    return re.sub(r"(?<=\d) (?=[kMG]?B|m?s|GHz)", r"\\,", text)


def table():
    names = {FAST: "MQOM fast-ct", SHORT: "MQOM short-ct", FAEST: r"\FP EM-128f"}
    settings = {LEAST_TRAFFIC: "least traffic", DEFAULT: "default", FEWER_ROUNDS: "fewer rounds"}

    def row(params, threshold, price, named=True):
        start = rf"{names[params]} & {threshold} of {2 * threshold - 1} &" if named else " & &"
        cells = map(thin_space, presigning(params, threshold, price))
        return " & ".join([f"{start} {settings[price]}", *cells]) + r"\\"

    print(r"\begin{tabular}{@{}lllrrrr@{}}\toprule")
    print(r"Scheme and set & Key & Setting & rounds & traffic & LAN & WAN\\\midrule")
    rows = [row(params, 2, price, price == LEAST_TRAFFIC) for params in (FAST, FAEST) for price in settings]
    print("\n".join(rows) + r"\midrule")
    print("\n".join(row(*key, DEFAULT) for key in ((SHORT, 2), (FAST, 3), (FAEST, 3))) + r"\bottomrule")
    print(r"\end{tabular}")


def readme():
    names = {FAST: "MQOM fast", SHORT: "MQOM short", FAEST: "FAEST′ EM-128f"}
    for params, threshold in ((FAST, 2), (SHORT, 2), (FAEST, 2), (FAST, 3), (FAEST, 3)):
        cells = [f"{names[params]}, {threshold}-of-{2 * threshold - 1}", *presigning(params, threshold, DEFAULT)]
        print("| " + " | ".join(cells) + " |")


def stages():
    """Without masked wires, trees and leaves cost the traffic counted for S-boxes and four rounds a layer."""
    counts = (RUST / "../code/costs.out").read_text()
    print("2 of 3, no masked wires     trees and leaves   counted   rounds counted   equations")
    for params, name in ((FAST, "MQOM fast-ct"), (SHORT, "MQOM short-ct"), (FAEST, "FAEST' EM-128f")):
        stage = {s["stage"]: s for s in case(params, price=LEAST_TRAFFIC)["breakdown"] if s["activity"] == "evaluate"}
        sent, rounds = (stage["tree"][cost] + stage["leaves"][cost] for cost in ("sent", "rounds"))
        layers, traffic, other = re.search(rf"^{name} +\S+ +\S+ M +(\d+) +(\S+) +(\S+)", counts, re.M).groups()
        counted = float(traffic) - float(other)
        assert abs(sent / 1e6 - counted) < 0.01 * counted and rounds == 4 * int(layers), name
        equations = f"{stage['equations']['sent'] / 1e6:.2f} MB" if "equations" in stage else "-"
        assert params != FAST or f"before batching: {equations}" in counts
        print(f"{name:27} {sent / 1e6:13.2f} MB {counted:6.1f} MB {rounds:8.0f} {4 * int(layers):7} {equations:>11}")


if __name__ == "__main__":
    {"numbers": numbers, "table": table, "readme": readme, "stages": stages}[sys.argv[1]]()
