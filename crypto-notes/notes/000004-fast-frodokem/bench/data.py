"""Reads raw/CPU.txt, and raw/FOLDER/CPU.txt under the name FOLDER/CPU."""
import collections
import math
import pathlib
import re
import statistics

RAW = pathlib.Path(__file__).resolve().parent / "raw"
CPUS = [
    ("granite-rapids", "Granite Rapids"), ("emerald-rapids", "Emerald Rapids"), ("sapphire-rapids", "Sapphire Rapids"),
    ("ice-lake", "Ice Lake"), ("cascade-lake", "Cascade Lake"), ("zen5", "Zen 5"), ("zen4", "Zen 4"), ("zen3", "Zen 3"),
    ("graviton4", "Graviton 4"), ("graviton3", "Graviton 3"), ("graviton2", "Graviton 2"),
]
SETS = [f"{n}-{g}" for g in ("AES", "SHAKE") for n in (640, 976, 1344)]
LINE = re.compile(r"(\w+) (\S+) (?:FrodoKEM-)?(.+?) us (\S+) (.*)")
ROWS = collections.defaultdict(list)
for cpu in [c for c, _ in CPUS] + ["other-arm"] + [f"{path.parent.name}/{path.stem}" for path in RAW.glob("*/*.txt")]:
    for line in (RAW / f"{cpu}.txt").read_text().splitlines():
        if m := LINE.fullmatch(line):
            row = {k: float(v) for k, v in re.findall(r"(kcyc|kest|lost|speed) (\S+)", m[5])}
            row["us"], row["GHz"] = float(m[4]), [float(x) for x in re.findall(r"\d\.\d\d\b", m[5].partition("GHz")[2])]
            if not math.isnan(row.get("kcyc", math.nan)) and m[2].startswith(("kernels", "s2n", "ports")):
                row["GHz"] = [row["kcyc"] / row["us"]]
            ROWS[cpu, m[1], m[2], m[3]].append(row)
BUILDS = {lib: sorted({key[2] for key in ROWS if key[2].startswith(lib + "-")}) for lib in ("oqs", "team", "wolf")}


def rows(cpu, mode, lib, op):
    """The repeats. For a name in BUILDS, those of the build with the least time."""
    if lib in BUILDS:
        return min((rows(cpu, mode, o, op) for o in BUILDS[lib]), key=lambda r: min((x["us"] for x in r), default=math.inf))
    return ROWS.get((cpu, mode, lib, op), [])


def us(*key):
    """The least time of the repeats."""
    return min((r["us"] for r in rows(*key)), default=math.nan)


def kcycles(*key):
    """The least count of thousands of cycles: from the counter, or else from time and clock."""
    return min((r["kest"] if math.isnan(r["kcyc"]) else r["kcyc"] for r in rows(*key)), default=math.nan)


def ghz(*key):
    """The clocks of the repeat with the least time."""
    return min(rows(*key), key=lambda r: r["us"], default={"GHz": [math.nan] * 9})["GHz"]


def lost(*key):
    """The median over the repeats."""
    return statistics.median([r["lost"] for r in rows(*key)] or [math.nan])
