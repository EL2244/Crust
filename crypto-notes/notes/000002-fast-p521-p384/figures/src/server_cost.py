"""Server cost of calls of the C implementation, from bench/clock/results/*/pauses.csv:
load()[processor, scenario, curve, op, build][ms] = thousand cycles at the scalar clock; calls back to back are scenario scalar at 0 ms."""
import collections, csv
from clock_data import TOP
HOSTS = {"Ice Lake": "ice-lake-8375c", "Cascade Lake": "cascade-lake", "Sapphire Rapids": "sapphire-rapids",
         "Emerald Rapids": "emerald-rapids", "Granite Rapids": "granite-rapids-counted"}
def load():
    D = collections.defaultdict(dict)
    for cpu, folder in HOSTS.items():
        for r in csv.DictReader(l for l in open(f"{TOP}/results/{folder}/pauses.csv") if l[0] != "#"):
            if int(r["processes"]) >= 3:
                D[cpu, r["scenario"].replace("warm", "scalar"), r["curve"], r["op"], r["library"]][int(r["pause_us"]) / 1000] = float(r["kcycles"])
    return D
