"""How many messages the masks of the stateless signer on fixed groups of seeds bear at their own widths
(proofs/stateless-seven.md, section 4, the rows for seven parties).

Run:  python3 stateless_seven_masks.py

It prices nothing. It reads the instances and the stored prices of _data, takes the gap between the instance of the masks and the MLWE instance of
ML-DSA-65 in each cost model, and takes off the loss of Theorem 1, four terms for each of 128 attempts in reach of a message.
Rough: the prices are estimates, and the mask on the response is priced as a Gaussian of its deviation.
"""
import json
import re
import sys
from itertools import product
from math import log2
from pathlib import Path
from statistics import pstdev

from _model import key

MARGINS = Path(__file__).resolve().parent
read = lambda name: json.loads((MARGINS / "_data" / name).read_text())
instances = {**read("yardstick.json")["instances"], **read("rime-gyre.json")["instances"], **read("further.json")["instances"]}
prices, LOSS, bad = read("prices.json"), log2(4 * 128), []
MODELS = (("core-classical", "core-SVP"), ("core-quantum", "quantum core-SVP"), ("estimator-default", "gates"), ("estimator-default-q", "gates with a quantum sieve"))
price = lambda name, model: min(prices[model][key(instances[name])].values())
gap = lambda name, model: price(name, model) - price("mlwe-65", model)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


law = lambda step: pstdev(a + 9 * b + step * c for a, b, c in product(range(-4, 5), range(16), range(2)))
sigma = instances["mlwe-groups-mask"]["secret"]["sigma"]
check(f"U[-4, 4] + 9 U16 + 54 bit has the deviation {law(54):.2f} of the priced instance; control: {law(0):.2f} without the bit", abs(law(54) - sigma) < 0.01 < abs(law(0) - sigma))
row = re.search(r"Stateless signer, masks at their own width\].*?64\}. \| (\S+) \|", (MARGINS / "tables.out").read_text())[1]
margin = lambda name: gap(name, "estimator-default") - LOSS - 64
check(f"for four parties the gap in gates, less the same loss at 2^64 messages, is the margin {row} of the table of variants; control: {margin('mlwe-groups-mask'):.1f} with the masks of a group",
      abs(margin("mlwe-stateless-mask") + float(row[1:])) < 0.06 < abs(margin("mlwe-groups-mask") + float(row[1:])))
print("masks | " + " | ".join(label + ": price, gap, log2 of messages" for _, label in MODELS))
print("the key of ML-DSA-65 | " + " | ".join(f"{price('mlwe-65', model):.1f}" for model, _ in MODELS))
for name, label in (("mlwe-groups-mask", "198 and 18 values"), ("mlwe-groups-mask-wide", "198 and 27 values")):
    print(label + " | " + " | ".join(f"{price(name, model):.1f}, {gap(name, model):.1f}, {gap(name, model) - LOSS:.1f}" for model, _ in MODELS))
print("the wider masks add " + ", ".join(f"{gap('mlwe-groups-mask-wide', model) - gap('mlwe-groups-mask', model):.1f}" for model, _ in MODELS) + " bits")
sys.exit(bool(bad))
