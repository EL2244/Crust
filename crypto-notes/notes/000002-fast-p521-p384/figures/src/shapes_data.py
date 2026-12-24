"""The rows of bench/ablations/results/MACHINE/shapes.csv for P-384 (ABLATIONS names another directory)."""
import csv, os
DIR = os.environ.get("ABLATIONS") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../bench/ablations/results")
def rows(machine, comparison, backend="ifma"):
    return [r for r in csv.DictReader(open(f"{DIR}/{machine}/shapes.csv")) if (r["comparison"], r["curve"], r["backend"], r["scenario"]) == (comparison, "P-384", backend, "warm")]
def calls(machine, comparison="shape-256", backend="ifma"):
    """form: (cycles, ratio)"""
    return {r["form"]: (float(r["cycles"]), float(r["ratio"])) for r in rows(machine, comparison, backend)}
def phases(machine, form, backend="ifma"): return {r["form"]: float(r["cycles"]) for r in rows(machine, "phases", backend) if r["base"] == form != r["form"] != "loop of the chain"}
def step(machine, name): return calls(machine, "steps")[name][0]
