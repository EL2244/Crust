"""Lists the definitions that call themselves twice in one case, or under a function that is returned or summed. Run as written, they repeat work."""
import glob, re, sys

allowed = {
    "DlInt.subs": "all subsets, in a proof",
    "EvCyc.cyc": "the tower of rings in a witness",
    "EvCyc.of": "both halves of the coefficients of a polynomial",
    "KeyPoolBad.psOf": "a state in the proof of an example",
    "SelLms.tree": "both children of a node of a hash tree",
    "VecSha.seq": "the message schedule of SHA-2 in the proofs of test vectors",
}
# The calls are in branches that exclude each other.
apart = {"AdEngGauss.gauss", "LssTagDef.cnt", "LssTagDef.test", "SelLms.climb", "SumRuns.drive", "SumRuns.told"}

def repeats(source):
    for name, body in re.findall(r"^(?:@\[.*?\] |noncomputable |private )*def (?:[\w']+\.)*([\w']+)(.*?)(?=^\S|\Z)", source, re.S | re.M):
        call = r"(?<![\w'])(?<![\s(]\.)" + name + r"(?![\w'.])"
        cases = re.split(r"\n  \| ", body)
        if any(len(re.findall(call, c)) > 1 or re.search(r"(=> fun|[km]sum .*fun) .*" + call, c, re.S) for c in cases):
            yield name

planted = """def a : List K → Nat → K
  | x :: l, j => a l j - x * (match j with
    | 0 => 1
    | j + 1 => a l j)
@[reducible] def b : List K → Nat → K
  | x :: l, j => b l j - x * (if j = 0 then 1 else b l (j - 1))
def c : List K → Nat → K
  | x :: l => fun j => c l j
def d : Nat → K
  | n + 1 => ksum (List.range n) fun j => d n * x j
"""
assert list(repeats(planted)) == ["a", "b", "c", "d"]
found = {f[:-5].split("/")[-1] + "." + n for f in glob.glob("lean/Base/*.lean") + glob.glob("lean/Frm/*.lean") for n in repeats(open(f, encoding="utf8").read())}
faults = sorted(found ^ (set(allowed) | apart))
print(*[f"found and not listed, or the reverse: {n}" for n in faults], f"{len(found)} definitions listed", sep="\n")
sys.exit(bool(faults))
