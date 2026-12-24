#!/usr/bin/env python3
"""Writes lean/Sylvanite/Spec/ParShape.lean and ParSuites.lean, the numbers of the shape and in the bounds of each suite, from params/suites.json and the generated certificates."""
import json, pathlib, re
ROOT = next(p for p in pathlib.Path(__file__).resolve().parents if (p / "params").is_dir()); L = ROOT / "lean/Sylvanite"
read = lambda f: "".join(p.read_text() for d in ("Proof/Math", "Spec/Math", "Spec/Lemmas/Math") for p in [L / d / f] if p.exists())
rates, tags, priv, renyi, nums = map(read, ("Live/Rates.lean", "Live/TagRates.lean", "Privacy/Suites.lean", "Renyi/Suites.lean", "Nizk/Numbers.lean"))
inst = read("Protocol/Instances.lean") + read("Protocol/InstancesMore.lean")
par = lambda k: int(re.search(k + r" : Nat := (\d+)", (L / "Spec/Par.lean").read_text())[1]); digest = par("digestBits")
def most(ok):
    e = 0
    while ok(e + 1): e += 1
    return e
def numbers(s):
    n, N, G, m = s["name"], s["deg"], s["cts"], s["m"]; find = lambda p, t: int(re.search(p, t, re.S)[1])
    a, f, d = (find(rf"{n}_{k} :.*?\(\((\d+) : ℕ\) / 1000\)", rates) for k in ("keyRate", "blindFails", "dummyFails"))
    c = find(rf"lossOk_{n} :.*?\n    \S+ \((\d+) / 1000\)", renyi); gauss = lambda l, k: k * (len(s[l]["steps"]) + 1) + 1
    enc = G * gauss("lad_w", m * N) + G * s["tau"] * (gauss("lad_beta", m * N) + 26 * m * N) + 2 * G * gauss("lad_r", s["n"] * N)
    u1 = 2 * (enc + gauss("lad_y1", s["j1"]) + gauss("lad_y2", s["j2"])) + 256 * find(rf"def c{n} :.*?err := (\d+)", priv); u2 = enc + 1
    kappa = -(-10 ** 6 // (999 - d)); bits = lambda u: 116 - (-(-kappa * u // 1000) - 1).bit_length()
    tag = re.search(rf"{n}_tagFails\b.*?\(2 \^ (\d+|num)", tags, re.S)[1]
    K = max(3, c // a + 1)
    return dict(K=K, qloss=K * (11 if s["mode"] else 3) + 34, simBits=bits(u1 + 2 * u2 + 2), viewBits=bits(u1 + u2 + 1), blindBits=most(lambda e: f ** 32 * 2 ** e <= 1000 ** 32),
                qblindBits=most(lambda e: (f ** 32 * 2 ** 89 + 1000 ** 32) * 2 ** e <= 1000 ** 32 * 2 ** 89), runBits=most(lambda e: (1000 - a) ** 256 * 2 ** e <= 1000 ** 256),
                tagBits=digest if tag == "num" else int(tag), keyRate=a, blindRate=f, dummyRate=d, tries=kappa, mask=c, viewUnits=u1, encUnits=u2,
                zk=find(rf"numA_{n} :[^\n]* (\d+) := by", nums), id=s["id"], points=s["slots"], thin=11 if s["mode"] else 3, deg=s["e"],
                clThr=s["client"]["a"], keyThr=s["pk"]["a"], betaMax=find(rf"{n}_bounded :[^\n]* (\d+) :=", inst), l1=find(rf"{n}_t_l1 :[^\n]* (\d+) :=", inst))
DOC = dict(K="The loss of the reduction.", qloss="The factor of the squared number of queries in quantum forgery.",
           simBits="Bits of privacy per session.", viewBits="The same without the simulator's own attempts.",
           blindBits="Bits of failure of Blind.", qblindBits="The same against quantum queries.", runBits="Bits of failure of KeyGen.", tagBits="Bits of failure of the tag hash.",
           keyRate="Attempts of KeyGen that succeed, per thousand.", blindRate="Attempts of Blind that fail, per thousand.", dummyRate="The same for the simulator.",
           tries="Expected attempts of the simulator, in thousandths.", mask="The loss from the mask of the key proof, in thousandths.",
           viewUnits="The error of a view, in units of 2^-116.", encUnits="The error of an encryption, in units of 2^-116.", zk="Bits of zero knowledge of the oracle proof.",
           id="The number of the suite.", points="Points of the PRF that one request asks for.", thin="The factor of the squared number of queries in the error of the reductions on lists, before the loss K.",
           deg="The degree of the extension field of the client's proof.", clThr="The agreement thresholds of the two proofs.", keyThr="",
           betaMax="The bound on the client's masks.", l1="The l1 norm of t.")
if __name__ == "__main__":
    T = {s["name"]: numbers(s) for s in json.load(open(ROOT / "params/suites.json"))["suites"]}
    o = "/-! The numbers in the bounds of each suite. Written by tools/gen/suite_nums.py; do not edit. -/\nnamespace Sylvanite.Par\n\n"
    for k, d in DOC.items(): o += "".join(("/-- %s -/\n" % d) * (i == 0 and d != "") + f"abbrev {k}_{n} : Nat := {v[k]}\n" for i, (n, v) in enumerate(T.items()))
    ell = max(s[k]["ell"] for s in json.load(open(ROOT / "params/suites.json"))["suites"] for k in ("client", "pk"))
    o += "/-- Blocks that hold the positions drawn from a nonce. -/\nabbrev nonceBlocks : Nat := %d\n" % max(400, 256 * ell // 17 + 1)
    a, b = o.index("/-- The number of the suite"), o.index("/-- Blocks that hold")
    (L / "Spec/ParShape.lean").write_text(o[:o.index("\n\n") + 2].replace("in the bounds", "of the shape") + o[a:b] + "\nend Sylvanite.Par\n")
    (L / "Spec/ParSuites.lean").write_text(o[:a] + o[b:] + "\nend Sylvanite.Par\n")
