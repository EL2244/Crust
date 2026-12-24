#!/usr/bin/env python3
"""Writes the widths of params/suites.json into lean/Sylvanite/Spec/Par.lean, code/core/src/params.rs, code/tokens/src/kind.rs and code/pw/src/envelope.rs."""
import json, pathlib, re
root = pathlib.Path(__file__).resolve().parent.parent
J = json.load(open(root / "params/suites.json")); F = J["field"]; p = int(F["p"]); hw = J["digest_words"]
words = lambda x: -(-int(x).bit_length() // 64)
R = F["rings"]
val = dict(digestWords=hw, digestBytes=8 * hw, digestBits=64 * hw, level=J["level"], limbs=3 * -(-(p.bit_length() + 2) // 87), fpBytes=F["p_bytes"],
           fpWords=words(p), fpBits=p.bit_length() - 1, gWords=words(F["g"]), lWords=words(F["l"]), wideWords=J["wide_words"],
           gBits=int(F["g"]).bit_length() - 1, lBits=int(F["l"]).bit_length() - 1, liftVar=F["lift_var"],
           **{f"t{d}{k}": R[d][v] for d in R for k, v in (("L1", "l1"), ("Sq", "l2sq"))})
def sub(f, pat, new):
    f = root / f; old = f.read_text(); t = re.sub(pat, new, old); t == old or f.write_text(t)
PAR = lambda: sub("lean/Sylvanite/Spec/Par.lean", r"(abbrev (\w+) : Nat := )\d+", lambda m: m[1] + str(val[m[2]]))
rs = dict(HW=hw, DIGEST_BYTES=8 * hw, REF_LEN=1 + 8 * hw, SK_BYTES=3 + 24 * hw, FP_LIMBS=val["limbs"], FP_BYTES=val["fpBytes"], FP_WORDS=val["wideWords"])
RS = lambda: sub("code/core/src/params.rs", r"(const (%s): usize = )\d+" % "|".join(rs), lambda m: m[1] + str(rs[m[2]]))
def lengths(s):
    "the longest key, the shortest and the longest request, and the response, as in code/core/src/sizes.rs"
    w = lambda b, n: -(-n * b // 64); c, p, qb, z = s["client"], s["pk"], s["qb"], s["sizes"]; d = c["k"] + c["ell"] + 1
    lo = z["ct"] + 8 * (hw + 1 + w(qb, c["eta"] * d) + w(s["zb1"], s["j1"]) + w(s["zb2"], s["j2"]) + c["mu"] * w(qb, 2 * s["e"]) + w(qb, s["e"] * d) + w(qb, c["ell"] * (c["rows"] + s["e"])))
    d = p["k"] + p["ell"] + 1; dq = 2 * (d - 1) + p["k"]
    key = 2 + z["pk"] + 8 * (hw + 1 + w(qb, p["eta"] * d) + w(p["zbg"], p["jg"]) + w(qb, p["rho"] * dq) + w(qb, p["ell"] * (p["rows"] + p["rho"] * -(-(dq - d) // p["k"]))))
    return key + 8 * hw * p["ell"] * p["log_d"], lo, lo + 8 * hw * c["ell"] * c["log_d"], z["response"]
for s in J["suites"]: val.update(zip((k + s["name"] for k in ("maxKey", "minReq", "maxReq")), lengths(s)))
if __name__ == "__main__":
    PAR(); RS()
    L = {s["id"]: lengths(s) for s in J["suites"]}; kind = "code/tokens/src/kind.rs"
    sub(kind, r"(0x530(\d) => Some\(k\(value, )(\w+)(, \d+){4}", lambda m: m[1] + (str(rs["REF_LEN"]) if m[3].isdigit() else m[3]) + ", %d, %d, %d, %d" % L[int(m[2])])
    sub(kind, r"(LONGEST_REQUEST: usize = 7 \+ )\d+", lambda m: m[1] + str(max(x[2] for x in L.values())))
    sub("code/pw/src/envelope.rs", r"(ENVELOPE: usize = )\d+", lambda m: m[1] + str(64 + 8 * hw))
