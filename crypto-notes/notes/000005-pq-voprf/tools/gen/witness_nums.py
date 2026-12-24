#!/usr/bin/env python3
"""Writes lean/Sylvanite/Witness/Par.lean, the constants of the attacks in Witness/, from params/suites.json. Lean checks them."""
import base64, hashlib, sys
from math import comb, isqrt
from put import ROOT, LEAN, J
sys.path.insert(0, str(ROOT / "params")); import live
up = lambda x: isqrt(x - 1) + 1
DOC = dict(rootV="Bounds on the coefficients of t P_v and of the lifted key, and log2 of about q / 2.", longX="A short key whose squared norm wraps around q, and the norm of t times its second part.",
           oddsBare="One nonce forges the key proof with probability at least 2^-odds, without and with grinding.",
           far="A compressed value that t moves beyond the range of decryption.", blindMax="ClientAlgebra: the bound on a blind, three multipliers and two digits.",
           typW="ClientPlain: typical sizes of w and beta, the error and the multiplier.", probeM="OmuProbes: the range, the ciphertext, the first coefficient of t, and the number of requests.",
           q="Controls: the arguments of numA.")
V = {}
for s in J["suites"]:
    q, dv, du, R, p, c = int(s["q"]), s["dv"], s["du"], J["field"]["rings"][str(s["d"])], s["pk"], s["client"]; l1, t2, t0 = R["l1"], R["l2sq"], R["t"][0]; g = p["groups"][1]
    v = dict(rootV=up(t2 * g["f2"]), rootK=up(p["groups"][2]["f2"]), half=s["qb"] - 1)
    top = q + g["f2"]; x = isqrt(top); y = 0 if top - x * x < 2 ** g["fb"] else isqrt(top - x * x); assert top - x * x - y * y < 2 ** g["fb"] and x + y < 2 ** (p["zbg"] - 1)
    v.update(longX=x, longY=y, longD=up(t2 * y * y + 1))
    odds = lambda gr: next(E for E in range(32, 250) if (2 ** (250 - E) + 1) * 2 ** gr * comb(2 ** p["log_d"], p["ell"]) <= comb(3 * p["k"] + 2 * p["ell"] - 1, p["ell"]) * 2 ** 250)
    v.update(oddsBare=odds(0), odds=odds(p["grind"]))
    far = lambda y: (lambda z: int(s["CL"]) * int(s["B"]) + s["weight"] * int(s["W"]) < s["weight"] * min(z, q - z))(t0 * ((q * y + 2 ** (dv - 1)) >> dv) % q)
    v.update(far=next(y for y in range(2 ** (dv - 1), 0, -1) if far(y)))
    if s["mode"]:
        B = l1 * (int(s["lad_beta"]["max_abs"]) // 2 ** s["kappa_beta"] + 3); E = 2 * (int(s["lad_w"]["max_abs"]) + l1 * live.comp_err(q, dv))
        d1 = (q - E - 1) // (2 * B); b1 = E // d1; d2 = (q - E - 1) // b1; b2 = E // d2; d3 = (q - E - 1) // b2; assert E < d3
        v.update(blindMax=B, mul1=d1, mul2=d2, mul3=d3, digit1=b1, digit2=b2)
    else:
        a, b, D, E = live.plain_witness(J, s); M = int(s["CL"]) // s["weight"]; dec = lambda D, y: (q * y + 2 ** (D - 1)) >> D
        def ok(y):
            C = dec(du, y); W = lambda i: dec(dv, ((q + 2 * C * (i - M)) * 2 ** dv // (2 * t0 * q) + 1) % 2 ** dv)
            return all(q < 2 * (W(i) * t0 - C * (i - M)) and 2 * (W(i) * t0 + C * M) < 3 * q and 2 * (W(i) * t0 - C * (i - M + 1)) < q and -q < 2 * (W(i) * t0 - C * M)
                       and 2 * (W(i) + C * M) < q for i in range(2 * M))
        v.update(typW=a, typB=b, plainE=E, plainD=D, probeM=M, probeY=next(y for y in range(1, 999) if ok(y)), tHead=t0, probes=2 * s["n"] * s["deg"] * M,
                 q=q, qb=s["qb"], psi=s["psi"][str(2 ** c["log_d"])], k=c["k"], rows=c["rows"], ell=c["ell"], eta=c["eta"], thr=c["a"])
    for k, x in v.items(): V.setdefault(k, []).append(f"abbrev {k}_{s['name']} : Nat := {x}\n")
old, new = bytes([3] * (8 * J["digest_words"] + 1)), bytes([3] + [4] * 8 * J["digest_words"])
entry = lambda k, a, b: '{"not-after":%d,"not-before":%d,"token-key":"%s","token-type":21251}' % (b, a, base64.b64encode(k).decode())
text = ('{"issuer-request-uri":"","token-keys":[%s,%s]}' % (entry(new, 820800, 4000000), entry(old, 0, 1814400))).encode()
DOC["listingLen"] = "TokDesk: the text of the list of keys, and SHA-256 of the two keys."
for k, x in dict(listingLen=len(text), listingText="0x" + text.hex(), sumOld="0x" + hashlib.sha256(old).hexdigest(), sumNew="0x" + hashlib.sha256(new).hexdigest()).items(): V[k] = [f"abbrev {k} : Nat := {x}\n"]
(LEAN / "Witness/Par.lean").write_text("/-! The constants of the attacks. Written by tools/gen/witness_nums.py; do not edit. -/\nnamespace Sylvanite.Par\n\n" +
    "".join((f"/-- {DOC[k]} -/\n" if k in DOC else "") + "".join(x) for k, x in V.items()) + "\nend Sylvanite.Par\n")
