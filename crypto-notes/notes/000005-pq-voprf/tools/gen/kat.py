#!/usr/bin/env python3
"""Rewrites the data of kat_S in lean/Sylvanite/Witness/RefineKat*.lean from the first session of vectors/S.json."""
import json, pathlib, re
root = pathlib.Path(__file__).resolve().parents[2]
J = json.loads((root / "params/suites.json").read_text())
NH, NP = 8 * J["digest_words"], J["field"]["p_bytes"]
le = lambda b: int.from_bytes(b, "little")
hx = lambda h: f"(Fips202.hex {len(h) // 2} 0x{h or 0})"
for f, suites in (("RefineKat", "V192 B192"), ("RefineKatTagged", "P192T V192T")):
    p = root / f"lean/Sylvanite/Witness/{f}.lean"
    s = p.read_text()
    for n in [n for n in suites.split() if n in {s["name"] for s in J["suites"]}]:
        v = json.loads((root / f"vectors/{n}.json").read_text())
        ek, t = v["key"]["ek"], v["sessions"][0]
        assert t["blind"].get("tag_try", 0) == 0, "the proof needs the tag hash to succeed at once"
        b = bytes.fromhex(ek)
        kid = ", ".join(f"{le(b[i:i + 8])}#64" for i in range(2, 2 + NH, 8))
        key = [str(le(b[i:i + NP])) for i in range(2 + NH, len(b), NP)]
        new = (f"theorem kat_{n} : Kat suites.{n}\n    {hx(ek)}\n    {hx(t['tag'])} {hx(t['inputs'][0])}\n"
               f"    {hx(t['outputs'][0])} :=\n  let kid : Digest := ![{kid}]\n"
               f"  let key : Fin {len(key)} → ℕ := ![" + ",\n    ".join(key) + "]\n")
        if len(key) == 2:
            new += f"  let h : ℕ := hpL {b[1]} 3 0 [encD kid, {hx(t['tag'])}]\n"
        s, c = re.subn(rf"theorem kat_{n} :.*?\]\n(?=  kat_of|  have hs)", lambda _: new, s, flags=re.S)
        assert c == 1, n
    p.write_text(s)
