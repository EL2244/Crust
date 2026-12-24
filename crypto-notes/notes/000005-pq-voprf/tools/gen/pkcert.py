#!/usr/bin/env python3
"""Writes, under lean/Sylvanite, {Spec,Proof}/Math/PkCert/SuiteTables.lean, {Spec,Spec/Lemmas}/Math/PkCert/Suites.lean and Proof/Math/PkCert/Linked.lean
from params/suites.json."""
import textwrap
from put import J as d, put
lst = lambda v: textwrap.fill("[" + ", ".join(str(int(x)) for x in v) + "]", 98, initial_indent="  ", subsequent_indent="  ")
o = ["/-- `cls` of SPEC.md 8.1. -/",
     "def cls (d i : ℕ) : ℕ := if i % d < d / 2 then i % d else d - 1 - i % d", "",
     "def cosT : List ℤ :=", lst(d["cos_t"]), ""]
for N in sorted({s["deg"] for s in d["suites"]}):
    o += [f"theorem cos{N}_ok : cosOk {N} {d['kappa']} (specT cosT {N}) = true := by decide +kernel", ""]
for k, r in d["field"]["rings"].items():
    o += [f"theorem t{k}_eq : PrimeCert.Cat3.t{k} =", lst(r["t"]) + " := by decide +kernel", "",
          f"theorem t{k}_len : PrimeCert.Cat3.t{k}.length = {k} := by decide +kernel", "",
          f"def tt{k} : List ℤ :=", lst(r["tt_upper"]), "",
          f"theorem tt{k}_ok : ttOk PrimeCert.Cat3.t{k} (fun i => tt{k}.getD (cls {k} i) 0) = true := by",
          "  decide +kernel", "",
          f"theorem tt{k}_max : ∀ k < {k}, tt{k}.getD (cls {k} k) 0 ≤ {max(int(x) for x in r['tt_upper'])} := by decide +kernel", ""]
put("\n".join(o), ("Proof/Math/PkCert/SuiteTables", r"\w+_(eq|max)"), "Spec/Math/PkCert/SuiteTables")
o = []
for s in d["suites"]:
    n, p, dd = s["name"].lower(), s["pk"], s["d"]
    g = []
    for i, x in enumerate(p["groups"]):
        bd = "fun _ => 0"
        if x["spectral"]:
            o += [f"def {n}Bd{i} : List ℤ :=", lst(x["bd"]), ""]
            bd = f"fun i => {n}Bd{i}.getD (cls {dd} i) 0"
        g.append(f"⟨{str(x['spectral']).lower()}, {x['f2']}, {x['fb']}, {x['nb']}, {bd}, {x['M']}, {x['e']}⟩")
    o += [f"def {n} : KeyCert where", f"  logN := {s['deg'].bit_length() - 1}", f"  κ := {d['kappa']}", f"  T := specT cosT {s['deg']}",
          f"  g₀ := {g[0]}", f"  g₁ := {g[1]}", f"  g₂ := {g[2]}", f"  B2 := {p['B2']}",
          f"  tt := fun i => tt{dd}.getD (cls {dd} i) 0", f"  σ₁sq := {s['sigma1_sq']}", f"  σv := {s['sigma_v']}", f"  σk := {s['sigma_k']}", "",
          f"theorem {n}_ok : {n}.ok {s['deg']} {s['q']} {dd} = true := by decide +kernel", "",
          f"theorem {n}_fits (P : Params) (hN : P.N = {s['deg']}) (hq : P.q = {s['q']}) (hd : P.d = {dd})",
          f"    (ht : ∀ i : Fin P.d, coeff P.t i = PrimeCert.Cat3.t{dd}.getD i 0) : {n}.Fits P :=",
          f"  ⟨_, t{dd}_len.trans hd.symm, ht, by rw [hN]; exact cos{s['deg']}_ok, tt{dd}_ok,\n    by rw [hN, hq, hd]; exact {n}_ok⟩", ""]
put("\n".join(o), ("Spec/Lemmas/Math/PkCert/Suites", r"\w+_(ok|fits)"), "Spec/Math/PkCert/Suites")
o = ["theorem coeff_ofList (d : ℕ) [NeZero d] (a : List ℤ) (i : Fin d) :",
     "    Neg.coeff (Neg.ofList d a) i = a.getD i 0 := congrFun (Neg.coeff_ofCoeff _) i", ""]
for s in d["suites"]:
    N, n, p, lam = s["name"], s["name"].lower(), s["pk"], s["lam"]
    o += [f"set_option maxRecDepth 4000 in\ntheorem {N}_fits : {n}.Fits {N} :=\n  {n}_fits {N} rfl rfl rfl (coeff_ofList {s['d']} PrimeCert.Cat3.t{s['d']})", "",
          f"theorem {N}_guard : Sound {p['jg']} {lam} {N}.q {n}.B2.toNat {p['tg2']} := sound_{N}_guard", "",
          f"theorem {N}_xi : Sound {s['j1']} {lam} {N}.q ({N}.B ^ 2) {s['t1_sq']} := sound_{N}_xi", "",
          f"theorem {N}_w : Sound {s['j2']} {lam} {N}.q ({N}.W ^ 2) {s['t2_sq']} := sound_{N}_w", "",
          f"/-- The norm bound in `Renyi.lossOk_{N}`. -/",
          f"theorem {N}_F2 : {n}.g₀.F2 + {n}.g₁.F2 + {n}.g₂.F2 = {p['f2_total']} := by decide", ""]
put("\n".join(o), "Proof/Math/PkCert/Linked")
