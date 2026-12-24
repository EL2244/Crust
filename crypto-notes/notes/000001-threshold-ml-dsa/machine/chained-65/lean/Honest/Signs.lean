import Honest.Code
/-! Two further claims: stored shares serve batches, and a phase signs. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical Sig.Assemble

/-- Each batch on stored shares fl of the places G, without a rare event, leaves its signers ready, so that Phase applies to each request. -/
def Serves (o : Ops) (U : Setup) (G : List Place) (f : Nat) (fl : Place → Option File) (y : Y) (k : Key) (x : Nat → Int) : Prop :=
  ∀ C : Crew, C.Sound U → C.hd.kind = .batch → C.hd.kh = some k → C.name = some y → C.file = fl →
    let R := U.par C.hd; let s := session o U C 20
    R.places ⊆ G → R.f = f → (side o U C.hd C.salt (C.rid o U)).wd 1 ≠ .none → ¬ FewP R (C.lanes o U) →
    ∃ d a wh, Ready o U C.hd k x d a s.rs wh (R.codes s.rs.cs) [] 0 s.P ∧ Drawn R (C.lanes o U) s.rs.cs d
/-- t_1 and t_0 = t − 2^13 t_1 as polynomials. -/
noncomputable def high1 (k : Key) (i : Nat) : Rq := ofInts fun j => k.t1 i j
noncomputable def low0 (k : Key) (i : Nat) : Rq := polyQ (k.t.getD · 0) 0 i - high1 k i * 8192
/-- **An honest phase signs** at a selected challenge under four conditions: if the rows of ExpandA are full, z is short, at most 55 hints are set, and
c t_0 − y_2 − c s_2 has entries of size at most 261,120, Assemble returns a signature that the verifier accepts. -/
def SignsC : Prop := ∀ O W h o J k x d a wh un used (l : List (List Nat × Bytes)) (I : List Nat) (M : Bytes) L g, Set O W h o J →
  let U := setup W h; let R := U.par J.C.hd; let rs := (J.run O W o U 20).2; let t := l.length; let P := J.C.after o U l
  (∀ r ∈ l, Shape r.1 ∧ IsBytes r.2) → Ready o U J.C.hd k x d a rs wh un used t P → t < 255 → Shape I → (∀ c ∈ I, c ∈ un) →
  M.head? ≠ some 255 → IsBytes M →
  let s := phaseC O o R rs t I M (J.after O W o U l); let ψ := psiOf o R rs I M s.m1; let A := o.E.xa k.ρ
  evalH o.H (picksOf o.E A R rs.cs wh (evalH o.H (muProg k M)) ψ I) = some L →
  selected x d (withKits I (R.kits rs.cs I) L) = some g → ¬ Stray o R I d P s.m3 (some g) →
  let c := L.getD g 0; let e := (nonces I).getD (g / 2) 0; let wt := wtAt o R k rs wh I ψ g; let κ := offsetOf o k M wt c
  let zz := zOf (polyQ (response o R rs I ψ s.m3 g) 0) (fun _ => 0) κ
  (∀ B, Gives O (Fips.expandA (rhoBytes k.ρ)) B → ∀ r ∈ B, 256 ≤ r.length) → ShortZ zz →
  Sig.Encode.weight (hOf A (high1 k) (toq c) zz (w1Of A wt κ)) ≤ 55 →
  (∀ i, i < 6 → ∀ j, j < 256 → (Sig.cmod (coef (toq c * low0 k i -
    (polyQ (fun n => a.q (2816 * e + n) + ypub R rs.cs rs.h e n) 0 (5 + i) + toq c * polysQ x (5 + i))) j) 8380417).natAbs ≤ 261120) →
  chalIxOf o R I s.m3 = some g ∧ ∃ σ, marks O JCode.j_asm [[], [], asmIn o R k rs wh I M ψ s.m3 g c, M, [], []] = [.reply σ []] ∧
    Gives O (Fips.verify k.pk M σ) (some true)
end Threshold.Moulin.Hon
