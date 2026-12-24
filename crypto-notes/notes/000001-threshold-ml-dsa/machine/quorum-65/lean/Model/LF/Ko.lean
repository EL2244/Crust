import Model.Problems
/-! Solvers that name a shift of t before they see t. -/
namespace E2E
open Lean.Grind MM Fields Classical Skel

abbrev Forger := Sb → Mat → Prog (Bytes ⊕ List Fq) (Y ⊕ List Fq) Sol
def addL (a b : List Fq) : List Fq := tab 1536 fun n => a.getD n 0 + b.getD n 0
def subL (a b : List Fq) : List Fq := tab 1536 fun n => a.getD n 0 - b.getD n 0
/-- The first call inr δ gets g δ. A second one ends the run. -/
def feed (g : List Fq → List Fq) (s : Option (List Fq)) : Bytes ⊕ List Fq → Prog Bytes Y ((Y ⊕ List Fq) × Option (List Fq))
  | .inl x => .ask x fun y => .ret (.inl y, s)
  | .inr δ => if s.isSome then Prog.fail else .ret (.inr (g δ), some δ)
noncomputable def solCheck (sb : Sb) (A : Mat) (t : List Fq) (x : Sol) : Prog Bytes Y Bool :=
  (askH (x.μ ++ Sig.Encode.w1Encode x.w1)).map fun y => decide (x.Ok A t (Env.chal ⟨fun _ => A, sb⟩ y))
/-- B gets t, and its output is checked against t + δ. -/
noncomputable def shifted (B : Forger) (sb : Sb) (A : Mat) (t : List Fq) : Prog Bytes Y Bool :=
  ((B sb A).via (feed fun _ => t) none).bind fun r => solCheck sb A (addL t (r.2.getD [])) r.1
noncomputable def succKL (B : Forger) : Rat :=
  (unifT Sb).E fun sb => matLaw.E fun A => keyLaw.E fun s => ((shifted B sb A (tOf A s)).out sysH).Pr id
/-- **The distinguisher** for MLWE and **the solver** for SelfTargetMSIS. -/
noncomputable def distOf (B : Forger) (A : Mat) (t : List Fq) : Dist Bool := (unifT Sb).bind fun sb => (shifted B sb A t).out sysH
def solveOf (B : Forger) (sb : Sb) (A : Mat) (t : List Fq) : Prog Bytes Y Sol := ((B sb A).via (feed (subL t)) none).map Prod.fst
noncomputable def hard (B : Forger) : Rat := advMLWE (distOf B) + succSTM (solveOf B)
/-- Calls of H. -/
def isH : Bytes ⊕ List Fq → Nat | .inl _ => 1 | .inr _ => 0

end E2E
