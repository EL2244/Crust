import CompressedOracle.Compress
/-! The game of Theorem 16, for any way to answer requests. -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  {cl : Cu → ι} {π : Pic F Cu Y C Pt} {M M' Z : Type} [Fintype M] [Fintype M'] [Fintype Z]
/-- An attacker: steps of weight k, classical requests, and a verdict. -/
inductive Att (π : Pic F Cu Y C Pt) (cl : Cu → ι) (a : ι) (R Pf : Type) [Fintype Pf] : (M : Type) → [Fintype M] → Type 1
  | done {M : Type} {_ : Fintype M} (E : M → Prop) : Att π cl a R Pf M
  | step {M M' : Type} {_ : Fintype M} {_ : Fintype M'} (O : F → Matrix M' M ℂ) (J : M → Finset Pt) (S : M → Finset Cu)
      (J' : M' → Finset Pt) (S' : M' → Finset Cu) (k : ℕ) (rd : π.Reads O J S J' S') (iso : ∀ f, (O f)ᴴ * O f = 1)
      (wt : ∀ m, π.weight cl {a} (J m) (S m) ≤ k) (P : Att π cl a R Pf M') : Att π cl a R Pf M
  | ask {M : Type} {_ : Fintype M} (rq : M → R) (P : Att π cl a R Pf (M × Pf)) : Att π cl a R Pf M
/-- How requests are answered: g is all that is drawn, called or discarded, op r g the branch of the state, pf r g the proof. -/
structure World (C : Type) (cl : Cu → ι) (Y R Pf : Type) where
  G : Type
  [fin : Fintype G]
  pf : R → G → Pf
  op : {M : Type} → [Fintype M] → R → G → (Ix C cl Y M → ℂ) → Ix C cl Y M → ℂ
attribute [instance] World.fin
variable {a : ι} {R Pf : Type} [Fintype R] [Fintype Pf]
/-- the request is measured to be r, and p joins the memory -/
def branch (rq : M → R) (r : R) (p : Pf) (u : Ix C cl Y M → ℂ) : Ix C cl Y (M × Pf) → ℂ :=
  fun x => (if x.2.2.2 = p ∧ rq x.2.2.1 = r then 1 else 0) * u (x.1, x.2.1, x.2.2.1)
namespace Att
def acc (W : World C cl Y R Pf) (b : Prop) : {M : Type} → [Fintype M] → Att π cl a R Pf M → (Ix C cl Y M → ℂ) → ℝ
  | _, _, .done E, u => nn (cut (fun x => E x.2.2 ↔ b) u)
  | _, _, .step O _ _ _ _ _ _ _ _ P, u => P.acc W b (π.hat O *ᵥ u)
  | _, _, .ask rq P, u => ∑ r, ∑ g, P.acc W b (W.op r g (branch rq r (W.pf r g) u))
/-- the sums of k and of √k over the steps, and the number of requests -/
def wsum : {M : Type} → [Fintype M] → Att π cl a R Pf M → ℕ
  | _, _, .done _ => 0
  | _, _, .step _ _ _ _ _ k _ _ _ P => k + P.wsum
  | _, _, .ask _ P => P.wsum
def tsum : {M : Type} → [Fintype M] → Att π cl a R Pf M → ℝ
  | _, _, .done _ => 0
  | _, _, .step _ _ _ _ _ k _ _ _ P => √k + P.tsum
  | _, _, .ask _ P => P.tsum
def asks : {M : Type} → [Fintype M] → Att π cl a R Pf M → ℕ
  | _, _, .done _ => 0
  | _, _, .step _ _ _ _ _ _ _ _ _ P => P.asks
  | _, _, .ask _ P => P.asks + 1
/-- Each request is tested by the step before it: K holds of the memory and f after that step, and makes the request good. -/
def Tested (good : R → F → Prop) : {M : Type} → [Fintype M] → Att π cl a R Pf M → (M → F → Prop) → Prop
  | _, _, .done _, _ => True
  | _, _, .step O _ _ _ _ _ _ _ _ P, _ => P.Tested good fun m' f => ∃ m, O f m' m ≠ 0
  | _, _, .ask rq P, K => (∀ m f, K m f → good (rq m) f) ∧ P.Tested good fun _ _ => True
end Att
end QueryPcd
