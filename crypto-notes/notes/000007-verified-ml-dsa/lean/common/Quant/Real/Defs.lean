import Quant.Model
import Ring.Real
namespace Skel.QL
open Skel Skel.Q Sig Sig.Real Lean.Grind

/-- Sums and expectations with real terms. -/
noncomputable def rsum {ι : Type} : List ι → (ι → ℝ) → ℝ
  | [], _ => 0
  | x :: u, f => f x + rsum u f
noncomputable def ER {β : Type} (d : Dist β) (f : β → ℝ) : ℝ := rsum d.atoms fun p => ofRat p.2 * f p.1

variable {X Y : Type}
section
variable (R : Reg X Y)
abbrev VR := R.B → ℝ
noncomputable def nrmR (v : VR R) : ℝ := rsum R.uB fun b => v b * v b
noncomputable def appR (M : R.B → R.B → ℝ) (v : VR R) : VR R := fun b => rsum R.uB fun c => M b c * v c
def orcR (h : X → Y) (v : VR R) : VR R := fun b => v (R.act (h (R.pt b)) b)
/-- A rational state as a real one. -/
def up (w : R.V) : VR R := fun b => ofRat (w b)
end

/-- An instrument with real matrices. -/
structure InsR (R : Reg X Y) (β : Type) where
  l : List β
  M : β → R.B → R.B → ℝ
  le : ∀ v, rsum l (fun o => nrmR R (appR R (M o) v)) ≤ nrmR R v

/-- **Quantum algorithms with real amplitudes.** -/
inductive RP (R : Reg X Y) (Q A : Type) (α : Type) : Type 1
  | ret (x : α)
  | ask (q : Q) (k : A → RP R Q A α)
  | coin {β : Type} (d : Dist β) (k : β → RP R Q A α)
  | meas {β : Type} (I : InsR R β) (k : β → RP R Q A α)
  | qry (ov : Table X Y) (k : RP R Q A α)

namespace RP
variable {R : Reg X Y} {Q A Q' A' α β τ σ : Type}
def Budget (c : Q → Nat) (cq : Nat) : RP R Q A α → Nat → Prop
  | ret _, _ => True
  | ask q k, n => c q ≤ n ∧ ∀ a, Budget c cq (k a) (n - c q)
  | coin d k, n => ∀ b, d.Supp b → Budget c cq (k b) n
  | meas _ k, n => ∀ o, Budget c cq (k o) n
  | qry _ k, n => cq ≤ n ∧ Budget c cq k (n - cq)
/-- The weight of the payoff g on the table h, against the steps st, from the state v, which is not normalised. -/
noncomputable def run [DecidableEq X] (h : X → Y) (st : Step σ Q A) (g : α × σ → Rat) : RP R Q A α → VR R → σ → ℝ
  | ret x, v, s => nrmR R v * ofRat (g (x, s))
  | ask q k, v, s => ER (st s q) fun r => run h st g (k r.1) v r.2
  | coin d k, v, s => ER d fun b => run h st g (k b) v s
  | meas I k, v, s => rsum I.l fun o => run h st g (k o) (appR R (I.M o) v) s
  | qry ov k, v, s => run h st g k (orcR R (over ov h) v) s
end RP

/-- A context: draw ω, hand idx ω to the player, run it against the steps st from s0, and pay g in [0, 1]. -/
structure Ctx (ι Q A α : Type) : Type 1 where
  Ω : Type
  D : Dist Ω
  idx : Ω → ι
  σ : Ω → Type
  st : ∀ ω, Step (σ ω) Q A
  s0 : ∀ ω, σ ω
  g : ∀ ω, α × σ ω → Rat
  test : ∀ ω, Test (g ω)

variable {ι Q A α : Type}
/-- Its value on classical programs … -/
def Ctx.val (C : Ctx ι Q A α) (P : ι → Prog Q A α) : Rat :=
  C.D.E fun ω => ((P (C.idx ω)).run (C.st ω) (C.s0 ω)).E (C.g ω)
/-- … and on real algorithms: the table is read as in QP.den. -/
noncomputable def Ctx.valR [DecidableEq X] {R : Reg X Y} (C : Ctx ι Q A α) (lift : Prog X Y (X → Y) → Prog Q A (X → Y))
    (T : ι → RP R Q A α) : ℝ :=
  ER C.D fun ω => ER ((lift (readAll R.y0 R.pts)).run (C.st ω) (C.s0 ω)) fun r =>
    RP.run r.1 (C.st ω) (C.g ω) (T (C.idx ω)) (up R R.v0) r.2
/-- The game G is the context C. -/
def Rep (G : (ι → Prog Q A α) → Rat) (C : Ctx ι Q A α) : Prop := ∀ P, G P = C.val P
open Classical in
/-- **The value of the game G on a real algorithm.** It does not depend on the context that is chosen (realVal_eq). -/
noncomputable def realVal [DecidableEq X] {R : Reg X Y} (G : (ι → Prog Q A α) → Rat) (lift : Prog X Y (X → Y) → Prog Q A (X → Y))
    (T : ι → RP R Q A α) : ℝ := if h : ∃ C, Rep G C then (Classical.choose h).valR lift T else 0

end Skel.QL
