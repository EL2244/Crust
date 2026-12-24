import Honest.Stmt
import Model.PB.Alg
/-! Notions for the rounds after the engines and for phases. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

/-- A group of places that carries sharings of degree f. -/
structure Grp (G : List Place) (f : Nat) : Prop where
  nodup : G.Nodup
  dp : Distinct ptP G
  dq : Distinct ptQ G
  len : 2 * f + 1 ≤ G.length
/-- The entries e are shares of the vector v, place by place. -/
def FitVec (f : Nat) (G : List Place) (e : Place → Vec) (v : Vec) : Prop :=
  (∀ t, Fit ptP f G (fun j => (e j).p.getD t 0) (v.p.getD t 0)) ∧ ∀ t, Fit ptQ f G (fun j => (e j).q.getD t 0) (v.q.getD t 0)
/-- The processes at G know their place, group and degree, and agree on the keys of pairs. -/
structure Team (U : Setup) (G : List Place) (f : Nat) (P : Place → SP) : Prop where
  me : ∀ i ∈ G, (P i).i = i ∧ ((P i).at U).G = G ∧ ((P i).at U).f = f
  pk : ∀ i ∈ G, ∀ j ∈ G, j ≠ i → (P i).pk j = (P j).pk i
/-- The part of outputs below the private values. -/
def lowOf (o : Sec) : Sec := ⟨fun n => if n < pv then o.p n else 0, o.q⟩
/-- The bit of the test, in the field. -/
def bitOf (x : Nat → Int) (d : BatchDraw) (z : Nat × Nat × Sig.NP Int) : FP := if Accepts x d z then 1 else 0
/-- The value that opens for z. -/
def vOf (x : Nat → Int) (d : BatchDraw) (z : Nat × Nat × Sig.NP Int) : FP :=
  ((rowL.expo x (d.nonce z.1) z.2.2 + (d.nonceKit (z.2.1 / 2)).kept (z.2.1 % 2) : Int) : FP)
end
end Threshold.Moulin.Hon
