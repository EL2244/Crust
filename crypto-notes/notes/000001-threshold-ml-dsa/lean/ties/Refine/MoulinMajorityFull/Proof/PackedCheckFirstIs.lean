import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Refine.MoulinMajorityFull.Proof.PackedCheckFold
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.StreamHash
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
open MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

structure RunIs (c : ℕ) (ρ : MoulinMajority.Check.Kp) (q : Run) (x : secret.Secret (alloc.vec.Vec field.Kp))
    (y : secret.Secret (alloc.vec.Vec field.Fp)) (rest weight unit : field.Kp) (claims : U64)
    (mixes : secret.Secret (alloc.vec.Vec field.Kp)) (mixed : Usize) : Prop where
  x : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from x).val q.x.length fun e => q.x.getD e 0
  y : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from y).val q.y.length fun e => q.y.getD e 0
  rest : Check.Is4 rest q.rest
  weight : Check.Is4 weight (ρ ^ (q.claims + 1))
  claims : claims.val = q.claims
  mixes : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from mixes).val c q.mixes
  mixed : mixed.val = q.mixed
  unit : Check.Is4 unit q.unit

variable {k c : ℕ} {ρ : MoulinMajority.Check.Kp} {f : ℕ → MoulinMajority.Check.Kp}

theorem step_x (q : Run) (y : Cl) : (Run.step k c ρ f q y).x = q.x ++ y.pairs.map fun p => p.1 • ρ ^ (q.claims + 1) := rfl
theorem step_y (q : Run) (y : Cl) : (Run.step k c ρ f q y).y = q.y ++ y.pairs.map (·.2) := rfl
theorem step_rest (q : Run) (y : Cl) : (Run.step k c ρ f q y).rest = q.rest + y.add • ρ ^ (q.claims + 1) := rfl
theorem step_claims (q : Run) (y : Cl) : (Run.step k c ρ f q y).claims = q.claims + 1 := rfl
theorem step_plain (q : Run) (y : Cl) (h : y.kind ≠ .mixed) : (Run.step k c ρ f q y).mixes = q.mixes ∧
    (Run.step k c ρ f q y).mixed = q.mixed ∧ (Run.step k c ρ f q y).unit = q.unit := by
  simp [Run.step, h]

theorem tab_extend {α β : Type} {R : α → β → Prop} {l : List α} {L M : List β} {d : β}
    (h : Check.Tab R l L.length fun e => L.getD e d) : Check.Tab R l L.length fun e => (L ++ M).getD e d :=
  h.congr fun e he => by rw [List.getD_append _ _ _ _ he]

theorem plain_value {q : Run} {y : Cl} (hk : y.kind ≠ .mixed) {x : secret.Secret (alloc.vec.Vec field.Kp)}
    {yv : secret.Secret (alloc.vec.Vec field.Fp)} {rest weight unit : field.Kp} {claims : U64}
    {mixes : secret.Secret (alloc.vec.Vec field.Kp)} {mixed : Usize} (h : RunIs c ρ q x yv rest weight unit claims mixes mixed)
    {x1 : secret.Secret (alloc.vec.Vec field.Kp)} {y1 : secret.Secret (alloc.vec.Vec field.Fp)}
    (hx1 : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from x1).val (q.x.length + y.pairs.length)
      fun e => (Run.step k c ρ f q y).x.getD e 0)
    (hy1 : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from y1).val (q.y.length + y.pairs.length)
      fun e => (Run.step k c ρ f q y).y.getD e 0)
    {rest1 weight1 : field.Kp} (hr1 : Check.Is4 rest1 (q.rest + y.add • ρ ^ (q.claims + 1)))
    (hw1 : Check.Is4 weight1 (ρ * ρ ^ (q.claims + 1))) {claims1 : U64} (hc1 : claims1.val = claims.val + 1) :
    RunIs c ρ (Run.step k c ρ f q y) x1 y1 rest1 weight1 unit claims1 mixes mixed := by
  obtain ⟨m1, m2, m3⟩ := step_plain (k := k) (c := c) (ρ := ρ) (f := f) q y hk
  refine ⟨?_, ?_, by rw [step_rest]; exact hr1, ?_, by rw [hc1, h.claims, step_claims], by rw [m1]; exact h.mixes,
    by rw [m2]; exact h.mixed, by rw [m3]; exact h.unit⟩
  · rw [step_x, List.length_append, List.length_map]; exact hx1
  · rw [step_y, List.length_append, List.length_map]; exact hy1
  · rw [step_claims]
    refine ⟨hw1.1, ?_⟩
    rw [hw1.2, ← pow_succ']
end Refine.MoulinMajorityFull.Packed
