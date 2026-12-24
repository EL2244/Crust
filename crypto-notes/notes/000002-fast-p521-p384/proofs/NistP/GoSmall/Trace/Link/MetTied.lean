import NistP.GoSmall.Trace.Link.Met
/-! # The calls that run, with their arguments and results named -/
namespace NistP.GoSmall.Words
open Isa NistP.Edge NistP.Edge.Sym

/-- A call of u reads x, runs, and leaves y in what it writes. -/
def RanOn (P : Program) (X : Outside) (u : Sum) (x : List W) (R : List W → Prop) : Prop :=
  ∃ m args v m' y, P.Loaded m ∧ Ins m u.objs u.params args x ∧ Ran P X u.name args m v m' ∧
    Ins m' u.objs (writtenVals u.params args).1 (writtenVals u.params args).2 y ∧ R (y ++ if u.ret then [BitVec.ofNat 64 (v.nat.getD 0)] else [])

/-- STATUS: each theorem of this form speaks of a call that runs on the given contents and leaves a result in the relation. -/
theorem ActsOn.ran {P u Q R} (a : ActsOn P u Q R) {c} (f : Fit u.objs c) (w) (q : Q (given c w u.params)) (X) : RanOn P X u (given c w u.params) (R (given c w u.params)) :=
  have ⟨l, i, p⟩ := premises P a.1 f w
  have ⟨_, _, r, _, _, _, k, j, _⟩ := a.2 X _ _ _ l i p q
  ⟨_, _, _, _, _, l, i, r, j, k⟩

/-- The signature of which a theorem speaks. -/
abbrev ActsOn.sum {P u Q R} (_ : ActsOn P u Q R) : Sum := u
end NistP.GoSmall.Words

namespace NistP.GoSmall.Trace.Link.Tie
open Isa NistP.GoSmall.Words NistP.Edge NistP.Edge.Sym

/-- STATUS: mul runs on limbs 2^59 and leaves their product; pick and entry run with the digit 7, which meets their conditions. -/
theorem conditions_ran (arm X) :
    RanOn (Elements.textOn arm) X (ActsOn.sum (Elements.mul521_acts (arm := arm))) (.replicate 18 (2 ^ 59))
      (fun y => Weight 1 y ∧ (val 58 y : ZMod params521.p) = val 58 (List.replicate 9 (2 ^ 59)) * val 58 (List.replicate 9 (2 ^ 59))) ∧
    (∃ x, Digit 6 4 x ∧ RanOn (Elements.textOn arm) X (ActsOn.sum (Elements.pick384_4_acts (arm := arm))) x fun _ => True) ∧
    (∃ x, Named 8 9 4 x ∧ RanOn Varm64.text X (ActsOn.sum Varm64.entryTrios384_4) x fun _ => True) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m, a, v, m', y, l, i, r, j, k⟩ := ActsOn.ran (Elements.mul521_acts (arm := arm)) (c := fun _ => .replicate 9 (2 ^ 59)) (.of (by decide +kernel)) (fun _ => 0) trivial X
    have w : Weight 7 (List.replicate 9 (2 ^ 59 : W)) := by unfold Weight; decide +kernel
    exact ⟨m, a, v, m', y, l, i, r, j, k _ _ (by decide +kernel) rfl rfl w w⟩
  · have q := (Elements.pick384_4_acts (arm := arm))
    obtain ⟨m, a, v, m', y, l, i, r, j, -⟩ := q.ran (c := fun i => .replicate (if i = 2 then 48 else 6) 0) (.of (by decide +kernel)) (fun _ => 7) (by unfold Digit; decide +kernel) X
    exact ⟨_, by unfold Digit; decide +kernel, m, a, v, m', y, l, i, r, j, trivial⟩
  · obtain ⟨m, a, v, m', y, l, i, r, j, -⟩ := Varm64.entryTrios384_4.ran (c := fun i => .replicate (if i = 2 then 64 else 9) 0) (.of (by decide +kernel)) (fun _ => 7) (by unfold Named; decide +kernel) X
    exact ⟨_, by unfold Named; decide +kernel, m, a, v, m', y, l, i, r, j, trivial⟩
end NistP.GoSmall.Trace.Link.Tie
