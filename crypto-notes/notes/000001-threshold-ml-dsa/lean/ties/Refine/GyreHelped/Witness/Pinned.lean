import Refine.GyreHelped.Witness
/-! # A key refuses a false t under the true kid -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Common
open gyre_helped

/-- Two valid public values have one kid, one matrix and one shape, and differ in t. A holder key and a helper key serve the first and
refuse the second. -/
def FalseT : Prop := Wide → ∃ (P P' : Setting) (p p' : key.Public) (k : key.HolderKey) (y : HolderKey P) (l : key.HelperKey) (z : HelperKey P),
  IsPublic p P ∧ IsPublic p' P' ∧ p'.kid = p.kid ∧ P'.a = P.a ∧ (pinOf p').shape = (pinOf p).shape ∧ P'.t ≠ P.t ∧
  IsHolderKey k y ∧ IsHelperKey l z ∧ k.serves p = ok true ∧ l.serves p = ok true ∧ k.serves p' = ok false ∧ l.serves p' = ok false
theorem falseT : FalseT := fun _ => by
  obtain ⟨rho, A, hA⟩ := expands
  let S (t : Vec 6 Fq) : Setting := ⟨(rho, Fips204.toMat A), t, List.replicate 64 0, 2, 2, 3, 1, 1, 1, rfl, by decide, by decide⟩
  obtain ⟨p, hp⟩ := exists_public (S 0) rfl ⟨A, hA, rfl⟩
  obtain ⟨p', hp'⟩ := exists_public (S 1) rfl ⟨A, hA, rfl⟩
  obtain ⟨k, hk⟩ := exists_holderKey (P := S 0) ⟨(0 : Fin 2), 0, 0, 0, fun _ => .replicate 32 0, fun _ => .replicate 32 0⟩
    (fun _ => rfl) fun _ => rfl
  obtain ⟨l, hl⟩ := exists_helperKey (P := S 0) ⟨(0 : Fin 3), 0, fun _ => .replicate 32 0, fun _ => .replicate 32 0⟩
    (fun _ => rfl) fun _ => rfl
  have ne : (S 1).t ≠ (S 0).t := fun e => one_ne_zero (congrFun e 0)
  have no {kid x} (a : Pinned kid x p) : decide (Pinned kid x p') = false :=
    decide_eq_false fun b => ne (congrArg Setting.t (one_setting hp' hp b a))
  exact ⟨_, _, p, p', k, _, l, _, hp, hp', Aeneas.Std.Array.ext _ _ (bytes_injective (hp'.kid.trans hp.kid.symm)), rfl,
    Aeneas.Std.Array.ext _ _ ((List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq) (hp'.shape.trans hp.shape.symm)), ne, hk, hl,
    hk.serves hp, hl.serves hp, by rw [holder_serves, no (hk.pin.serves hp hk.kid)], by rw [helper_serves, no (hl.pin.serves hp hl.kid)]⟩
end Refine.GyreHelped.Witness
