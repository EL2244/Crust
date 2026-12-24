import Refine.RangeKeys.Statement.Valid
import Refine.Nilas.Proof.Signs.Outputs
import Refine.Nilas.Proof.Bodies
/-! # A signature that the coordinator gives verifies -/
noncomputable section
namespace Refine.RangeKeys
open Common Spec
open Refine.Nilas.Signs (w1Encode_flat take_real)

theorem valid : Valid := fun O g x v ctx M t req t' replies seed σ liars hH hk e₁ e₂ e₃ => by
  unfold Key.request at e₁
  dsimp only at e₁
  split at e₁ <;> cases e₁
  rename_i c
  generalize hm : take 64 (O.h (take 64 (O.h x.pk) ++ Nilas.formatted ctx M)) = mu at e₂
  have inv : t'.mu = mu ∧ ∀ y ∈ t'.found, y.ct = take 48 (O.h (mu ++ w1Encode y.w1)) := by
    clear e₃
    induction e₂ with
    | refl => exact ⟨rfl, nofun⟩
    | tail _ s ih =>
      obtain ⟨rs, s, rfl⟩ := s
      unfold Key.open
      split
      · exact ih
      split
      · exact ih
      · exact ⟨ih.1, fun y hy => by rw [← Option.some.inj hy, ← ih.1]; simp only [challenge]⟩
  obtain ⟨y, hy, z, hz⟩ : ∃ y ∈ t'.found, ∃ z, x.assemble y z = some σ := by
    unfold Key.combine at e₃
    dsimp only at e₃
    split at e₃
    · cases e₃
    split at e₃
    · cases e₃
    rename_i y hy
    refine ⟨y, hy, ?_⟩
    split at e₃
    · cases e₃
    split at e₃
    · cases e₃; exact ⟨_, ‹_›⟩
    split at e₃
    · cases e₃
    rename_i z _ _
    cases h : x.assemble y z <;> rw [h] at e₃ <;> cases e₃
    exact ⟨z, h⟩
  rw [Fips204.verify, if_neg (by omega), Refine.Nilas.formatted_eq]
  refine congrArg (some <$> ·) (Fips204.assembleSound _ (.inr (.inl rfl)) _ _ _ _ _ _ _ _ hk ?_ hz)
  rw [w1Encode_flat _ y.w1 fun i => by
    simp only [Fips204.flat, Fin.getElem_fin, Vector.getElem_ofFn]
    exact congrArg (fun j => ((y.w1 j).val : ℤ)) (finProdFinEquiv.apply_symm_apply i), inv.2 y hy, ← hm,
    take_real hH _ (by norm_num), take_real hH _ (by norm_num), take_real hH _ (by norm_num)]
  rfl

end Refine.RangeKeys
