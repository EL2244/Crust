import Pingo.Engine.Proof.Basic
/-! Points in a subfield give the terms of the model with one field. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


theorem up_emb {K F : Type} [Field K] [Field F] [CharP K 2] [CharP F 2] (emb : K →+* F) (b : Bit) : emb (up K b) = up F b := by
  have : b = 0 ∨ b = 1 := by revert b; decide
  rcases this with rfl | rfl <;> simp

theorem subfield : Subfield := fun K F _ _ _ _ emb T f π bit => by
  let π' : Places T F := ⟨fun j => emb (π.x j), emb.injective.comp π.inj, fun j => (map_ne_zero emb).2 (π.ne j)⟩
  letI := ZMod.algebra K 2
  letI := ZMod.algebra F 2
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (emb.toAddMonoidHom.toZModLinearMap 2)
    (LinearMap.ker_eq_bot.2 emb.injective)
  refine ⟨π', bit.comp g.toAddMonoidHom, fun _ => rfl, fun y => congrArg bit (LinearMap.congr_fun hg y), fun j => ?_,
    fun p j => ?_, fun T' C x μ e p => ?_⟩
  · simp [Places.weight, π', map_prod]
  · simp [Places.point, Places.phi, π', map_sum, map_prod]
  · have m : ∀ q, C.mask (fun q => emb (μ q)) q = emb (C.mask μ q) := fun q => by
      unfold Circuit.mask; split_ifs <;> simp
    have w : ∀ w, C.wire (fun i => emb (x i)) (fun q => emb (μ q)) e w = emb (C.wire x μ e w) := fun w => by
      unfold Circuit.wire
      rw [map_list_sum, List.map_map]
      refine congrArg _ (List.map_congr_left fun s _ => ?_)
      cases s <;> simp [Circuit.src, m, up_emb]
    simp only [Circuit.opened, Circuit.form, Circuit.linear, m, w, map_add, map_list_sum, List.map_map, comp_def, map_mul, up_emb]

end Pingo.Engine.Proof
