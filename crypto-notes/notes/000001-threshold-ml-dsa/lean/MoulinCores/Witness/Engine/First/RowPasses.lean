import MoulinCores.Witness.Engine.First.Passes
import MoulinCores.Witness.Engine.First.Row
import MoulinCores.Proof.Engine.Rules
import SeedEngine.Main

/-! # A batch of attempts with tags passes on the row 13 of 25 -/
noncomputable section
namespace MoulinCores.Run.Rows
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness Run.Witness
attribute [-instance] Slots.primeQ
/-- On this row a batch of one attempt with tags in use passes on the messages of the engine, for all tag keys, but for a small chance. -/
theorem row_passes : ∃ F : Frame (Tagged.row alone.dev), F.most = 128 ∧ F.tagged ∧
    ∀ (C : Finset _) (C' : Sets _ _), C ⊆ C'.1 → ∃ (X : F.Rules C C') (write : _) (back : _), First.Tagged (fun _ => univ) X (Common.q ^ 11) ∧
      ∀ c g K d s₁ known w lead,
      let u := Honest.Tags.plan X c .attempts g K d s₁ known w write lead back
      (∀ v ∈ (Tagged.row alone.dev).signers c, ∃ a, u.prog.Loose (.tagLow a v) ∧ u.prog.Loose (.tagTop a v)) ∧ (∃ j, u.Honest j) ∧
      mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ 4 * (13 * (15 / (Common.q ^ 11 : ℕ))) := by
  let F := resize (Tagged.frame alone.dev) 13 9000
  refine ⟨F, rfl, rfl, fun C C' h => ?_⟩
  obtain ⟨read, write, rd⟩ := readable F (.refl _) C C'
  obtain ⟨e⟩ := exists_pairs (Tagged.roomy alone.dev) C C'
  have small : Common.q ^ 11 ≤ 2 ^ 260 := le_trans (by norm_num) (pow_le (m := 253) (by norm_num))
  let X : F.Rules C C' := ⟨fun o => layout e o, read⟩
  have J : Joined X (Common.q ^ 11) := ⟨(Tagged.late_own Tagged.late_ok), Tagged.frame_ok _ _ _, Tagged.setting_ok _ _ _ h,
    packed_ok e (Tagged.frame_ok _ _ _) (Tagged.roomy alone.dev) (fun _ => (fun _ => none, fun _ _ => default)) read (fun _ _ _ h => nomatch h),
    ((Tagged.tagged alone.dev (Tagged.late_own Tagged.late_ok) h read).choose_spec.1).fields⟩
  have all := Tagged.widen_all alone.dev 13 9000 (F := Tagged.base) fun _ => rfl
  refine ⟨X, fun _ => write, (fun _ b => Empty.elim b), ⟨J, rfl, all⟩, fun c g K d s₁ known w lead => ?_⟩
  intro u
  refine ⟨fun v hv => ⟨⟨0, by decide⟩, ?_, ?_⟩, ?_, (Honest.Tags.passes_tagged X c .attempts g programsGood SeedEngine.Proof.Honest.passesAlways _ K d s₁ known w _ lead _ J (by decide)
    (fun _ => rfl) rd (fun _ b _ => Empty.elim b)).trans ?_⟩
  · exact ⟨_, _, _, if_pos ⟨rfl, ⟨rfl, Nat.one_pos⟩, hv⟩⟩
  · exact ⟨_, _, _, if_pos ⟨rfl, ⟨rfl, Nat.one_pos⟩, hv⟩⟩
  · have : #C < 25 := lt_of_le_of_lt ((card_le_card h).trans_eq C'.2) (by decide)
    obtain ⟨j, hj⟩ : ∃ j, j ∉ C := by
      by_contra! z
      have : C = univ := eq_univ_of_forall z
      subst this
      rw [card_univ, Fintype.card_fin] at this
      exact absurd this (by decide)
    exact ⟨j, all c (mem_univ j), hj⟩
  · unfold Program.nodeChance
    refine (sum_le_card_nsmul _ _ ((13 : ENNReal) * (15 / ((Common.q ^ 11 : ℕ) : ENNReal))) fun r _ => ?_).trans ?_
    · refine mul_le_mul' ?_ (ENNReal.div_le_div_left (Nat.cast_le.2 (J.fields.2 r)) _)
      rcases r with _ | _ | _
      · exact (by norm_num : ((List.replicate 13 8).length : ENNReal) ≤ 13)
      · exact (by norm_num : (([] : List ℕ).length : ENNReal) ≤ 13)
      · exact (by norm_num : ((List.replicate 13 8).length : ENNReal) ≤ 13)
    · rw [nsmul_eq_mul]
      refine mul_le_mul' ?_ le_rfl
      have : (univ : Finset (F.setting C C').Rg).card = 4 := by rfl
      rw [this]; norm_num

end MoulinCores.Run.Rows
