import Glaze.SetCounts.Proof.Counts
/-! # The bound on counts is reached, and each count is needed -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts.Witness
open Finset Matrix
variable {n : ℕ} {W : Type} [AddCommGroup W] {F : Frame n W}

/-- **Witness.** If each set has one release with the charge `Π'`, the count for sets holds and the bound at `ν = 0` is reached. -/
theorem reached (h : F.Sized) (A : Square n) : F.BySet id (fun _ => A) A ∧ F.leaked id (fun _ => A) = (∑ t ∈ Icc 1 F.m, F.sets t * F.weight t) • A :=
  ⟨fun S => by simpa [filter_eq'] using PosSemidef.zero, by simp only [Frame.leaked, id, ← sum_smul, sum_sets h]⟩
theorem not_psd (hn : 0 < n) {x : ℝ} (hx : x < 0) : ¬ (x • (1 : Square n)).PosSemidef := fun p => by
  simpa [hx.not_ge] using p.diag_nonneg (i := ⟨0, by omega⟩)
/-- **Control.** With a second life of all counts, each set has two such releases, and the bound at `ν = 0` fails. -/
theorem set_count_needed (h : F.Sized) (hn : 0 < n) (pos : 0 < ∑ t ∈ Icc 1 F.m, F.sets t * F.weight t) :
    ¬ ((∑ t ∈ Icc 1 F.m, F.sets t * F.weight t) • 1 - F.leaked (fun r : F.Signers × Fin 2 => r.1) fun _ => 1).PosSemidef := by
  simp only [Frame.leaked, ← sum_smul, ← sub_smul, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, ← smul_sum, sum_sets h]
  exact not_psd hn (by simp only [nsmul_eq_mul]; push_cast; linarith)
/-- **Control.** With no total count, enough releases in one set with `w_t > 0` break the bound at each `υ`. -/
theorem total_needed (hn : 0 < n) (S : F.Signers) (pos : 0 < F.weight (F.honest S)) (υ : ℝ) : ∃ k, ¬ ((υ ^ 2 * F.m) • 1 - F.leaked (fun _ : Fin k => S) fun _ => 1).PosSemidef := by
  obtain ⟨k, hk⟩ := exists_lt_nsmul pos (υ ^ 2 * F.m)
  refine ⟨k, ?_⟩
  simp only [Frame.leaked, ← sum_smul, ← sub_smul, sum_const, card_univ, Fintype.card_fin]
  exact not_psd hn (sub_neg.2 hk)
end SetCounts.Witness
