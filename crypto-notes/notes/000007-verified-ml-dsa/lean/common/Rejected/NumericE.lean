import Rejected.NumericH
open Finset Real
namespace Rejected
namespace Numeric

/-- Evaluates n before it is passed on. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.casesOn n (k 0) (fun m => k m.succ)
theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

theorem block_le (G : ℕ → ℝ) (c : ℝ) (X Y : ℕ) (h : ∀ t, X ≤ t → t < Y → G t ≤ c) :
    ∑ t ∈ Ico X Y, G t ≤ ((Y - X : ℕ) : ℝ) * c := by
  have := Finset.sum_le_card_nsmul (Ico X Y) G c (fun t ht => h t (Finset.mem_Ico.1 ht).1 (Finset.mem_Ico.1 ht).2)
  rwa [Nat.card_Ico, nsmul_eq_mul] at this

theorem sum_symm (G : ℕ → ℝ) (H : ℕ) :
    ∑ z ∈ Icc (-(H : ℤ)) H, G z.natAbs = G 0 + 2 * ∑ t ∈ Ico 1 (H + 1), G t := by
  induction H with
  | zero => simp
  | succ H ih =>
    have e : Icc (-((H + 1 : ℕ) : ℤ)) ((H + 1 : ℕ) : ℤ)
        = insert (-((H + 1 : ℕ) : ℤ)) (insert ((H + 1 : ℕ) : ℤ) (Icc (-(H : ℤ)) H)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_Icc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ H + 1), Int.natAbs_neg, Int.natAbs_natCast]
    ring

theorem sum_zmod_le {n : ℕ} [NeZero n] (G : ℕ → ℝ) (hG : ∀ t, 0 ≤ G t) :
    ∑ x : ZMod n, G x.valMinAbs.natAbs ≤ G 0 + 2 * ∑ t ∈ Ico 1 (n / 2 + 1), G t := by
  classical
  rw [← sum_symm]
  have h1 : ∑ x : ZMod n, G x.valMinAbs.natAbs
      = ∑ z ∈ (univ : Finset (ZMod n)).image ZMod.valMinAbs, G z.natAbs := by
    rw [Finset.sum_image (fun x _ y _ h => ZMod.injective_valMinAbs h)]
  rw [h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hz
    have := ZMod.natAbs_valMinAbs_le x
    rw [Finset.mem_Icc]; omega
  · intro z _ _; exact hG _

theorem w_natAbs {n : ℕ} [NeZero n] (a : ℝ) (x : ZMod n) : w a ((x.valMinAbs.natAbs : ℕ) : ZMod n) = w a x := by
  rw [ZMod.natCast_natAbs_valMinAbs]; split_ifs
  · rfl
  · exact w_neg a x

theorem size_natCast (t : ℕ) (h : t ≤ 4190208) : size (t : Zq) = t := by
  unfold size
  rw [ZMod.valMinAbs_natCast_of_le_half (by rw [q_val]; omega)]
  exact abs_of_nonneg (Int.natCast_nonneg t)

end Numeric
end Rejected
