import LowerBounds.Leak.Proof.Numbers
/-! # Refresh: an instance and a control -/
noncomputable section
namespace LowerBounds.Leak.Witness
open Classical Finset Common
open scoped ENNReal

/-- Five shares of each coefficient of a key: four are the numbers `a j i`, cut to `[-10, 10]`, and the last makes the sum. -/
def fiveShares {n : ℕ} (s : Fin n → ℤ) (a : Fin 4 → Fin n → ℝ) : Fin 5 → Fin n → ℝ :=
  Fin.snoc (α := fun _ => Fin n → ℝ) (fun j i => clip 10 (a j i)) fun i => s i - ∑ j, clip 10 (a j i)

theorem abs_clip (x : ℝ) : |clip 10 x| ≤ 10 := by
  simp only [clip, max_def, min_def, abs_le]; split_ifs <;> constructor <;> linarith

/-- With these shares of a stock key, drawn afresh by any rule, `2^17` epochs give all 2,816 coefficients but for a chance
of 1/64. -/
theorem refresh_instance {n E : ℕ} (hn : n ≤ 2816) (hE : 2 ^ 17 ≤ E) (St : Type)
    (P : Signer St (Fin 4 → Fin n → ℝ) (Fin 5)) (st : St) (s : Fin n → ℤ) (hs : size s ≤ 4) :
    (P.run (unif (Fin 5)) E st).toOuterMeasure {L | pooled (fiveShares s) L ≠ s} ≤ 1 / (64 : ℕ) := by
  have h4 : ∀ a i, |fiveShares s a (Fin.last 4) i| ≤ 44 := fun a i => by
    have h1 : |(s i : ℝ)| ≤ 4 := by exact_mod_cast (abs_le_size s i).trans (show (size s : ℤ) ≤ 4 by exact_mod_cast hs)
    have h2 : |∑ j, clip 10 (a j i)| ≤ 40 :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => abs_clip _).trans (by norm_num))
    simp only [fiveShares, Fin.snoc_last]
    exact (abs_sub _ _).trans (by linarith)
  refine (refresh 5 n E 468 44 St _ P st (fiveShares s) s (by norm_num) (by omega) (by norm_num)
    (fun a i => ?_) (fun a j i => ?_) fun a i => ?_).trans ?_
  · rw [Fin.sum_univ_castSucc]; simp only [fiveShares, Fin.snoc_castSucc, Fin.snoc_last]; ring
  · induction j using Fin.lastCases with
    | last => exact h4 a i
    | cast j => simp only [fiveShares, Fin.snoc_castSucc]; linarith [abs_clip (a j i)]
  · rw [Fin.sum_univ_castSucc]
    have h1 : ∑ j : Fin 4, fiveShares s a j.castSucc i ^ 2 ≤ ∑ _j : Fin 4, (10 : ℝ) ^ 2 := sum_le_sum fun j _ => by
      simp only [fiveShares, Fin.snoc_castSucc]
      exact sq_le_sq' (abs_le.1 (abs_clip _)).1 (abs_le.1 (abs_clip _)).2
    have h2 : fiveShares s a (Fin.last 4) i ^ 2 ≤ 44 ^ 2 := sq_le_sq' (abs_le.1 (h4 a i)).1 (abs_le.1 (h4 a i)).2
    norm_num at h1 h2 ⊢
    linarith
  · rw [neg_div]
    have h1 : (n : ℝ) ≤ 2816 := by exact_mod_cast hn
    have h2 : (2 : ℝ) ^ 17 ≤ E := by exact_mod_cast hE
    refine exp_small 21 0 64 (by norm_num) le_rfl ?_ (by norm_num; linarith)
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith

/-- **Control: the same party is always missed.** Two parties hold the shares 1 and 0 of the secret 1, and the adversary
always misses the first. Its estimate is 0 after any number of epochs. -/
theorem fixed_miss (E : ℕ) :
    ((⟨fun _ => pure ((), ()), fun _ _ => ()⟩ : Signer Unit Unit (Fin 2)).run (pure 0) E ()).toOuterMeasure
      {L | pooled (fun _ j (_ : Fin 1) => if j = 0 then 1 else 0) L ≠ 1} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro L hL h
  have h1 : ∀ p ∈ L, ∑ j ∈ univ.erase p.2, (if j = 0 then (1 : ℝ) else 0) = 0 := fun p hp => by
    have : p.2 = 0 := (PMF.mem_support_pure_iff _ _).1 (mem_of_mem_run _ _ _ _ L hL p hp).1
    rw [this]; simp
  have h2 := congrFun h 0
  rw [pooled, List.map_congr_left h1] at h2
  simp at h2

end LowerBounds.Leak.Witness
