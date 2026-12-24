import Rime.Proof.Lemmas.Hybrids.CLine

open Finset Matrix

set_option maxRecDepth 8000

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball mem_ball weight)

lemma even_card_of_shift128 (S : Finset (Fin 256)) (h : ∀ k ∈ S, k + 128 ∈ S) : Even S.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun k : Fin 256 => k.val < 128)
  have hbij : (S.filter fun k : Fin 256 => ¬ k.val < 128).card = (S.filter fun k : Fin 256 => k.val < 128).card := by
    refine Finset.card_nbij' (fun k => k + 128) (fun k => k + 128) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [coe_filter, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨h k hk.1, ?_⟩
      rw [Fin.val_add]; have := k.isLt; norm_num; omega
    · intro k hk
      simp only [coe_filter, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨h k hk.1, ?_⟩
      rw [Fin.val_add]; have := k.isLt; norm_num; omega
    · intro k _; simp only; rw [add_assoc, show (128 : Fin 256) + 128 = 0 from rfl, add_zero]
    · intro k _; simp only; rw [add_assoc, show (128 : Fin 256) + 128 = 0 from rfl, add_zero]
  rw [← hsplit, hbij]
  exact ⟨_, rfl⟩

lemma exists_mul_eq_128 : ∀ m : Fin 256, m ≠ 0 → ∃ n : Fin 256, n * m = 128 := by decide

lemma shift128_of_shift (S : Finset (Fin 256)) {m : Fin 256} (hm : m ≠ 0) (h : ∀ k ∈ S, m + k ∈ S) :
    ∀ k ∈ S, k + 128 ∈ S := by
  have hit : ∀ t : ℕ, ∀ k ∈ S, k + t • m ∈ S := by
    intro t
    induction t with
    | zero => intro k hk; simpa using hk
    | succ t ih =>
      intro k hk
      have := h _ (ih k hk)
      rw [succ_nsmul]
      convert this using 1
      abel
  obtain ⟨n, hn⟩ := exists_mul_eq_128 m hm
  have hval : ∀ t : ℕ, (t • m).val = (t * m.val) % 256 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod, Nat.succ_mul]
  have e : n.val • m = 128 := Fin.ext (by rw [hval, ← Fin.val_mul, hn])
  intro k hk
  have := hit n.val k hk
  rwa [e] at this

lemma abs_rho_le (c : Fin 256 → ℤ) (hc : c ∈ ball 49) (m : Fin 256) :
    |rmul (cR c) (conj (cR c)) m| ≤ ((univ.filter fun k : Fin 256 => c k ≠ 0 ∧ c (m + k) ≠ 0).card : ℝ) := by
  have hv := (mem_ball.1 hc).1
  have hab : ∀ k, |cR c k| = if c k ≠ 0 then 1 else 0 := by
    intro k; unfold cR; rcases hv k with h | h | h <;> simp [h]
  have h1 : |rmul (cR c) (conj (cR c)) m| ≤ ∑ j, |cR c (m - j)| * |conj (cR c) j| := by
    unfold rmul
    simp only [Matrix.mulVec, dotProduct, nega]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    split_ifs <;> simp [abs_mul]
  have hconj : ∀ j, |conj (cR c) j| = |cR c (-j)| := by
    intro j; unfold conj; split_ifs with h
    · subst h; simp
    · simp [abs_neg]
  simp only [hconj] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← Fintype.sum_equiv (Equiv.neg (Fin 256)) (fun k => |cR c (m + k)| * |cR c k|) _ (fun k => by
    simp [sub_eq_add_neg])]
  simp only [hab, mul_ite, mul_one, mul_zero, ite_and]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : c k ≠ 0 <;> by_cases h2 : c (m + k) ≠ 0 <;> simp [h1, h2]

lemma abs_rho_le_48 (c : Fin 256 → ℤ) (hc : c ∈ ball 49) {m : Fin 256} (hm : m ≠ 0) :
    |rmul (cR c) (conj (cR c)) m| ≤ 48 := by
  refine (abs_rho_le c hc m).trans ?_
  set S := univ.filter fun k : Fin 256 => c k ≠ 0
  have hS : S.card = 49 := (mem_ball.1 hc).2
  have hsub : (univ.filter fun k : Fin 256 => c k ≠ 0 ∧ c (m + k) ≠ 0) ⊆ S := by
    intro k hk; simp only [mem_filter, mem_univ, true_and, S] at hk ⊢; exact hk.1
  have hle := Finset.card_le_card hsub
  rw [hS] at hle
  have hne : (univ.filter fun k : Fin 256 => c k ≠ 0 ∧ c (m + k) ≠ 0).card ≠ 49 := by
    intro h49
    have heq : (univ.filter fun k : Fin 256 => c k ≠ 0 ∧ c (m + k) ≠ 0) = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hS, h49])
    have hclosed : ∀ k ∈ S, m + k ∈ S := by
      intro k hk
      rw [← heq] at hk
      simp only [mem_filter, mem_univ, true_and, S] at hk ⊢
      exact hk.2
    have hev := even_card_of_shift128 S (shift128_of_shift S hm hclosed)
    rw [hS] at hev
    exact absurd hev (by decide)
  have : (univ.filter fun k : Fin 256 => c k ≠ 0 ∧ c (m + k) ≠ 0).card ≤ 48 := by omega
  exact_mod_cast this

theorem energy_le_336 : ∀ c ∈ ball 49, energy c ≤ 112896 := by
  intro c hc
  unfold energy
  have hsum : ∑ m ∈ univ.erase (0 : Fin 256), |rmul (cR c) (conj (cR c)) m| ≤ 2352 := by
    have htot := line_sum_abs_rmul (cR c) (conj (cR c))
    rw [line_sum_abs_conj, line_sum_abs_ball hc] at htot
    have h0 : |rmul (cR c) (conj (cR c)) 0| = 49 := by
      rw [rho0, sum_sq_ball hc]; norm_num
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin 256)), h0] at htot
    linarith
  calc ∑ m ∈ univ.erase (0 : Fin 256), rmul (cR c) (conj (cR c)) m ^ 2
      ≤ ∑ m ∈ univ.erase (0 : Fin 256), 48 * |rmul (cR c) (conj (cR c)) m| := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (abs_rho_le_48 c hc (mem_erase.1 hm).1) (abs_nonneg _)
    _ = 48 * ∑ m ∈ univ.erase (0 : Fin 256), |rmul (cR c) (conj (cR c)) m| := by rw [Finset.mul_sum]
    _ ≤ 112896 := by linarith

end Rime.Lemmas.Hybrids.C
