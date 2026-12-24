import Rime.Proof.Lemmas.Sampler.SEx
import Rime.Proof.Lemmas.Sampler.SHaarBasic

open scoped BigOperators Nat
open PowerSeries

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

theorem ite_eq_smul (P : Prop) [Decidable P] (f : PowerSeries ℝ) :
    (if P then f else 0) = (if P then (1 : ℝ) else 0) • f := by
  split_ifs <;> simp

theorem two_ind_real (D : ℕ) (n : ℤ) (k : ℕ) :
    (2 : ℝ) * (if (2 : ℤ) ^ (D + 1) ∣ n + 2 ^ D * (k : ℤ) then (1 : ℝ) else 0) =
      (if (2 : ℤ) ^ D ∣ n then 1 else 0) + (chiD D n : ℝ) * (-1) ^ k := by
  have := congrArg (fun z : ℤ => (z : ℝ)) (two_ind D n k)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at this
  convert this using 2 <;> split_ifs <;> simp

theorem ES_succ (m : List ℕ) (l : ℕ) (s : ℤ) :
    ES m (l + 1) s = ES m l s * cosS m l + OS m 0 l s * sinS m l := by
  have hmu : (mu m 0 (l + 1) : ℝ) = (mu m 0 l : ℝ) + (m.getD l 0 : ℝ) * 2 ^ l := by
    rw [mu_succ]; push_cast; simp
  unfold ES OS
  rw [ex_succ, smul_mul_assoc, smul_mul_assoc, ex_mul_right, ex_mul_right, ← smul_add, ← ex_add,
    pow_succ, mul_smul, ← ex_smul]
  congr 1
  congr 1
  funext u
  simp only [zero_add, pow_zero, one_mul, cosS, sinS, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ite_eq_smul, ite_eq_smul]
  simp only [smul_mul_assoc, mul_smul_comm, eS_mul, smul_smul]
  have harg : 2 * (((u + 2 ^ l * (k : ℤ) : ℤ)) : ℝ) - (mu m 0 (l + 1) : ℝ) =
      2 * (u : ℝ) - (mu m 0 l : ℝ) + 2 ^ l * (2 * (k : ℝ) - (m.getD l 0 : ℝ)) := by
    rw [hmu]; push_cast; ring
  rw [harg, ← add_smul]
  congr 1
  have h2 := two_ind_real l (u - s) k
  have e : u + 2 ^ l * (k : ℤ) - s = u - s + 2 ^ l * (k : ℤ) := by ring
  rw [e]
  unfold wB at *
  linear_combination ((((m.getD l 0).choose k : ℝ) / 2 ^ m.getD l 0)) * h2

theorem ES_zero (m : List ℕ) (s : ℤ) : ES m 0 s = 1 := by
  unfold ES; simp [ex_zero, mu_zero, eS_zero]

theorem ES_unroll (m : List ℕ) (s : ℤ) : ∀ l : ℕ,
    ES m l s = ∏ i ∈ Finset.range l, cosS m i +
      ∑ i ∈ Finset.range l, OS m 0 i s * sinS m i * ∏ i' ∈ Finset.Ico (i + 1) l, cosS m i'
  | 0 => by simp [ES_zero]
  | l + 1 => by
    rw [ES_succ, ES_unroll m s l, Finset.prod_range_succ, Finset.sum_range_succ, add_mul, Finset.sum_mul]
    have h1 : ∀ i ∈ Finset.range l, OS m 0 i s * sinS m i * (∏ i' ∈ Finset.Ico (i + 1) l, cosS m i') * cosS m l =
        OS m 0 i s * sinS m i * ∏ i' ∈ Finset.Ico (i + 1) (l + 1), cosS m i' := by
      intro i hi
      rw [Finset.prod_Ico_succ_top (by simp at hi; omega), mul_assoc]
    rw [Finset.sum_congr rfl h1]
    simp
    ring

theorem decomp (m : List ℕ) (s : ℤ) :
    PS m * ES m m.length s - 1 = rhoS m + ∑ l ∈ Finset.range m.length, KS m l * OS m 0 l s := by
  rw [ES_unroll, rhoS, cup, Finset.range_eq_Ico, mul_add, Finset.mul_sum]
  unfold KS cup
  rw [← Finset.range_eq_Ico]
  have : ∀ l ∈ Finset.range m.length, PS m * (OS m 0 l s * sinS m l * ∏ i' ∈ Finset.Ico (l + 1) m.length, cosS m i')
      = PS m * sinS m l * (∏ i ∈ Finset.Ico (l + 1) m.length, cosS m i) * OS m 0 l s := by
    intro l _; ring
  rw [Finset.sum_congr rfl this, Finset.range_eq_Ico]
  ring

theorem OS_add_pow (m : List ℕ) (b D : ℕ) (s : ℤ) : OS m b D (s + 2 ^ D) = - OS m b D s := by
  unfold OS
  rw [← smul_neg, ← ex_neg]
  congr 2
  funext u
  rw [show u - (s + 2 ^ D) = (u - s) - 2 ^ D by ring, chiD_sub_pow]
  push_cast
  rw [neg_smul]

theorem antiper_even (g : ℤ → ℝ) (k : ℕ) (hg : ∀ s, g (s + 2 ^ k) = - g s) (i : ℕ) (s : ℤ) :
    g (s + 2 ^ k * (2 * (i : ℤ))) = g s := by
  induction i generalizing s with
  | zero => simp
  | succ i ih =>
    have : s + 2 ^ k * (2 * ((i + 1 : ℕ) : ℤ)) = (s + 2 ^ k * (2 * (i : ℤ)) + 2 ^ k) + 2 ^ k := by push_cast; ring
    rw [this, hg, hg, neg_neg, ih]

theorem antiper_per (g : ℤ → ℝ) (k k' : ℕ) (hkk : k < k') (hg : ∀ s, g (s + 2 ^ k) = - g s) (s : ℤ) :
    g (s + 2 ^ k') = g s := by
  obtain ⟨i, rfl⟩ : ∃ i, k' = k + 1 + i := ⟨k' - (k + 1), by omega⟩
  have := antiper_even g k hg (2 ^ i) s
  rw [← this]; congr 1; push_cast; ring

theorem sum_sq_orth (j : ℕ) (ρ : ℝ) (f : ℕ → ℤ → ℝ) (hf : ∀ l < j, ∀ s, f l (s + 2 ^ l) = - f l s) :
    ∑ s ∈ Finset.range (2 ^ j), (ρ + ∑ l ∈ Finset.range j, f l (s : ℤ)) ^ 2 =
      2 ^ j * ρ ^ 2 + ∑ l ∈ Finset.range j, ∑ s ∈ Finset.range (2 ^ j), f l (s : ℤ) ^ 2 := by
  have h1 : ∀ l < j, ∑ s ∈ Finset.range (2 ^ j), f l (s : ℤ) = 0 := fun l hl =>
    sum_antiperiodic_zero (f l) l (hf l hl) j hl
  have h2 : ∀ l < j, ∀ l' < j, l ≠ l' → ∑ s ∈ Finset.range (2 ^ j), f l (s : ℤ) * f l' (s : ℤ) = 0 := by
    intro l hl l' hl' hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine sum_antiperiodic_zero (fun s => f l s * f l' s) l' (fun s => ?_) j hl'
      rw [antiper_per (f l) l l' h (hf l hl), hf l' hl']; ring
    · refine sum_antiperiodic_zero (fun s => f l s * f l' s) l (fun s => ?_) j hl
      rw [antiper_per (f l') l' l h (hf l' hl'), hf l hl]; ring
  have expand : ∀ s : ℤ, (ρ + ∑ l ∈ Finset.range j, f l s) ^ 2 =
      ρ ^ 2 + 2 * ρ * ∑ l ∈ Finset.range j, f l s +
        ∑ l ∈ Finset.range j, ∑ l' ∈ Finset.range j, f l s * f l' s := by
    intro s; rw [← Finset.sum_mul_sum]; ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_comm (s := Finset.range (2 ^ j)) (t := Finset.range j),
    Finset.sum_comm (s := Finset.range (2 ^ j)) (t := Finset.range j)]
  have h3 : ∑ l ∈ Finset.range j, ∑ s ∈ Finset.range (2 ^ j), f l (s : ℤ) = 0 :=
    Finset.sum_eq_zero fun l hl => h1 l (Finset.mem_range.1 hl)
  have h4 : ∀ l ∈ Finset.range j, ∑ s ∈ Finset.range (2 ^ j), ∑ l' ∈ Finset.range j, f l (s : ℤ) * f l' (s : ℤ) =
      ∑ s ∈ Finset.range (2 ^ j), f l (s : ℤ) ^ 2 := by
    intro l hl
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl fun s _ => by ring
    · intro l' hl' hne
      exact h2 l (Finset.mem_range.1 hl) l' (Finset.mem_range.1 hl') (Ne.symm hne)
    · intro h; exact absurd hl h
  rw [h3, Finset.sum_congr rfl h4]
  push_cast
  ring

end Rime.Lemmas.Sampler.S
