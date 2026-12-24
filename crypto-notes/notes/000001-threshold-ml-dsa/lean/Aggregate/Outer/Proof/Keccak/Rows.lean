import Aggregate.Outer.Proof.Keccak.Model
import Aggregate.Outer.Proof.Keccak.Rounds

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Keccak

variable {E : Type} [Field E] [Fintype E] [CharP E 2] {ly : Layout}

omit [Fintype E] [CharP E 2] in
theorem lt_of_mem_banks (h : Fits ly) {b c : ℕ} (hb : b ∈ banks ly c) : b < 2 ^ ly.lf := by
  obtain ⟨-, -, -, -, hn, -⟩ := h
  have hle : ly.nb + ly.na ≤ 2 ^ ly.lf := Nat.le_pow_clog (by norm_num) _
  match c, hb with
  | 0, hb => simp only [banks, mem_range] at hb; omega
  | 1, hb => simp only [banks, mem_Ico] at hb; omega
  | 2, hb => simp only [banks, mem_Ico] at hb; omega
  | c + 3, hb => simp only [banks, mem_Ico] at hb; omega

omit [Fintype E] [CharP E 2] in
theorem mem_banks (h : Fits ly) {b c : ℕ} (hb : b < 2 ^ ly.lf) (hc : c < 4) :
    b ∈ banks ly c ↔ cls ly b = c := by
  obtain ⟨-, -, -, -, hn, -⟩ := h
  unfold cls
  interval_cases c <;> simp only [banks, mem_range, mem_Ico] <;> split_ifs <;> simp <;> omega

theorem row_digits {a lf hi j b : ℕ} (lo : ℕ) (hhi : hi < 2 ^ a) (hj : j < 2) (hb : b < 2 ^ lf) :
    (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ lf * lo))) % 2 ^ a = hi ∧
    (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ lf * lo))) / 2 ^ a = j + 2 ^ 1 * (b + 2 ^ lf * lo) ∧
    (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ lf * lo))) / 2 ^ (a + 1) = b + 2 ^ lf * lo ∧
    (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ lf * lo))) / 2 ^ (a + 1 + lf) = lo := by
  have h2 : (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ lf * lo))) / 2 ^ a =
      j + 2 ^ 1 * (b + 2 ^ lf * lo) := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hhi, zero_add]
  have h3 : (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ lf * lo))) / 2 ^ (a + 1) = b + 2 ^ lf * lo := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, h2, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (by simpa using hj), zero_add]
  refine ⟨?_, h2, h3, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhi]
  · rw [pow_add _ (a + 1), ← Nat.div_div_eq_div_mul, h3, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hb, zero_add]

theorem row_of {a hi j b : ℕ} (ha : ly.lu = a + 3) (lo : ℕ) (hhi : hi < 2 ^ a) (hj : j < 2)
    (hb : b < 2 ^ ly.lf) :
    uOf ly (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ ly.lf * lo))) = lo + 2 ^ 3 * hi ∧
    jOf ly (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ ly.lf * lo))) = j ∧
    bOf ly (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ ly.lf * lo))) = b := by
  obtain ⟨h1, h2, h3, h4⟩ := row_digits lo hhi hj hb
  have e3 : ly.lu - 3 = a := by omega
  have e2 : ly.lu - 2 = a + 1 := by omega
  unfold uOf jOf bOf
  rw [e3, e2, h1, h2, h3, h4]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [pow_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

omit [Fintype E] [CharP E 2] in
theorem sum_rows (h : Fits ly) (p : ℕ → E) (F : ℕ → ℕ → ℕ → E) :
    ∑ t ∈ range (2 ^ ly.fv), eqT ly p t * F (uOf ly t) (jOf ly t) (bOf ly t) =
      ∑ u ∈ range (2 ^ ly.lu), ∑ j ∈ range 2, ∑ b ∈ range (2 ^ ly.lf),
        eqv ly.lu (onU ly p) u * (if j = 1 then onJ ly p else 1 + onJ ly p) *
          eqv ly.lf (onB ly p) b * F u j b := by
  obtain ⟨a, ha⟩ : ∃ a, ly.lu = a + 3 := ⟨ly.lu - 3, by have := h.1; omega⟩
  have hfv : ly.fv = a + (1 + (ly.lf + 3)) := by unfold Layout.fv; omega
  have hlu : ly.lu = 3 + a := by omega
  have hL : ∀ f : ℕ → E, ∑ t ∈ range (2 ^ ly.fv), f t =
      ∑ hi ∈ range (2 ^ a), ∑ j ∈ range 2, ∑ b ∈ range (2 ^ ly.lf), ∑ lo ∈ range (2 ^ 3),
        f (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ ly.lf * lo))) := by
    intro f
    rw [hfv, sum_range_two_pow_add]
    refine sum_congr rfl fun hi _ => ?_
    rw [sum_range_two_pow_add 1 _ fun x => f (hi + 2 ^ a * x)]
    refine sum_congr (by norm_num) fun j _ => ?_
    rw [sum_range_two_pow_add ly.lf 3 fun x => f (hi + 2 ^ a * (j + 2 ^ 1 * x))]
  have hR : ∀ g : ℕ → E, ∑ u ∈ range (2 ^ ly.lu), g u =
      ∑ hi ∈ range (2 ^ a), ∑ lo ∈ range (2 ^ 3), g (lo + 2 ^ 3 * hi) := by
    intro g
    rw [hlu, sum_range_two_pow_add, sum_comm]
  rw [hL, hR]
  refine sum_congr rfl fun hi hhi => ?_
  rw [sum_comm (s := range (2 ^ 3))]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm (s := range (2 ^ 3))]
  refine sum_congr rfl fun b hb => sum_congr rfl fun lo hlo => ?_
  rw [mem_range] at hhi hj hb hlo
  obtain ⟨h1, h2, -, -⟩ := row_digits lo hhi hj hb
  obtain ⟨hu, hjj, hbb⟩ := row_of ha lo hhi hj hb
  rw [hu, hjj, hbb]
  congr 1
  have hT : eqT ly p (hi + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ ly.lf * lo))) =
      eqv a (fun i => p (9 + i)) hi * (eqv 1 (fun i => p (9 + (a + i))) j *
        (eqv ly.lf (fun i => p (9 + (a + (1 + i)))) b *
          eqv 3 (fun i => p (9 + (a + (1 + (ly.lf + i))))) lo)) := by
    unfold eqT
    rw [hfv, eqv_add, h1, h2, eqv_add 1, eqv_add ly.lf 3, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by simpa using hj : j < 2 ^ 1), Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (by simpa using hj : j < 2 ^ 1), zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hb, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hb, zero_add]
  have hU : eqv ly.lu (onU ly p) (lo + 2 ^ 3 * hi) =
      eqv 3 (fun i => p (9 + (a + (1 + (ly.lf + i))))) lo * eqv a (fun i => p (9 + i)) hi := by
    have : eqv (3 + a) (onU ly p) (lo + 2 ^ 3 * hi) =
        eqv 3 (onU ly p) lo * eqv a (fun i => onU ly p (3 + i)) hi := by
      rw [eqv_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
    rw [← hlu] at this
    rw [this]
    congr 1
    · refine eqv_congr (fun i hi => ?_) _
      unfold onU
      rw [if_pos hi]
      congr 1
      omega
    · refine eqv_congr (fun i _ => ?_) _
      unfold onU
      rw [if_neg (by omega)]
      congr 1
      omega
  have hJ : eqv 1 (fun i => p (9 + (a + i))) j = if j = 1 then onJ ly p else 1 + onJ ly p := by
    have e3 : ly.lu - 3 = a := by omega
    unfold onJ
    rw [e3]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp [eqv]
    · simp [eqv]
  have hB : eqv ly.lf (fun i => p (9 + (a + (1 + i)))) b = eqv ly.lf (onB ly p) b := by
    refine eqv_congr (fun i _ => ?_) _
    unfold onB
    congr 1
    omega
  rw [hT, hU, hJ, hB]
  ring

omit [Fintype E] [CharP E 2] in
theorem exists_row (h : Fits ly) {u j b : ℕ} (hu : u < 2 ^ ly.lu) (hj : j < 2)
    (hb : b < 2 ^ ly.lf) : ∃ t < 2 ^ ly.fv, uOf ly t = u ∧ jOf ly t = j ∧ bOf ly t = b := by
  obtain ⟨a, ha⟩ : ∃ a, ly.lu = a + 3 := ⟨ly.lu - 3, by have := h.1; omega⟩
  have hfv : ly.fv = a + 1 + ly.lf + 3 := by unfold Layout.fv; omega
  have hhi : u / 8 < 2 ^ a := by
    rw [ha, pow_add] at hu
    omega
  obtain ⟨h1, h2, h3⟩ := row_of ha (u % 8) hhi hj hb
  obtain ⟨-, -, -, h4⟩ := row_digits (u % 8) hhi hj hb
  refine ⟨_, ?_, by rw [h1]; omega, h2, h3⟩
  have key := (Nat.div_lt_iff_lt_mul (by positivity)).1
    (show (u / 8 + 2 ^ a * (j + 2 ^ 1 * (b + 2 ^ ly.lf * (u % 8)))) / 2 ^ (a + 1 + ly.lf) < 2 ^ 3 by
      rw [h4]; omega)
  rw [hfv, pow_add]
  exact lt_of_lt_of_eq key (mul_comm _ _)

omit [Fintype E] [CharP E 2] in
theorem uOf_lt (h : Fits ly) {t : ℕ} (ht : t < 2 ^ ly.fv) : uOf ly t < 2 ^ ly.lu := by
  obtain ⟨a, ha⟩ : ∃ a, ly.lu = a + 3 := ⟨ly.lu - 3, by have := h.1; omega⟩
  have hfv : ly.fv = ly.lu - 2 + ly.lf + 3 := by unfold Layout.fv; omega
  have e3 : ly.lu - 3 = a := by omega
  have h1 : t / 2 ^ (ly.lu - 2 + ly.lf) < 2 ^ 3 := by
    rw [hfv, pow_add _ _ 3] at ht
    exact Nat.div_lt_of_lt_mul ht
  have h2 : t % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
  unfold uOf
  rw [e3]
  generalize t / 2 ^ (ly.lu - 2 + ly.lf) = x at h1
  rw [ha, pow_add]
  omega

theorem cls_lt (b : ℕ) : cls ly b < 4 := by
  unfold cls
  split_ifs <;> omega

end Aggregate.Iop.Keccak
