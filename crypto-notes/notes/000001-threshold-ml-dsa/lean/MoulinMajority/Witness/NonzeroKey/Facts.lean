import Moulin.Proof.Chain.OneKey
import MoulinMajority.Witness.NonzeroKey.Plan
open Shared.Gauss Moulin Moulin.Proof Moulin.Proof.OneKey
noncomputable section
namespace MoulinMajority.Witness.Keyed
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Shared.Gauss (conj)

def unit : Fin 256 → ℤ := fun k => if k = 0 then 1 else 0
theorem conj_unit : conj unit = unit := funext fun m => by
  by_cases h : m = 0
  · simp [conj, h]
  · simp [conj, unit, h]
theorem conj_zero : conj 0 = 0 := funext fun m => by simp [conj]
theorem times_unit (a : Fin 256 → ℤ) (k) : times a unit k = a k := by
  rw [times, sum_eq_single 0] <;> simp +contextual [unit]
theorem times_nil (a : Fin 256 → ℤ) (k) : times a 0 k = 0 := by simp [times]
theorem part_one (j : Fin 5) : part s₁.1 j = if j = 3 then unit else 0 := funext fun k => by
  have v : (finProdFinEquiv (j, k)).val = k + 256 * j := rfl
  have := k.2
  simp only [part, s₁, v, unit, ite_apply, Pi.zero_apply, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | rfl | omega
theorem part_two (j : Fin 6) : part s₁.2 j = if j = 5 then unit else 0 := funext fun k => by
  have v : (finProdFinEquiv (j, k)).val = k + 256 * j := rfl
  have := k.2
  simp only [part, s₁, v, unit, ite_apply, Pi.zero_apply, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | rfl | omega
theorem paired_key (a b : ℤ) (x : Pair) (k) : Proof.paired a b x s₁ k = a * part x.1 3 k + b * part x.2 5 k := by
  rw [Proof.paired, sum_eq_single 3, sum_eq_single 5, part_one, part_two, if_pos rfl, if_pos rfl, conj_unit, times_unit, times_unit]
  · intro j _ h; rw [part_two, if_neg h, conj_zero, times_nil]
  · simp
  · intro j _ h; rw [part_one, if_neg h, conj_zero, times_nil]
  · simp
theorem gram_key (k) : Proof.gram Class.c32.row s₁ k = 425 * unit k := by
  rw [Proof.gram, paired_key, part_one, part_two, if_pos rfl, if_pos rfl]
  simp only [Class.row]; push_cast; ring
theorem gram'_key (k) : gram' Class.c32.row s₁ k = 17 * unit k := by
  rw [gram', gram_key]
  simp only [Class.row]; push_cast; omega
theorem sides_unit (f : Fin 256 → ℤ) (h : ∀ k, unit k = 0 → f k = 0) : sides f = 0 :=
  sum_eq_zero fun k hk => h k (if_neg fun e => by have := (mem_filter.1 hk).2.1; rw [e] at this; simp at this)
theorem sides_key : sides (gram' Class.c32.row s₁ · ^ 2) = 0 := sides_unit _ fun k h => by rw [gram'_key, h]; rfl
theorem sum_small {f : Fin 256 → ℤ} {b : ℤ} (h : ∀ k, |f k| ≤ b) : |∑ k, f k| ≤ 256 * b :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ b fun k _ => h k).trans (by simp))
theorem tilt_small {x : Pair} (h1 : size x.1 ≤ 1000) (h2 : size x.2 ≤ 1000) :
    |logRatio Class.c32.row x s₁ Live.fineBall| ≤ 10 ^ 8 := by
  have c := Live.fine_small
  have a : |∑ i, Live.fineBall i * cross Class.c32.row x s₁ i| ≤ 256 * 25000 := sum_small fun i => by
    have u := abs_le.1 (size_le.1 h1 (finProdFinEquiv (3, i)))
    have v := abs_le.1 (size_le.1 h2 (finProdFinEquiv (5, i)))
    have w : |cross Class.c32.row x s₁ i| ≤ 25000 := by
      rw [cross, paired_key, abs_le]; simp only [Class.row, part]; push_cast at *; omega
    rw [abs_mul]
    exact (mul_le_mul (c i) w (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have b : |times Live.fineBall (conj Live.fineBall) 0| ≤ 256 * 1 := sum_small fun e => by
    have u : |conj Live.fineBall e| ≤ 1 := by unfold conj; split_ifs; exacts [c _, by rw [abs_neg]; exact c _]
    have v : |if e ≤ 0 then Live.fineBall (0 - e) else -Live.fineBall (0 - e)| ≤ 1 := by
      split_ifs; exacts [c _, by rw [abs_neg]; exact c _]
    rw [abs_mul]
    exact (mul_le_mul v u (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [logRatio, sides_unit _ fun k h => by rw [gram_key, h, mul_zero, mul_zero], gram_key, show unit 0 = 1 from rfl]
  have := abs_le.1 a; have := abs_le.1 b
  exact abs_le.2 ⟨by omega, by omega⟩
theorem val_small {m : ℤ} {x : Fp} (e : x = m) (h0 : 0 ≤ m) (h1 : m < 16476570255361) : (x.val : ℤ) = m := by
  rw [e, ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1
theorem admitted_near {t : ℤ} (h : |t| ≤ 10 ^ 8) : Admitted Class.c32.row ((t : Fp) + ((2 ^ 41 : ℕ) : Fp)) 0 := by
  rw [abs_le] at h
  have hi : min (2 ^ 37 * 0 + 2 ^ 37) Moulin.P - 1 = 137438953471 := by norm_num
  have a := val_small (x := (t : Fp) + ((2 ^ 41 : ℕ) : Fp) - ((137438953471 : ℕ) : Fp)) (m := t + 2 ^ 41 - 137438953471)
    (by push_cast; rfl) (by omega) (by omega)
  have b := val_small (x := (t : Fp) + ((2 ^ 41 : ℕ) : Fp) - ((2 ^ 37 * 0 : ℕ) : Fp)) (m := t + 2 ^ 41)
    (by push_cast; ring) (by omega) (by omega)
  simp only [Admitted, hi, Class.row]
  omega
theorem key_facts : KeyFacts := by
  refine ⟨⟨size_le.2 fun i => ?_, size_le.2 fun i => ?_⟩, ⟨?_, ?_⟩, ?_, fun h => ?_,
    fun x h1 h2 => admitted_near (tilt_small h1 h2)⟩
  · simp only [s₁]; split_ifs <;> norm_num
  · simp only [s₁]; split_ifs <;> norm_num
  · rw [gram'_key]; simp [unit, Class.row]
  · rw [sides_key]; simp
  · have a : ((gram' Class.c32.row s₁ 0 : ℤ) : Fp).val ≤ Class.c32.row.cap0 := by
      have := val_small (x := ((17 * 1 : ℤ) : Fp)) rfl (by norm_num) (by norm_num)
      rw [gram'_key, show unit 0 = 1 from rfl]
      simp only [Class.row]; omega
    have b : ((sides (gram' Class.c32.row s₁ · ^ 2) : ℤ) : Fp).val ≤ Class.c32.row.cap1 := by
      rw [sides_key, Int.cast_zero, ZMod.val_zero]; exact Nat.zero_le _
    simp only [bits, a, b, decide_true]
  · simpa [s₁] using congrFun h ⟨1280, by norm_num⟩
end MoulinMajority.Witness.Keyed
