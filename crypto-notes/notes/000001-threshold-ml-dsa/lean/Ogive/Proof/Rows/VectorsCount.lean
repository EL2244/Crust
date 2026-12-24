import Ogive.Statement.Vectors
import Common.Tools.Ring
import Fips204.Witness.Keccak
/-! # Lines count and shifted, by the kernel -/
noncomputable section
namespace Ogive.Ints
open Common Finset
open AllLive (wt shift)
open Fips204.Twin (now now_eq)
namespace Lines
/-- The coefficient P of the product with the challenge of the line, as a sum over its 49 places. -/
def product (x : ℕ → ℤ) (P : ℕ) : ℤ := ∑ t ∈ range 49, (-1) ^ t * if 5 * t ≤ P % 256 then x (P - 5 * t) else -x (P + 256 - 5 * t)
theorem scale_places {n : ℕ} (x : ℕ → ℤ) (i : Fin (n * 256)) : scale testChallenge (fun p : Fin (n * 256) => x p) i = product x i := by
  have e : i.val = i.divNat * 256 + i.modNat := by simp only [Fin.coe_divNat, Fin.coe_modNat]; omega
  have m : i.val % 256 = i.modNat := rfl
  rw [product, m, e, scale, ringMul, ← Equiv.sum_comp (Equiv.subLeft i.modNat)]
  generalize i.divNat = j, i.modNat = k
  set F : ℕ → ℤ := fun d => if d ≤ k.val then x (j * 256 + k - d) else -x (j * 256 + k + 256 - d) with hF
  have step (d : Fin 256) : (if k - d ≤ k then testChallenge (k - (k - d)) else -testChallenge (k - (k - d))) * x (finProdFinEquiv (j, k - d)) =
      (if d.val % 5 = 0 ∧ d.val < 245 then (-1) ^ (d.val / 5) else 0) * F d := by
    rw [sub_sub_cancel, finProdFinEquiv_apply_val, hF]
    change _ = testChallenge d * _
    simp only [Fin.le_def, Fin.val_sub]
    by_cases c : d.val ≤ k.val
    · rw [if_pos c, if_pos (by omega)]; congr 2; omega
    · rw [if_neg c, if_neg (by omega), neg_mul_comm]; congr 3; omega
  simp only [Equiv.subLeft_apply, Int.cast_id, step]
  rw [Fin.sum_univ_eq_sum_range fun d => (if d % 5 = 0 ∧ d < 245 then (-1) ^ (d / 5) else 0) * F d]
  refine (sum_of_injOn (5 * ·) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h) (fun t h => ?_) (fun d _ h => ?_) fun t h => ?_).symm
  · simp only [mem_coe, mem_range] at h ⊢; omega
  · rw [if_neg fun c => h ⟨d / 5, by rw [coe_range, Set.mem_Iio]; omega, Nat.mul_div_cancel' (by omega)⟩, zero_mul]
  · rw [mem_range] at h
    rw [if_pos (show 5 * t % 5 = 0 ∧ 5 * t < 245 by omega), Nat.mul_div_cancel_left _ (by omega)]

/-! ## The same on natural numbers, for values in [-6, 6] that are held plus 6 -/
def signed (t e : ℕ) : ℕ := cond (Nat.beq (Nat.mod t 2) 0) e (Nat.sub 12 e)
theorem signed_eq (t : ℕ) {e : ℕ} (h : e ≤ 12) : (signed t e : ℤ) = (-1) ^ t * (e - 6) + 6 := by
  change ((cond (Nat.beq (t % 2) 0) e (12 - e) : ℕ) : ℤ) = _
  rcases t.even_or_odd with c | c
  · rw [c.neg_one_pow, Nat.even_iff.1 c]; simp
  · rw [c.neg_one_pow, Nat.odd_iff.1 c]; change ((12 - e : ℕ) : ℤ) = _; omega
def terms (f : ℕ → ℕ) (P k t : ℕ) : ℕ := t.rec 0 fun t r => now (Nat.mul 5 t) fun d => Nat.add r <|
  cond (Nat.ble d k) (signed t (f (Nat.sub P d))) (signed (Nat.succ t) (f (Nat.sub (Nat.add P 256) d)))
theorem terms_eq {f : ℕ → ℕ} (h : ∀ p, f p ≤ 12) (P k : ℕ) : ∀ t, (terms f P k t : ℤ) =
    (∑ s ∈ range t, (-1) ^ s * if 5 * s ≤ k then (f (P - 5 * s) - 6 : ℤ) else -(f (P + 256 - 5 * s) - 6)) + 6 * t
  | 0 => rfl
  | t + 1 => by
    have e : terms f P k (t + 1) = _ := now_eq (5 * t) fun d => terms f P k t +
      cond (Nat.ble d k) (signed t (f (P - d))) (signed (t + 1) (f (P + 256 - d)))
    rw [e, sum_range_succ, Nat.cast_add, terms_eq h P k t, Bool.cond_eq_ite]
    simp only [Nat.ble_eq]
    split_ifs <;> rw [signed_eq _ (h _)] <;> push_cast <;> ring
def fast (f : ℕ → ℕ) (P : ℕ) : ℤ := now P fun P => now (Nat.mod P 256) fun k => (terms f P k 49 : ℤ) - 294
theorem fast_eq {f : ℕ → ℕ} (h : ∀ p, f p ≤ 12) (P : ℕ) : product (fun p => f p - 6) P = fast f P := by
  rw [fast, now_eq, now_eq, terms_eq h, product]
  exact (add_sub_cancel_right _ _).symm
def entry (a P : ℕ) : ℕ := Nat.mod (Nat.add (Nat.mul (Nat.mul a P) P) P) 13
theorem shift_eq (a : ℕ) (z : ℤ) (h : z = a) : shift testChallenge (testVector z 13 13) =
    (fun p : Fin (5 * 256) => fast (entry a) p, fun p : Fin (6 * 256) => fast (fun P => entry a (Nat.add 1280 P)) p) := by
  subst h
  have b (P) : entry a P ≤ 12 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have e (P : ℕ) : (entry a P : ℤ) - 6 = (a * P * P + P) % 13 - 13 / 2 := rfl
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · refine .trans (congrArg (scale testChallenge · p) (funext fun q => ?_)) ((scale_places _ p).trans (fast_eq b p))
    exact (e q).symm
  · refine .trans (congrArg (scale testChallenge · p) (funext fun q => ?_)) ((scale_places _ p).trans (fast_eq (fun _ => b _) p))
    rw [e, Nat.add_eq, Nat.cast_add]; rfl
end Lines
open Lines

theorem countVectors : CountVectors := by
  refine ⟨fun r m => ?_, fun r m => ?_⟩
  · rw [Row.count, shift, one_scale, one_scale]
    revert r
    decide +kernel
  · rw [Row.count, shift_eq 10 10 rfl]
    revert r
    decide +kernel
end Ogive.Ints
