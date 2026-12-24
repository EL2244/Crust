import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinMajorityFull.Proof.Game.Field
import Shared.Gauss.Hints.HintRing
import MoulinMajority.Model.Task
open Moulin MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Finset Moulin.Proof
open MoulinMajority.Check (weightAt)

def apart (n : ℕ) (x : ℕ → Fp) (a : ℕ) : Fp := ∏ b ∈ (range n).erase a, (x a - x b)⁻¹
theorem erase_split {n a : ℕ} (ha : a < n) {M : Type} [CommMonoid M] (f : ℕ → M) :
    ∏ b ∈ (range n).erase a, f b = (∏ b ∈ range a, f b) * ∏ b ∈ Ico (a + 1) n, f b := by
  rw [← prod_union (by rw [disjoint_left]; intro b h1 h2; simp at h1 h2; omega)]
  congr 1; ext b; simp; omega
theorem weightAt_apart (n a : ℕ) (x : ℕ → Fp) (r : Kp) : weightAt (range n) x a r =
    (∏ b ∈ (range n).erase a, (r - algebraMap Fp Kp (x b))) * algebraMap Fp Kp (apart n x a) := by
  rw [apart, map_prod, ← prod_mul_distrib, weightAt]
  convert rfl
theorem weightAt_split {n a : ℕ} (ha : a < n) (x : ℕ → Fp) (r : Kp) : weightAt (range n) x a r =
    apart n x a • ((∏ b ∈ range a, (r - algebraMap Fp Kp (x b))) * ∏ b ∈ Ico (a + 1) n, (r - algebraMap Fp Kp (x b))) := by
  rw [weightAt_apart, erase_split ha, Algebra.smul_def, mul_comm]
open Polynomial in
theorem prod_roots {k : ℕ} (hk : 0 < k) {u : Fp} (hu : IsPrimitiveRoot u k) {a : ℕ} (ha : a < k) :
    u ^ a * ∏ b ∈ (range k).erase a, (u ^ a - u ^ b) = k := by
  have hi : Set.InjOn (fun b => u ^ b) (range k : Set ℕ) := fun x hx y hy e =>
    hu.pow_inj (mem_range.1 (mem_coe.1 hx)) (mem_range.1 (mem_coe.1 hy)) e
  have hn : Lagrange.nodal (range k) (fun b => u ^ b) = Polynomial.X ^ k - C 1 := by
    rw [X_pow_sub_C_eq_prod hu hk (one_pow k).symm.symm, Lagrange.nodal]; simp
  have hd := Lagrange.eval_nodal_derivative_eval_node_eq (v := fun b => u ^ b) (mem_range.2 ha)
  rw [hn, Lagrange.eval_nodal] at hd
  rw [← hd]
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow, eval_X]
  rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk, ← pow_mul, mul_comm a, pow_mul, hu.pow_eq_one]; simp
theorem apart_even {k : ℕ} (hk : 0 < k) (hc : (k : Fp) ≠ 0) {w : Fp} (hw : IsPrimitiveRoot w (2 * k)) {x : ℕ → Fp}
    (hx : ∀ n < k, x n = w ^ (2 * n)) {a : ℕ} (ha : a < k) : apart k x a = x a * (k : Fp)⁻¹ := by
  have h := prod_roots hk (hw.pow (by omega) rfl) ha
  have h0 : (w ^ 2) ^ a ≠ 0 := fun e => hc (by rw [← h, e, zero_mul])
  rw [apart, prod_inv_distrib, prod_congr rfl fun b hb => by rw [hx a ha, hx b (mem_range.1 (mem_erase.1 hb).2), pow_mul, pow_mul],
    hx a ha, pow_mul, ← h, mul_inv, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
theorem apart_all {k : ℕ} (hk : 0 < k) (hc : ((2 * k : ℕ) : Fp) ≠ 0) {w : Fp} (hw : IsPrimitiveRoot w (2 * k)) {x : ℕ → Fp}
    (hx : ∀ n < 2 * k - 1, x n = if n < k then w ^ (2 * n) else w ^ (2 * (n - k) + 1)) {a : ℕ} (ha : a < 2 * k - 1) :
    apart (2 * k - 1) x a = x a * (x a - w ^ (2 * k - 1)) * ((2 * k : ℕ) : Fp)⁻¹ := by
  let e (n : ℕ) : ℕ := if n < k then 2 * n else 2 * (n - k) + 1
  have he (n : ℕ) (hn : n < 2 * k - 1) : x n = w ^ e n := by rw [hx n hn]; exact (apply_ite _ _ _ _).symm
  have ea : e a < 2 * k - 1 := by simp only [e]; split_ifs <;> omega
  have h := prod_roots (by omega) hw (show e a < 2 * k by omega)
  have hp : ∏ b ∈ (range (2 * k)).erase (e a), (w ^ e a - w ^ b) =
      (w ^ e a - w ^ (2 * k - 1)) * ∏ b ∈ (range (2 * k - 1)).erase a, (x a - x b) := by
    rw [← mul_prod_erase _ _ (a := 2 * k - 1) (by simp; omega)]
    congr 1; symm
    refine prod_nbij' e (fun c => if c % 2 = 0 then c / 2 else k + c / 2) ?_ ?_ ?_ ?_ ?_
    · intro b hb; simp only [mem_erase, mem_range, e] at hb ⊢; split_ifs <;> omega
    · intro c hc; simp only [mem_erase, mem_range, e] at hc ⊢; split_ifs at hc ⊢ <;> omega
    · intro b hb; simp only [mem_erase, mem_range, e] at hb ⊢; split_ifs <;> omega
    · intro c hc; simp only [mem_erase, mem_range, e] at hc ⊢; split_ifs <;> omega
    · intro b hb; rw [he a ha, he b (mem_range.1 (mem_erase.1 hb).2)]
  rw [hp, ← mul_assoc] at h
  have h0 : w ^ e a * (w ^ e a - w ^ (2 * k - 1)) ≠ 0 := fun z => hc (by rw [← h, z, zero_mul])
  rw [apart, prod_inv_distrib, ← h, mul_inv, ← mul_assoc, ← he a ha, mul_inv_cancel₀ (he a ha ▸ h0), one_mul]
theorem cast_ne {n : ℕ} (h0 : 0 < n) (hn : n < P) : (n : Fp) ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n P).1 e)) (by omega)
theorem factorial_ne {n : ℕ} (hn : n < P) : ((n.factorial : ℕ) : Fp) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.factorial_succ, Nat.cast_mul]; exact mul_ne_zero (cast_ne n.succ_pos hn) (ih (by omega))
theorem prod_below (a : ℕ) : ∏ b ∈ range a, ((a : Fp) - b) = a.factorial := by
  rw [← prod_range_add_one_eq_factorial, Nat.cast_prod, ← prod_range_reflect]
  refine prod_congr rfl fun b hb => ?_
  have := mem_range.1 hb
  rw [sub_eq_iff_eq_add, ← Nat.cast_add]; congr 1; omega
theorem prod_above (a d : ℕ) : ∏ b ∈ Ico (a + 1) (a + d + 1), ((a : Fp) - b) = (-1) ^ d * d.factorial := by
  induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc, prod_Ico_succ_top (by omega), ih, Nat.factorial_succ]; push_cast; ring
theorem apart_cast {n a : ℕ} (ha : a ≤ n) : apart (n + 1) Nat.cast a =
    (if (n - a) % 2 = 0 then 1 else -1) * ((a.factorial : Fp)⁻¹ * ((n - a).factorial : Fp)⁻¹) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [apart, prod_inv_distrib, erase_split (by omega), prod_below, prod_above, Nat.add_sub_cancel_left, mul_inv, mul_inv,
    mul_left_comm, ← inv_pow, inv_neg, inv_one]
  congr 1
  split_ifs with h
  · exact (Nat.even_iff.2 h).neg_one_pow
  · exact (Nat.odd_iff.2 (by omega)).neg_one_pow
theorem prod_past {k e : ℕ} (hk : k ≤ e) : (∏ b ∈ range k, ((e : Fp) - b)) * (e - k).factorial = e.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih (by omega), prod_range_succ, show e - k = e - (k + 1) + 1 by omega, Nat.factorial_succ, mul_assoc, Nat.cast_mul,
      show e - (k + 1) + 1 = e - k by omega, Nat.cast_sub (by omega)]
theorem weight_past {k e j : ℕ} (he : e < P) (hk : k < e) (hj : j ≤ k) :
    weightAt (range (k + 1)) Nat.cast j (algebraMap Fp Kp (e : Fp)) = algebraMap Fp Kp (apart (k + 1) Nat.cast j *
      (((e - j - 1).factorial : Fp) * ((e - j).factorial : Fp)⁻¹) * ((e.factorial : Fp) * ((e - k - 1).factorial : Fp)⁻¹)) := by
  have h1 := factorial_ne (n := e - j - 1) (by omega)
  have h2 := factorial_ne (n := e - k - 1) (by omega)
  have h3 := cast_ne (n := e - j) (by omega) (by omega)
  have h4 := mul_prod_erase (range (k + 1)) (fun b => (e : Fp) - b) (mem_range.2 (Nat.lt_succ_of_le hj))
  have h5 := prod_past (k := k + 1) (e := e) hk
  have h6 : ((e - j).factorial : Fp) = (e - j : ℕ) * (e - j - 1).factorial := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
  rw [weightAt_apart]
  simp only [← map_sub]
  rw [← map_prod, ← map_mul, ← h5, ← h4, h6, ← Nat.cast_sub (by omega), Nat.sub_add_eq]
  congr 1
  field_simp
end Refine.MoulinMajorityFull.Check
