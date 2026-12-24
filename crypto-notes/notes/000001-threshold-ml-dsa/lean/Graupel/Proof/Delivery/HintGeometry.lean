import Graupel.Proof.Delivery.HintPlan
/-! # Graupel: where the two high parts of one coefficient differ

A value at which the high part of the point differs from the bucket of its digit is sent to the bucket and to its rank
from the bucket's lower edge, or from its upper edge when the shift is negative. The map is injective, the rank stays
below the shift plus 260, and the rank over 511 is at least the distance of the digit from the edge. -/
noncomputable section
namespace Graupel.Luck.Hint
open Classical Finset Function Common Graupel.Live
open scoped BigOperators

/-- The high part of 523,776 b + l is b, for l in (-261,888, 261,888]. -/
theorem high_of {b : ℕ} (hb : b < 16) {l k : ℤ} (h0 : -261888 < l) (h1 : l ≤ 261888) {r : Fq}
    (hr : r = ((8380417 * k + 523776 * b + l : ℤ) : Fq)) : useHint false r = (b : ZMod 16) := by
  have hv : (r.val : ℤ) = (8380417 * k + 523776 * b + l) % 8380417 := by
    rw [hr]; exact ZMod.val_intCast (n := q) _
  have key : (decompose r).1 = (b : ℤ) := by
    (rewrite [decompose_fun]; beta_reduce; unfold modpm)
    generalize (r.val : ℤ) = x at hv
    obtain ⟨j, hj⟩ : ∃ j, x = 523776 * b + l + 8380417 * j :=
      ⟨k - (8380417 * k + 523776 * b + l) / 8380417, by omega⟩
    have x0 : 0 ≤ x ∧ x < 8380417 := by omega
    clear hv
    have : j = 0 ∨ j = 1 := by omega
    simp only [q]
    rcases this with rfl | rfl <;> split_ifs <;> dsimp only <;> omega
  (rewrite [useHint_fun]; beta_reduce)
  simp only [Bool.false_eq_true, if_false]
  rw [key, Int.cast_natCast]

/-- The digit of a, shifted by n + 512. -/
def digit (n a : ℤ) : ℤ := (32768 * a + 8380417) / 16760834 + n + 512
/-- The least value whose shifted digit lies in bucket B or above. -/
def start (n B : ℤ) : ℤ := (16760834 * (1024 * B - n - 512) - 8380417 + 32767) / 32768
/-- The rank of a in its bucket, where E is 2 ^ 14 times the shift. -/
def rank (n E a : ℤ) : ℤ :=
  if E < -253 * 16384 ∧ 511 ≤ a - start n (digit n a / 1024) then start n (digit n a / 1024 + 1) - 1 - a + 511
  else a - start n (digit n a / 1024)

theorem rank_nonneg (n E a : ℤ) : 0 ≤ rank n E a := by
  unfold rank start digit; split_ifs <;> omega
theorem rank_edge (n E a : ℤ) : digit n a % 1024 ≤ rank n E a / 511 ∨ 1024 - digit n a % 1024 ≤ rank n E a / 511 := by
  unfold rank start digit; split_ifs <;> omega
theorem rank_inj {n E a a' : ℤ} (h0 : 0 ≤ a) (h1 : a < 8380417) (h0' : 0 ≤ a') (h1' : a' < 8380417)
    (hb : digit n a % 16384 / 1024 = digit n a' % 16384 / 1024) (hr : rank n E a = rank n E a') : a = a' := by
  obtain ⟨k, hk⟩ : ∃ k, digit n a' / 1024 = digit n a / 1024 + 16 * k :=
    ⟨digit n a' / 16384 - digit n a / 16384, by omega⟩
  have up (B : ℤ) : start n (B + 16 * k) = start n B + 8380417 * k := by unfold start; omega
  have up' : start n (digit n a / 1024 + 16 * k + 1) = start n (digit n a / 1024 + 1) + 8380417 * k := by
    rw [← up, add_right_comm]
  have top (x : ℤ) : x < start n (digit n x / 1024 + 1) := by unfold start digit; omega
  have t := top a
  have t' := top a'
  unfold rank at hr
  rw [hk] at hr t'
  rw [up'] at t'
  rw [up, up'] at hr
  split_ifs at hr <;> omega
/-- A value of large rank has equal high parts. -/
theorem rank_far {n g e a l : ℤ}
    (h : |16384 * (e - g) + 8380417 * n| + 260 * 16384 ≤ 16384 * rank n (16384 * (e - g) + 8380417 * n) a)
    (hl : l = a + g - e - 8380417 * (digit n a / 16384) - 523776 * (digit n a % 16384 / 1024)) :
    -261888 < l ∧ l ≤ 261888 := by
  have h1 := le_abs_self (16384 * (e - g) + 8380417 * n)
  have h2 := neg_abs_le (16384 * (e - g) + 8380417 * n)
  generalize |16384 * (e - g) + 8380417 * n| = z at h h1 h2
  have hc : digit n a / 1024 = 16 * (digit n a / 16384) + digit n a % 16384 / 1024 := by omega
  have hb : 0 ≤ digit n a % 16384 / 1024 ∧ digit n a % 16384 / 1024 < 16 := by omega
  have hd : 1024 * (digit n a / 1024) ≤ digit n a ∧ digit n a < 1024 * (digit n a / 1024) + 1024 := by omega
  unfold rank at h
  rw [hc] at h hd
  generalize digit n a % 16384 / 1024 = b at *
  generalize digit n a / 16384 = k at *
  clear hc
  unfold start digit at *
  split_ifs at h <;> omega

theorem geometry : Geometry := fun n g e φ ψ mono pos hφ => by
  set E : ℤ := 16384 * (e - g) + 8380417 * n with hE
  set u : ℝ := |(e : ℝ) - (g - (q : ℝ) / 2 ^ 14 * n)| + 260 with hu
  let x (v : Fq) : ZMod (2 ^ 14) := ((2 ^ 15 * v.val + q) / (2 * q) : ℕ) + n
  let bad (v : Fq) : Prop := useHint false (v + g - e) ≠ (((x v + 512).val / 1024 : ℕ) : ZMod 16)
  let f (v : Fq) : ℕ × ℕ := ((x v + 512).val / 1024, (rank n E v.val).toNat)
  have hx (v : Fq) : ((x v + 512).val : ℤ) = digit n v.val % 16384 := by
    have := ZMod.val_intCast (n := 2 ^ 14) (digit n v.val)
    rw [show ((2 ^ 14 : ℕ) : ℤ) = 16384 by norm_num] at this
    have e₁ : (((2 ^ 15 * v.val + q) / (2 * q) : ℕ) : ℤ) = (32768 * (v.val : ℤ) + 8380417) / 16760834 := by
      simp only [q]; omega
    have e₂ : x v + 512 = ((digit n v.val : ℤ) : ZMod (2 ^ 14)) := by
      rw [digit, ← e₁, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
    rw [e₂, this]
  have lt (v : Fq) : (v.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt v
  have inj : Set.InjOn f (univ.filter bad) := fun v _ v' _ h => by
    have h1 : (x v + 512).val / 1024 = (x v' + 512).val / 1024 := congrArg Prod.fst h
    have h2 : (rank n E v.val).toNat = (rank n E v'.val).toNat := congrArg Prod.snd h
    have a := hx v; have a' := hx v'
    have r := rank_nonneg n E v.val; have r' := rank_nonneg n E v'.val
    refine ZMod.val_injective _ (Int.natCast_inj.1 (rank_inj (n := n) (E := E) (Int.natCast_nonneg _) (lt v)
      (Int.natCast_nonneg _) (lt v') (by omega) (by omega)))
  have into : (univ.filter bad).image f ⊆ range 16 ×ˢ range ⌈u⌉₊ := fun y hy => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
    have a := hx v
    have r := rank_nonneg n E v.val
    refine mem_product.2 ⟨mem_range.2 (by dsimp only [f]; omega), mem_range.2 (Nat.lt_ceil.2 ?_)⟩
    by_contra far
    have far' : |E| + 260 * 16384 ≤ 16384 * rank n E v.val := by
      have e1 : ((rank n E v.val).toNat : ℝ) = (rank n E v.val : ℝ) := by exact_mod_cast Int.toNat_of_nonneg r
      have e2 : ((|E| : ℤ) : ℝ) = 16384 * |(e : ℝ) - (g - (q : ℝ) / 2 ^ 14 * n)| := by
        rw [Int.cast_abs, ← abs_of_pos (show (0 : ℝ) < 16384 by norm_num), ← abs_mul, hE]
        congr 1
        simp only [q]; push_cast; ring
      have : ((|E| : ℤ) : ℝ) + 260 * 16384 ≤ 16384 * (rank n E v.val : ℝ) := by
        dsimp only [f] at far
        rw [e1, not_lt] at far
        rw [e2]; linarith
      exact_mod_cast this
    obtain ⟨l0, l1⟩ := rank_far far' rfl
    refine (mem_filter.1 hv).2 (high_of (k := digit n v.val / 16384) (by omega) l0 l1 ?_)
    have b : (((x v + 512).val / 1024 : ℕ) : ℤ) = digit n v.val % 16384 / 1024 := by omega
    rw [b]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have one (v : Fq) : φ (place (x v)) ≤ ψ ((f v).2 / 511) := by
    refine (hφ _).trans (mono ?_)
    have a := hx v
    have r := rank_nonneg n E v.val
    have := rank_edge n E v.val
    simp only [place, Fin.val_ofNat, f]
    omega
  have total : ∑ v : Fq, φ (place (x v)) * ind (bad v) ≤ 16 * climb ψ u :=
    calc _ = ∑ v ∈ univ.filter bad, φ (place (x v)) := by
          rw [sum_filter]; exact sum_congr rfl fun v _ => by unfold ind; split_ifs <;> simp
      _ ≤ ∑ v ∈ univ.filter bad, ψ ((f v).2 / 511) := sum_le_sum fun v _ => one v
      _ = ∑ y ∈ (univ.filter bad).image f, ψ (y.2 / 511) := (sum_image (f := fun y : ℕ × ℕ => ψ (y.2 / 511)) inj).symm
      _ ≤ ∑ y ∈ range 16 ×ˢ range ⌈u⌉₊, ψ (y.2 / 511) := sum_le_sum_of_subset_of_nonneg into fun _ _ _ => pos _
      _ = _ := by rw [sum_product]; simp [climb]
  rw [expect_eq_sum_div_card, card_univ, ZMod.card, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right total (Nat.cast_nonneg _)
end Graupel.Luck.Hint
