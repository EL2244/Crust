import Refine.SeedEngine.Proof.Lam.Eight
import Refine.SeedEngine.Proof.Lam.Product
/-! # Products of polynomials by coefficients, modulo X^256 + 1 -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
open Polynomial

/-- Coefficient k of a product. -/
def conv (f g : ℕ → R) (k : ℕ) : R := ∑ i ∈ range (k + 1), f i * g (k - i)
/-- The coefficients of s(1 / X) modulo X^256 + 1. -/
def turn (s : ℕ → R) (j : ℕ) : R := if j = 0 then s 0 else if j < 256 then -s (256 - j) else 0
/-- Coefficient a of f(X) s(1 / X) modulo X^256 + 1. -/
def meets (f s : ℕ → R) (a : ℕ) : R := ∑ b ∈ range 256, (if b + a < 256 then 1 else -1) * f ((b + a) % 256) * s b

theorem coeff_ev {N : Usize} (a : Array W N) (k : ℕ) : (ev (fun w => C (φ w)) X a).coeff k = rd φ a.val k := by
  simp only [ev, sm, ← rd_map, finset_sum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split
  · rfl
  · exact (rd_past (by simp; omega)).symm
theorem room_conv (L : Laws I φ) (room : lam.eight.Room W) (h : Roomy room) (t : Array (lam.eight.Lanes W) 512#usize)
    (a b : Array (lam.eight.Lanes W) 256#usize) : lam.eight.Room.add I room t a b ⦃ room' r => Roomy room' ∧ ∀ l < 8, ∀ k,
      rd (cell φ l) r.val k = rd (cell φ l) t.val k + conv (rd (cell φ l) a.val) (rd (cell φ l) b.val) k ⦄ := by
  refine spec_mono (room_add (L.map C) X room h t a b) ?_
  rintro ⟨room', r⟩ ⟨h1, h2⟩
  refine ⟨h1, fun l hl k => ?_⟩
  have e : (cell (fun w => C (φ w)) l : lam.eight.Lanes W → R[X]) = fun w => C (cell φ l w) := funext fun w => (rd_map C _ _).symm
  have := congrArg (·.coeff k) (h2 l hl)
  simpa only [e, coeff_add, coeff_mul, coeff_ev, Nat.sum_antidiagonal_eq_sum_range_succ_mk, conv, Nat.succ_eq_add_one] using this
theorem conv_zero (f : ℕ → R) {g : ℕ → R} (h : ∀ j, g j = 0) (k : ℕ) : conv f g k = 0 := sum_eq_zero fun i _ => by rw [h, mul_zero]
theorem conv_turn {f f' g s : ℕ → R} (hf : ∀ i, 256 ≤ i → f i = 0) (hf' : ∀ i < 256, f i = f' i) (hg : ∀ j, g j = turn s j) {a : ℕ} (ha : a < 256) :
    conv f g a - conv f g (256 + a) = meets f' s a := by
  have e1 : conv f g a = -∑ i ∈ range a, f' i * s (256 - a + i) + f' a * s 0 := by
    rw [conv, sum_range_succ, ← sum_neg_distrib, Nat.sub_self, hg, hf' a ha, turn, if_pos rfl]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [hg, hf' i (by omega), turn, if_neg (by omega), if_pos (by omega), mul_neg]
    congr 3; omega
  have e2 : conv f g (256 + a) = -∑ j ∈ range (255 - a), f' (a + 1 + j) * s (j + 1) := by
    rw [conv, show 256 + a + 1 = a + 1 + (255 - a) + (a + 1) by omega, sum_range_add, sum_range_add, sum_eq_zero, zero_add,
      sum_eq_zero (s := range (a + 1)), add_zero, ← sum_neg_distrib]
    · refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [hg, hf' _ (by omega), turn, if_neg (by omega), if_pos (by omega), mul_neg]
      congr 3; omega
    · intro i _
      rw [hf _ (by omega), zero_mul]
    · intro i hi
      have := mem_range.1 hi
      rw [hg, turn, if_neg (by omega), if_neg (by omega), mul_zero]
  have e3 : meets f' s a = f' a * s 0 + ∑ j ∈ range (255 - a), f' (a + 1 + j) * s (j + 1) - ∑ i ∈ range a, f' i * s (256 - a + i) := by
    rw [meets, show range 256 = range (255 - a + 1 + a) by congr 1; omega, sum_range_add, sum_range_succ', if_pos (by omega),
      Nat.zero_add, Nat.mod_eq_of_lt ha, one_mul, add_comm _ (f' a * s 0), sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg₂ (· + ·) (congrArg _ (sum_congr rfl fun i hi => ?_)) (sum_congr rfl fun i hi => ?_)
    · have := mem_range.1 hi
      rw [if_pos (by omega), show (i + 1 + a) % 256 = a + 1 + i by omega, one_mul]
    · have := mem_range.1 hi
      rw [if_neg (by omega), show (255 - a + 1 + i + a) % 256 = i by omega, show 255 - a + 1 + i = 256 - a + i by omega]; ring
  rw [e1, e2, e3]; ring
theorem meets_sm (z : R) (m : ℕ) (F G : ℕ → ℕ → R) (a : ℕ) :
    meets (fun i => sm z m fun c => F c i) (fun b => sm z m fun d => G d b) a = ∑ c ∈ range m, ∑ d ∈ range m, meets (F c) (G d) a * z ^ (c + d) := by
  simp only [meets, sm, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => by rw [pow_add]; ring
theorem sum_blocks (a b : ℕ) (f : ℕ → R) : ∑ j ∈ range (a * b), f j = ∑ t ∈ range a, ∑ d ∈ range b, f (t * b + d) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
/-- The lanes and calls of a star run through all planes of all polynomials of s. -/
theorem sum_lanes {m side calls n : ℕ} (hm : side * m = 8) (hn : n ≤ calls * side) (F : ℕ → ℕ → R) :
    ∑ j ∈ range 8, ∑ k ∈ range calls, (if side * k + j / m < n then F (j % m) (side * k + j / m) else 0) = ∑ d ∈ range m, ∑ l ∈ range n, F d l := by
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hm
  rw [← hm, sum_blocks, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd := mem_range.1 hd
  have : ∑ l ∈ range n, F d l = ∑ l ∈ range (calls * side), if l < n then F d l else 0 := by
    rw [← sum_filter]; congr 1; ext l; simp; omega
  rw [this, sum_blocks, sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun t _ => ?_
  rw [Nat.mul_comm t, Nat.mul_add_div m0, Nat.mul_add_mod, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd, Nat.add_zero, Nat.mul_comm side]
theorem lane_iff {m side j d l k : ℕ} (hm : Degree m) (hs : side = 8 / m) (hj : j < 8) (hd : d < m) :
    (k = l / side ∧ j = (l % side * m + d) % 8) ↔ (side * k + j / m = l ∧ j % m = d) := by
  rcases hm with rfl | rfl | rfl <;> subst hs <;> omega

end Refine.SeedEngine.Polys
