import Ml87.Glaze.Centred.Proof.Check.Rows
import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Pair
-- A copy of `Glaze.Centred.Proof.Check.Bounds` at the constants of ML-DSA-87.
/-! # Sizes in the key check -/
noncomputable section
namespace Glaze.Game.Centred
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row
open Finset hiding image
variable {ρ : Row} {x : Pair} {g : Fin 128 → ℤ}

theorem cos_err (t z : Fin 128) : |(cosine t z : ℝ) - 2 ^ 48 * Real.cos (Real.pi * t.val * (2 * z.val + 1) / 256)| ≤ 19 := by
  have e : (t.val : ℝ) * (2 * z.val + 1) = 512 * (t.val * (2 * z.val + 1) / 512 : ℕ) + (t.val * (2 * z.val + 1) % 512 : ℕ) := by
    exact_mod_cast (Nat.div_add_mod _ 512).symm
  have l : t.val * (2 * z.val + 1) % 512 < 512 := Nat.mod_lt _ (by norm_num)
  rw [mul_assoc, e, show cosine t z = (Spec.cossin (2 ^ 39 * (t.val * (2 * z.val + 1) % 512))).1 from rfl]
  generalize t.val * (2 * z.val + 1) % 512 = a at l
  generalize t.val * (2 * z.val + 1) / 512 = b
  have e : Real.pi * (512 * b + a) / 256 = 2 * Real.pi * ((2 ^ 39 * a : ℕ) : ℝ) / 2 ^ 48 + b * (2 * Real.pi) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [e, Real.cos_add_nat_mul_two_pi]
  exact (Pingo.Scores.Twist.cossin_err (v := 2 ^ 39 * a) (by omega)).1
theorem cos_le (t z : Fin 128) : |cosine t z| ≤ 2 ^ 48 + 19 := by
  have h := abs_le.1 (cos_err t z)
  have a := Real.cos_le_one (Real.pi * t.val * (2 * z.val + 1) / 256)
  have b := Real.neg_one_le_cos (Real.pi * t.val * (2 * z.val + 1) / 256)
  have : |(cosine t z : ℝ)| ≤ 2 ^ 48 + 19 := abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  exact_mod_cast this
theorem card_rest : #{t : Fin 128 | t ≠ 0} = 127 := by simp [filter_ne']
/-- The mass of a self-adjoint element. -/
def mass (p : Fin 128 → ℤ) : ℤ := |p 0| + 2 * ∑ t with t ≠ 0, |p t|
theorem atRoot_le (p : Fin 128 → ℤ) (z) : |atRoot p z| ≤ (2 ^ 48 + 19) * mass p := by
  have : |∑ t with t ≠ 0, p t * cosine t z| ≤ (2 ^ 48 + 19) * ∑ t with t ≠ 0, |p t| := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (cos_le t z) (abs_nonneg _))
  have a := abs_nonneg (p 0)
  rw [atRoot, mass]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 48)]
  linarith

/-! ## The parts of the program -/
def room (ρ : Row) (g : Fin 128 → ℤ) : ℤ := 2 * ρ.fixedHalf - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 60 * g 0
def K4 (ρ : Row) (g : Fin 128 → ℤ) : Prop := 0 ≤ room ρ g ∧ 5490 * (2 * ∑ t with t ≠ 0, g t ^ 2).sqrt ≤ 100 * room ρ g
def K3 (ρ : Row) (k : Fin 256 → ℤ) : Prop :=
  0 ≤ ρ.b ^ 2 - 60 * ∑ t, k t ^ 2 ∧ 5490 ^ 2 * (∑ t, polyMul k k t ^ 2 - (∑ t, k t ^ 2) ^ 2) ≤ (100 * (ρ.b ^ 2 - 60 * ∑ t, k t ^ 2)) ^ 2
def target (ρ : Row) (g : Fin 128 → ℤ) (z : Fin 128) : ℤ :=
  ρ.fixedScale / 2 ^ 20 * (max ((atRoot g z / 2 ^ 48 * ρ.cover + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76
def clipped (ρ : Row) (g : Fin 128 → ℤ) (t : Fin 128) : ℤ :=
  let v := (∑ z, target ρ g z * cosine t z + 2 ^ 86) / 2 ^ 87
  if t = 0 then v else min (max v (-364)) 364
theorem kappa_eq (t) : ρ.kappa g t = if t = 0 then clipped ρ g t + 1 -
    (univ.inf' univ_nonempty fun z => atRoot (clipped ρ g) z - 2 ^ 16 * target ρ g z) / 2 ^ 48 else clipped ρ g t := rfl
theorem check_eq : ρ.keyCheck x = if K4 ρ (ρ.gamma x) ∧ |ρ.kappa (ρ.gamma x) 0| ≤ 29524 ∧ K3 ρ (selfAdjoint (ρ.kappa (ρ.gamma x))) then
    some (ρ.kappa (ρ.gamma x)) else none := by
  rw [keyCheck]; congr 1
theorem kappa_le {t} (h : t ≠ 0) : |ρ.kappa g t| ≤ 364 := by rw [kappa_eq, if_neg h, clipped, if_neg h, abs_le]; omega
theorem kappa_ge (z) : 2 ^ 16 * target ρ g z + 2 ^ 48 ≤ atRoot (ρ.kappa g) z := by
  have a := inf'_le (fun z => atRoot (clipped ρ g) z - 2 ^ 16 * target ρ g z) (mem_univ z)
  have e : ∑ t with t ≠ 0, ρ.kappa g t * cosine t z = ∑ t with t ≠ 0, clipped ρ g t * cosine t z :=
    sum_congr rfl fun t ht => by rw [kappa_eq, if_neg (mem_filter.1 ht).2]
  rw [atRoot, e, kappa_eq, if_pos rfl]
  conv at a => rhs; rw [atRoot]
  omega

/-! ## Step 1 at place zero -/
theorem product_zero (a : Fin 256 → ℤ) : polyMul a (conjugate a) 0 = ∑ k, a k ^ 2 := by
  rw [polyMul, ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => a k ^ 2]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e = 0
  · subst h; simp [conjugate, sq]
  · simp [conjugate, h, sq]
theorem gamma_zero (h : In ρ) : ρ.gamma x 0 = ∑ p, (∑ j with sort j = p, ∑ k, polyOf x j k ^ 2) * ((ρ.reduced p).2 * 2 ^ 64) / ((ρ.reduced p).1 * ρ.D ^ 2) :=
  sum_congr rfl fun p _ => by
    have := (h.variances p).1
    rw [show Fin.castLE _ (0 : Fin 128) = (0 : Fin 256) from rfl]
    simp only [product_zero]
    exact Int.tdiv_eq_ediv_of_nonneg (by positivity)
theorem part_nonneg (h : In ρ) (p) : 0 ≤ (∑ j with sort j = p, ∑ k, polyOf x j k ^ 2) * ((ρ.reduced p).2 * 2 ^ 64) / ((ρ.reduced p).1 * ρ.D ^ 2) := by
  obtain ⟨a, b, -⟩ := h.variances p
  positivity
theorem gamma_nonneg (h : In ρ) : 0 ≤ ρ.gamma x 0 := by rw [gamma_zero h]; exact sum_nonneg fun p _ => part_nonneg h p
/-- A long entry leaves no room. -/
theorem long_room (h : In ρ) {j k} (long : 2 ^ 21 ≤ |polyOf x j k|) : room ρ (ρ.gamma x) < 0 := by
  obtain ⟨a, b, c⟩ := h.variances (sort j)
  have d := h.scaled
  have big : 2 ^ 42 ≤ ∑ i with sort i = sort j, ∑ k, polyOf x i k ^ 2 := by
    refine le_trans ?_ ((single_le_sum (f := fun k => polyOf x j k ^ 2) (fun _ _ => by positivity) (mem_univ k)).trans
      (single_le_sum (f := fun i => ∑ k, polyOf x i k ^ 2) (fun _ _ => by positivity) (by simp)))
    rw [← sq_abs]; nlinarith
  have e := (Int.ediv_le_ediv (c := (ρ.reduced (sort j)).1 * ρ.D ^ 2) (by positivity)
    (mul_le_mul_of_nonneg_right big (show 0 ≤ (ρ.reduced (sort j)).2 * 2 ^ 64 by positivity))).trans
    (single_le_sum (fun p _ => part_nonneg (x := x) h p) (mem_univ (sort j)))
  rw [← gamma_zero h] at e
  rw [room]
  omega

/-! ## Sizes after (K4) -/
theorem sqrt_lt (n : ℤ) : n < (n.sqrt + 1) ^ 2 := by
  have := Nat.lt_succ_sqrt' n.toNat
  exact (Int.self_le_toNat n).trans_lt (by rw [Int.sqrt]; exact_mod_cast this)
theorem sqrt_le {n m : ℤ} (hm : 0 ≤ m) (h : n ≤ m ^ 2) : n.sqrt ≤ m := by
  have : n.sqrt ^ 2 ≤ m ^ 2 := by
    have := Nat.sqrt_le' n.toNat
    have : n.sqrt ^ 2 ≤ n.toNat := by rw [Int.sqrt]; exact_mod_cast this
    have : (0 : ℤ) ≤ m ^ 2 := by positivity
    omega
  exact (abs_le_of_sq_le_sq' this hm).2
theorem mass_le (h : In ρ) (g0 : 0 ≤ g 0) (k : K4 ρ g) : mass g ≤ 2 ^ 58 := by
  obtain ⟨r, c⟩ := k
  have n := h.numbers
  have d := sqrt_lt (2 * ∑ t with t ≠ 0, g t ^ 2)
  have s0 := Int.sqrt_nonneg (2 * ∑ t with t ≠ 0, g t ^ 2)
  generalize (2 * ∑ t with t ≠ 0, g t ^ 2).sqrt = s at c d s0
  have e := sq_sum_le_card_mul_sum_sq (s := {t : Fin 128 | t ≠ 0}) (f := fun t => |g t|)
  simp only [sq_abs, card_rest] at e
  have f : ∑ t with t ≠ 0, |g t| ≤ 8 * (s + 1) := (abs_le_of_sq_le_sq' (by
    have := sq_nonneg (s + 1)
    rw [mul_pow]
    push_cast at e
    linarith) (by positivity)).2
  rw [mass, abs_of_nonneg g0]
  rw [room] at r c
  omega
/-- The reserve with 64 bits after the point. -/
def spare (ρ : Row) : ℤ := max (1200 ^ 2 * (ρ.reduced 2).2 * 2 ^ 64 / (ρ.reduced 2).1) (32 * 941 ^ 2 * (ρ.reduced 0).2 * 2 ^ 64 / (ρ.reduced 0).1)
theorem cover_eq (h : In ρ) : ρ.cover = 2 ^ 64 * 2 ^ 64 / (2 ^ 64 - spare ρ) := by
  have a := (h.variances 0).1
  have b := (h.variances 2).1
  rw [cover, Int.tdiv_eq_ediv_of_nonneg (by positivity), Int.tdiv_eq_ediv_of_nonneg (by positivity), Int.tdiv_eq_ediv_of_nonneg (by positivity), spare]
theorem spare_le (h : In ρ) : 0 ≤ spare ρ ∧ spare ρ ≤ 2 ^ 61 := by
  obtain ⟨a, b, -⟩ := h.variances 0
  obtain ⟨e, f, -⟩ := h.variances 2
  obtain ⟨c, d⟩ := h.reserve
  exact ⟨le_max_of_le_left (by positivity), max_le (Int.ediv_le_of_le_mul f (by linarith)) (Int.ediv_le_of_le_mul b (by linarith))⟩
theorem cover_le (h : In ρ) : 2 ^ 64 ≤ ρ.cover ∧ ρ.cover ≤ 5 * 2 ^ 62 := by
  obtain ⟨a, b⟩ := spare_le h
  rw [cover_eq h]
  exact ⟨Int.le_ediv_of_mul_le (by omega) (by omega), Int.ediv_le_of_le_mul (by omega) (by omega)⟩
theorem square_le (h : In ρ) (w : mass g ≤ 2 ^ 58) (z) : (atRoot g z / 2 ^ 48 * ρ.cover + 2 ^ 63) / 2 ^ 64 ≤ 6 * 2 ^ 56 := by
  have a := abs_le.1 ((atRoot_le g z).trans (mul_le_mul_of_nonneg_left w (by norm_num)))
  obtain ⟨c, d⟩ := cover_le h
  have b : |atRoot g z / 2 ^ 48| ≤ 2 ^ 58 + 2 ^ 16 := abs_le.2 ⟨by omega, by omega⟩
  have e : |atRoot g z / 2 ^ 48 * ρ.cover| ≤ (2 ^ 58 + 2 ^ 16) * (5 * 2 ^ 62) := by
    rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ ρ.cover)]; gcongr
  rw [abs_le] at e
  omega

end Glaze.Game.Centred
