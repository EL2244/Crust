import Refine.GlazeProof.Statement
import Refine.GlazeProof.Proof.SoundIntegers
/-! # Two matrices that meet the constraints

The rotation has one row that is not zero, with all entries r. At r = 1000 it meets the bound. At r = 4000 it does not, and
the cut of the inner product wraps modulo P. -/
noncomputable section
namespace Refine.Glaze.Argument
open Finset

/-- The entry r of the last row of the rotation, n1, and the digits chosen after the toss. -/
structure Case where
  (r n1 : ℤ)
  digits : List ℤ
def fits : Case := ⟨1000, 7398817, [-4, -2, 0, -2, 3, -3, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, 1, 2, -2, -3, -4, -3, -3, -4, 4, 2, 3, -3, -4, 0, 2, 0, -3, -4, -2, 4, 2, -3, 3, -1, -4, 2, 3, 3, 3, 3, -1, -4]⟩
def wraps : Case := ⟨4000, -1408308, [-4, -2, 0, -2, 3, -3, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, 1, 2, -2, -3, -4, -3, -3, -4, 4, 2, 3, -3, -4, 0, 2, 0, -3, -4, 3, 4, 1, 3, 1, 3, -3, 0, -1, 4, -1, 0, -3, 4]⟩

/-- The challenge is 1, b is 60000, and every shell holds the radius 5000 alone. -/
def Case.input (x : Case) : Input where
  party := []
  content := []
  attempt := 0
  challenge := [1]
  rotation := List.replicate (257 * 256) 0 ++ List.replicate 257 x.r
  shifts := [0, 0]
  low := List.replicate 63 5000
  high := List.replicate 63 5000
  lambda := []
  sent := (-(7 * 5000 * x.n1) : ℤ)
  links := []
  b := 60000
  halfB2 := 0
  m0 := 7
  context := []
  block := []
  opened := List.replicate 1035 0
/-- The entries, row by row: each a_t is 255, kappa is 100, both indices are 0, and varsigma is 59999. -/
def Case.entries (x : Case) (n : ℕ) : ℤ :=
  if n < 1088 then if n % 272 < 257 then [3, 1, 3].getD (n / 272) 0 else 0
  else if n = 1104 ∨ n = 1792 then 100
  else if 1232 ≤ n ∧ n < 1237 then [1, 2, 1].getD (n - 1232) 0
  else if 1632 ≤ n ∧ n < 1691 then x.digits.getD (n - 1632) 0
  else if n = 1696 ∨ n = 1728 then 1
  else if n = 2048 then 59999
  else if n = 2049 then 5000
  else if n = 2320 then x.r * 255 * 257
  else if n = 2321 then x.n1 else 0
def Case.matrix (x : Case) (p : Place) : F := x.entries (16 * p.1 + p.2)

theorem Case.rotation (x : Case) {t i : ℕ} (ht : t < 257) (hi : i < 257) :
    x.input.rotation.getD (257 * t + i) 0 = if t = 256 then x.r else 0 := by
  show (List.replicate (257 * 256) 0 ++ List.replicate 257 x.r).getD _ 0 = _
  split_ifs with h
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega), List.length_replicate,
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  · rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
theorem Case.rotate (x : Case) (a : ℕ → ℤ) {t : ℕ} (ht : t < 257) :
    rotate x.input a t = if t = 256 then x.r * ∑ i ∈ range 257, a i else 0 := by
  rw [Argument.rotate, sum_congr rfl fun i hi => by rw [x.rotation ht (mem_range.1 hi)]]
  split_ifs
  · rw [mul_sum]
  · simp
theorem Case.wellFormed (x : Case) : WellFormed x.input := by
  refine ⟨List.length_replicate, ?_, show 0 < 32 by decide, show 0 < 32 by decide, fun c hc => ?_,
    show 60000 < 2 ^ 16 by decide, show 7 < 2 ^ 20 by decide⟩
  · show (List.replicate (257 * 256) 0 ++ List.replicate 257 x.r).length = _
    rw [List.length_append, List.length_replicate, List.length_replicate]
  · obtain rfl : c = 1 := List.mem_singleton.1 hc
    decide

section
variable (x : Case) (hx : x = fits ∨ x = wraps)
include hx
theorem small_digits : ∀ r < 106, ∀ c < 16, r < 68 ∨ 77 ≤ r → |x.entries (16 * r + c)| ≤ 4 := by
  rcases hx with rfl | rfl <;> decide +kernel
theorem bit_rows : ∀ r < 110, ∀ c < 16, 106 ≤ r → x.matrix (r, c) * (x.matrix (r, c) - 1) = 0 := by
  rcases hx with rfl | rfl <;> decide +kernel
theorem off_rows : ∀ r < 2, ∀ c < 16, x.matrix (110 + r, c) * (1 - x.matrix (108 + r, c)) = 0 := by
  rcases hx with rfl | rfl <;> decide +kernel
theorem dir_sum : ∑ i ∈ range 257, dirOf x.matrix i = 255 * 257 := by rcases hx with rfl | rfl <;> decide +kernel
theorem kappa_eq : ∀ m < 256, kappaOf x.matrix m = if m = 0 then 100 else 0 := by rcases hx with rfl | rfl <;> decide +kernel
theorem product_eq (t : ℕ) : productOf x.input x.matrix t = if t = 0 then 100 else 0 := by
  rw [productOf, sum_eq_single 0 (fun m hm h => by rw [kappa_eq x hx m (mem_range.1 hm), if_neg h, mul_zero])
    (fun h => absurd (mem_range.2 (by decide)) h), kappa_eq x hx 0 (by decide), if_pos rfl, turned, if_pos t.zero_le]
  show [(1 : ℤ)].getD t 0 * 100 = _
  cases t <;> simp
theorem k_rows : ∀ t < 256, x.matrix (vecK t) = ((if t = 0 then 100 else 0 : ℤ) : F) := by
  rcases hx with rfl | rfl <;> decide +kernel
theorem f_rows : ∀ t < 257, x.matrix (vecF t) = ((if t = 256 then x.r * (255 * 257) else 0 : ℤ) : F) := by
  rcases hx with rfl | rfl <;> decide +kernel

theorem meets : Meets x.input x.matrix := by
  rw [meets_iff]
  refine ⟨⟨fun r hr c hc => digit_of_small (small_digits x hx r (by omega) c hc (by omega)),
    fun r hr c hc => bit_rows x hx r hr.2 c hc hr.1, off_rows x hx⟩, ?_⟩
  simp only [globals, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, fun t ht => ?product⟩, ?_⟩, fun t ht => ?rotation⟩, ?_⟩, ?_⟩
  case product =>
    rw [one_plain, k_rows x hx t ht, ← product_eq x hx t, sub_eq_zero]
    simp [productOf, kappaOf]
  case rotation =>
    rw [one_plain, f_rows x hx t ht, ← dir_sum x hx, ← x.rotate _ ht, sub_eq_zero]
    simp [Argument.rotate, a_plain]
  all_goals rcases hx with rfl | rfl <;> decide +kernel

theorem inner_eq : inner x.input x.matrix = 59999 * (x.r * (255 * 257)) := by
  have k : padded x.input x.matrix 256 = 59999 := by
    rw [padded, if_neg (by decide), sum_congr rfl fun t _ => by rw [product_eq x hx t],
      show ((x.input.b : ℤ) ^ 2 - ∑ t ∈ range 256, (if t = 0 then 100 else 0 : ℤ) ^ 2).toNat = 59999 * 59999 + 109999 from
        (by decide +kernel : (((60000 : ℕ) : ℤ) ^ 2 - ∑ t ∈ range 256, (if t = 0 then 100 else 0 : ℤ) ^ 2).toNat = _),
      Nat.sqrt_add_eq _ (by decide)]
    rfl
  have z : ∑ t ∈ range 256, padded x.input x.matrix t * rotate x.input (dirOf x.matrix) t = 0 := sum_eq_zero fun t ht => by
    have := mem_range.1 ht
    rw [x.rotate _ (by omega), if_neg (by omega), mul_zero]
  rw [inner, sum_range_succ, z, x.rotate _ (by decide), if_pos rfl, k, dir_sum x hx, zero_add]
end

theorem meets_moved {s : Input} {w : Place → F} (y : F) (h : Meets s w) (z : s.halfB2 = 0) :
    Meets { s with halfB2 := y, sent := s.sent - y } w := by
  have : globals { s with halfB2 := y, sent := s.sent - y } = globals s := by
    simp only [globals, z, show -(s.sent - y) - y = -s.sent - 0 by ring]
  refine ⟨h.1, ?_⟩
  rw [this]
  exact h.2
theorem moved (s : Input) (y z : F) (w : Place → F) : (WellFormed s → WellFormed { s with halfB2 := y, sent := z }) ∧
    (Bounded s → Bounded { s with halfB2 := y, sent := z }) ∧ inner { s with halfB2 := y, sent := z } w = inner s w :=
  ⟨id, id, rfl⟩

theorem satisfiable : Satisfiable := by
  have m0 : (fits.input.m0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by decide)
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have l3 := Real.log_two_lt_d9
  have l4 := Real.log_two_gt_d9
  let S : ℝ := 6 * 9 ^ 6 / (fits.input.m0 * Real.log 2)
  let B : ℝ := fits.input.b / S
  let h : ℤ := round (B ^ 2 / 2 / Glaze.unit)
  have u0 : 0 < Glaze.unit := by unfold Glaze.unit; positivity
  have near : |B ^ 2 / 2 - Glaze.unit * h| ≤ 1 / 10 ^ 6 := by
    rw [show B ^ 2 / 2 - Glaze.unit * h = Glaze.unit * (B ^ 2 / 2 / Glaze.unit - h) by field_simp, abs_mul,
      abs_of_pos u0]
    refine (mul_le_mul_of_nonneg_left (abs_sub_round _) u0.le).trans ?_
    unfold Glaze.unit
    linarith
  have large : 4000 ≤ S := by
    show 4000 ≤ 6 * 9 ^ 6 / (((7 : ℕ) : ℝ) * Real.log 2)
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  refine ⟨{ fits.input with halfB2 := h, sent := fits.input.sent - h }, fits.matrix, S, B, 5000, h,
    ⟨(moved _ _ _ 0).1 fits.wellFormed, (moved _ _ _ 0).2.1 ⟨fun a => ?_, fun y hy => ?_⟩, rfl, by simp only [S]; field_simp, rfl,
      fun y hy => (List.eq_of_mem_replicate hy).le⟩, large, by decide, near, meets_moved _ (meets _ (.inl rfl)) rfl,
    ?_⟩
  · have z : ∑ t ∈ range 256, rotate fits.input a t ^ 2 = 0 := sum_eq_zero fun t ht => by
      have := mem_range.1 ht
      rw [fits.rotate _ (by omega), if_neg (by omega), zero_pow two_ne_zero]
    rw [sum_range_succ, z, fits.rotate _ (by decide), if_pos rfl, zero_add]
    have cs := sq_sum_le_card_mul_sum_sq (s := range 257) (f := a)
    have a0 : 0 ≤ ∑ i ∈ range 257, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [card_range] at cs
    rw [show fits.r = 1000 from rfl, mul_pow]
    generalize (∑ i ∈ range 257, a i) ^ 2 = A at *
    omega
  · obtain rfl : y = 5000 := by
      rcases List.mem_append.1 hy with h | h <;> exact List.eq_of_mem_replicate h
    decide
  · rw [(moved fits.input _ _ fits.matrix).2.2, inner_eq _ (.inl rfl)]; decide

theorem boundNeeded : BoundNeeded := by
  refine ⟨wraps.input, wraps.matrix, wraps.wellFormed, fun y hy => ?_, meets _ (.inr rfl), by rw [inner_eq _ (.inr rfl)]; decide⟩
  rcases List.mem_append.1 hy with h | h <;> rw [List.eq_of_mem_replicate h] <;> decide

end Refine.Glaze.Argument
