import Glaze.Links.Statement.Many
import Glaze.Lasting.Proof.ColumnsBounds

/-! # The lines of the hull, and a product of sums over slots

Each line of the hull lies above the product of the chords of the columns. A product over provers of a line in the sum of
the slots is a line in each single slot. -/

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

/-- The value at zero of the line number `g`. -/
def cut (K : ℝ) (g : ℕ) : ℝ := 2 ^ g * ((K - 2) / (K - 1))

/-- The slope of the line number `g`. -/
def slope (K : ℝ) (g : ℕ) : ℝ := (2 / K) ^ g / (K - 1)

variable {K : ℝ}

theorem cut_nonneg (hK : 2 ≤ K) (g : ℕ) : 0 ≤ cut K g :=
  mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))

theorem slope_nonneg (hK : 2 ≤ K) (g : ℕ) : 0 ≤ slope K g :=
  div_nonneg (pow_nonneg (div_nonneg zero_le_two (by linarith)) g) (by linarith)

theorem line_eq (hK : 2 ≤ K) (g : ℕ) (x : ℝ) :
    2 ^ g * (1 + (x - K ^ g) / (K ^ (g + 1) - K ^ g)) = cut K g + slope K g * x := by
  have h0 : K ≠ 0 := by linarith
  have h1 : K - 1 ≠ 0 := by linarith
  have e : K ^ (g + 1) - K ^ g = K ^ g * (K - 1) := by ring
  rw [e, cut, slope, div_pow]
  field_simp
  ring

theorem hull_eq (hK : 2 ≤ K) (q : ℝ) : hull K q = cut K ⌊Real.logb K q⌋₊ + slope K ⌊Real.logb K q⌋₊ * q := line_eq hK _ q

theorem one_le_line (hK : 2 ≤ K) (g : ℕ) : 1 ≤ cut K g + slope K g := by
  have h0 : 0 < K := by linarith
  have h1 : 0 < K - 1 := by linarith
  have b1 : 1 + g * (2 / K - 1) ≤ (2 / K) ^ g := by
    have := one_add_mul_le_pow (a := 2 / K - 1) (by have : 0 ≤ 2 / K := by positivity
                                                    linarith) g
    simpa using this
  have b2 : (1 : ℝ) + g ≤ 2 ^ g := by
    have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) g
    norm_num at this
    linarith
  have b3 : 1 - 2 / K ≤ K - 2 := by
    rw [one_sub_div h0.ne', div_le_iff₀ h0]
    nlinarith
  have g0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [cut, slope, ← mul_div_assoc, ← add_div, one_le_div h1]
  nlinarith [mul_le_mul_of_nonneg_right b2 (sub_nonneg.2 hK), mul_le_mul_of_nonneg_left b3 g0]

/-- The product of the chords lies under each line. -/
theorem prod_le_line (hK : 2 ≤ K) {ι : Type} (s : Finset ι) {u : ι → ℝ} (h1 : ∀ i, 1 ≤ u i) (h2 : ∀ i, u i ≤ K) (g : ℕ) :
    ∏ i ∈ s, (1 + (u i - 1) / (K - 1)) ≤ cut K g + slope K g * ∏ i ∈ s, u i := by
  have h0 : 0 < K := by linarith
  have hK1 : 0 < K - 1 := by linarith
  induction s using Finset.induction_on generalizing g with
  | empty => simpa using one_le_line hK g
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have hM : 1 ≤ ∏ i ∈ s, u i := one_le_prod_real s h1
    set M := ∏ i ∈ s, u i
    set X := ∏ i ∈ s, (1 + (u i - 1) / (K - 1))
    have top : 2 * X ≤ cut K g + slope K g * (K * M) := by
      cases g with
      | zero =>
        have := ih 0
        simp only [cut, slope, pow_zero, one_mul] at this ⊢
        have e : (K - 2) / (K - 1) ≤ (K - 2) / (K - 1) * M :=
          le_mul_of_one_le_right (div_nonneg (by linarith) hK1.le) hM
        have e' : 1 / (K - 1) * (K * M) = 2 * (1 / (K - 1) * M) + (K - 2) / (K - 1) * M := by field_simp; ring
        linarith
      | succ g =>
        have := ih g
        have e1 : cut K (g + 1) = 2 * cut K g := by simp only [cut]; ring
        have e2 : slope K (g + 1) * (K * M) = 2 * (slope K g * M) := by simp only [slope, pow_succ]; field_simp
        linarith
    have l0 : 0 ≤ (u i - 1) / (K - 1) := div_nonneg (by linarith [h1 i]) hK1.le
    have l1 : (u i - 1) / (K - 1) ≤ 1 := (div_le_one hK1).2 (by linarith [h2 i])
    have e : u i = 1 + (u i - 1) / (K - 1) * (K - 1) := by field_simp; ring
    set l := (u i - 1) / (K - 1)
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left top l0, mul_le_mul_of_nonneg_left (ih g) (sub_nonneg.2 l1)]

/-- If a line of the hull, times `θ`, starts under 1, the plain sum over the links lies under it. -/
theorem union_le_line (hK : 2 ≤ K) (g : ℕ) {θ q : ℝ} (hθ : 1 ≤ θ) (hq : 1 ≤ q) (h : θ * cut K g < 1) :
    1 + q * (θ - 1) ≤ θ * (cut K g + slope K g * q) := by
  have := mul_le_mul_of_nonneg_left (one_le_line hK g) (by linarith : 0 ≤ θ)
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 h.le), mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ q)]

theorem floor_logb (hK : 1 < K) {q : ℝ} {g : ℕ} (h1 : K ^ g ≤ q) (h2 : q < K ^ (g + 1)) : ⌊Real.logb K q⌋₊ = g := by
  have q0 : 0 < q := (pow_pos (by linarith) g).trans_le h1
  rw [Nat.floor_eq_iff (Real.logb_nonneg hK ((one_le_pow₀ hK.le).trans h1)), Real.le_logb_iff_rpow_le hK q0,
    Real.logb_lt_iff_lt_rpow hK q0, Real.rpow_natCast, ← Nat.cast_succ, Real.rpow_natCast]
  exact ⟨h1, h2⟩

variable {V f q : ℕ}

/-- The product over the provers of one verifier of a line in the sum of the slots. -/
def lift (a c : ℝ) (v : Fin V) (N : Link V f q → ℝ) : ℝ := ∏ j, (a + c * ∑ l, N (v, j, l))

theorem one_le_lift {a c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (v : Fin V) {N : Link V f q → ℝ} (hN : ∀ p, 0 ≤ N p) :
    1 ≤ lift a c v N :=
  one_le_prod_real _ fun _ => ha.trans (le_add_of_nonneg_right (mul_nonneg hc (sum_nonneg fun _ _ => hN _)))

theorem lift_affine {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (v : Fin V) {N : Link V f q → ℝ} (hN : ∀ p, 0 ≤ N p) (p : Link V f q) :
    ∃ α β, 0 ≤ β ∧ ∀ x, lift a c v (Function.update N p x) = α + β * x := by
  obtain ⟨u, i, k⟩ := p
  by_cases e : u = v
  · subst e
    refine ⟨(a + c * ∑ l ∈ univ.erase k, N (u, i, l)) * ∏ j ∈ univ.erase i, (a + c * ∑ l, N (u, j, l)),
      c * ∏ j ∈ univ.erase i, (a + c * ∑ l, N (u, j, l)),
      mul_nonneg hc (prod_nonneg fun _ _ => add_nonneg ha (mul_nonneg hc (sum_nonneg fun _ _ => hN _))), fun x => ?_⟩
    have e1 : ∑ l ∈ univ.erase k, Function.update N (u, i, k) x (u, i, l) = ∑ l ∈ univ.erase k, N (u, i, l) :=
      sum_congr rfl fun l hl => Function.update_of_ne (by simpa using ne_of_mem_erase hl) _ _
    have e2 : ∏ j ∈ univ.erase i, (a + c * ∑ l, Function.update N (u, i, k) x (u, j, l)) =
        ∏ j ∈ univ.erase i, (a + c * ∑ l, N (u, j, l)) := prod_congr rfl fun j hj => by
      congr 2
      exact sum_congr rfl fun l _ => Function.update_of_ne (by simp [ne_of_mem_erase hj]) _ _
    rw [lift, ← mul_prod_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ k), Function.update_self, e1, e2]
    ring
  · refine ⟨lift a c v N, 0, le_rfl, fun x => ?_⟩
    rw [zero_mul, add_zero]
    refine prod_congr rfl fun j _ => ?_
    congr 2
    exact sum_congr rfl fun l _ => Function.update_of_ne (by simp [Ne.symm e]) _ _

theorem lift_affine' {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (v : Fin V) {N : Link V f q → ℝ} (hN : ∀ p, 0 ≤ N p) (p : Link V f q) :
    ∃ α β, 0 ≤ β ∧ ∀ N' : Link V f q → ℝ, (∀ r, r ≠ p → N' r = N r) → lift a c v N' = α + β * N' p := by
  obtain ⟨α, β, β0, h⟩ := lift_affine ha hc v hN p
  refine ⟨α, β, β0, fun N' hN' => ?_⟩
  rw [← h]
  congr 1
  funext r
  by_cases e : r = p
  · rw [e, Function.update_self]
  · rw [Function.update_of_ne e, hN' r e]

theorem lift_one (a c : ℝ) (v : Fin V) : lift a c v (fun _ : Link V f q => 1) = (a + c * q) ^ f := by
  simp [lift]

theorem le_lift {a c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (v : Fin V) {N : Link V f q → ℝ} (hN : ∀ p, 0 ≤ N p) (pin : Fin f → Fin q)
    {x : Fin f → ℝ} (x0 : ∀ j, 0 ≤ x j) (hx : ∀ j, x j ≤ a + c * N (v, j, pin j)) :
    ∏ j, x j ≤ 1 + ∑ u, (lift a c u N - 1) := by
  have h1 : ∏ j, x j ≤ lift a c v N := prod_le_prod₀ (fun j _ => x0 j) fun j _ => (hx j).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (single_le_sum (f := fun l => N (v, j, l)) (fun _ _ => hN _) (mem_univ _)) hc) _)
  have h2 := single_le_sum (f := fun u => lift a c u N - 1) (fun u _ => sub_nonneg.2 (one_le_lift ha hc u hN)) (mem_univ v)
  linarith

end Glaze.Links

end
