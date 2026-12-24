import RerandomisableKeys.SignerTrialBound
/-! A model of Pub and Wit (Z, one place, D uniform on {0, 1}, d = 0); sweep_law fails without the test or without c constant on lines. -/
namespace EitherOrderSigning.ManyMessageSet
open scoped ENNReal
open Classical
noncomputable def D0 (y : ℤ) : ℝ≥0∞ := if y ∈ ({0, 1} : Finset ℤ) then 2⁻¹ else 0
theorem D0_sum (f : ℤ → ℝ≥0∞) : ∑' y, D0 y * f y = 2⁻¹ * f 0 + 2⁻¹ * f 1 := by
  rw [tsum_eq_sum (s := {0, 1}) fun y m => by rw [D0, if_neg m, zero_mul]]; simp [D0]
theorem D0_one : ∑' y, D0 y = 1 := by simpa [ENNReal.inv_two_add_inv_two] using D0_sum fun _ => 1
theorem D0_le (y) : D0 y ≤ 2⁻¹ := by unfold D0; split <;> simp
noncomputable def P0 : Pub ℤ Unit where
  l := [()]; nd := by simp
  co _ := .id _; J p := {if p then 1 else 0}; D := D0; π := D0; π1 := D0_one
  a := 1; b := 1; e := 2⁻¹; ν := 1; W0 := 1; ηs := 0
  dom := by simp
  b0 := by simp
  W1 := by simp
noncomputable def x0 : Wit P0 where
  v _ := 1
  cv := by simp [P0]
  K _ o j := D0 (o + j); h _ _ _ := 1; N _ _ := 1
  K1 _ o := ((Equiv.addLeft o).tsum_eq D0).trans D0_one
  Kle := by simp [P0]
  hge _ o _ j _ := by simpa [P0] using (D0_le _).trans (by simp)
  h1 := by simp [P0]
  par _ o p := (tsum_eq_single (if p then 1 else 0) fun j e => if_neg e).trans_le (by simpa [P0] using D0_le _)
  acc _ _ x := x
  acc1 := by simp
theorem sweep0 (c k y) : x0.sweep c k P0.l y 1 = k (if c () then 1 else 0) (D0 y) := by
  refine (tsum_eq_single (if c () then 1 else 0) fun j e => if_neg e).trans ((if_pos rfl).trans ?_)
  show 1 * k (y - y • 1 + _ • 1) (1 * D0 (y - y • 1 + y) / 1) = _
  simp
theorem tgt0 (c φ) : tgt P0 c φ = 2⁻¹ * (if c 0 () then 0 else φ 0) + 2⁻¹ * if c 1 () then φ 1 else 0 := by
  have := D0_sum fun z => if Fits P0 c P0.l z then φ z else 0
  simp only [mul_ite, mul_zero] at this
  simp only [tgt, ite_mul, zero_mul, show ∀ z, P0.D z / P0.W0 = D0 z from fun z => div_one _, this]
  cases h : c 0 () <;> cases h' : c 1 () <;> simp [Fits, P0, h, h']
/-- the model passes half of the trials with d = 0; with the test deleted, or with c not constant on lines, the mass leaves T -/
theorem model : P0.d = 0 ∧ tgt P0 (fun _ _ => false) (fun _ => 1) = 2⁻¹ ∧
    ¬ ∑' y, P0.π y * x0.sweep (fun _ => false) (fun _ _ => 1) P0.l y 1 ≤ tgt P0 (fun _ _ => false) (fun _ => 1) ∧
    ¬ x0.pass (fun y _ => y = 0) (fun _ => 1) ≤ tgt P0 (fun y _ => y = 0) fun _ => 1 := by
  refine ⟨(add_zero _).trans (ENNReal.tsum_eq_zero.2 fun y => by by_cases h : P0.π y = 0; exact (if_pos h).trans h; exact if_neg h), by simp [tgt0], ?_, ?_⟩
  · simp only [sweep0, tgt0, mul_one, P0.π1]; simp
  · simp only [Wit.pass, sweep0, tgt0]
    rw [show P0.π = D0 from rfl, D0_sum, show x0.acc = fun _ _ x => x from rfl]; simp [P0, D0]
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.model
