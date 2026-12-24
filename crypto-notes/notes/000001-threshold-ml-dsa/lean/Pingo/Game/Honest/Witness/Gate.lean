import Pingo.Game.Honest.Witness.Path

/-! # Pingo, an honest run: Combine on the chosen path, and parts that pass -/
noncomputable section
namespace Pingo.Honest.Keyed
open Classical Finset Function Common Toy
open Pingo.Coin (Row rows)
open Pingo.Witness (flat empty empty_passes)
open JointTest (parts offsetVec Rules)

/-- The first part of the key: the constant 1 in the third polynomial. -/
def unit : Vec 5 ℤ := Pi.single 512 1
/-- The matrix and the image of the key. -/
def key : KeyOnly.Public := ((0, gate), image gate (unit, 0))
theorem gate_unit : gate.app (modq unit) = Pi.single 0 (2 ^ 22) := funext fun i => by
  have := i.2
  simp only [gate_app, modq, unit, Pi.single_apply, Fin.ext_iff, finProdFinEquiv_apply_val, Fin.coe_divNat, Fin.coe_modNat,
    Fin.val_zero, show ((2 : Fin 5) : ℕ) = 2 from rfl, show ((512 : Fin (5 * 256)) : ℕ) = 512 from rfl]
  split_ifs <;> first | omega | simp
theorem key_eq : key.2 = Pi.single 0 (2 ^ 22) := by rw [key, Common.image, gate_unit, modq_zero, add_zero]
theorem scaled : scaleUp key.pk.t1 = gate.app (modq unit) := by
  have l : low key.2 = 0 := funext fun i => by
    rw [key_eq, low_form, Pi.single_apply, Pi.zero_apply]; split_ifs <;> decide +kernel
  have := scaleUp_high_add_low key.2
  rw [l, modq_zero, add_zero] at this
  exact this.trans (key_eq.trans gate_unit.symm)
theorem key_ne : key.pk.t1 ≠ 0 := fun e => by
  have := congrFun scaled 0
  rw [e, gate_unit] at this
  revert this; decide +kernel
variable {T : ℕ} (hT : T ≤ 17) (o) (m : Fq)
theorem rounded_key : rounded key.pk challenge (modq (offsetVec o) + (modq (T • parts nonce).1 + scale challenge (m • modq unit))) =
    (m - 1) • scale challenge (Pi.single 0 (2 ^ 22)) := by
  have y : gate.app (modq (T • parts nonce).1) = 0 := gate_zero fun i h => by simp [nonce_off i h]
  rw [rounded, scaled, show key.pk.A = gate from rfl, app_add, app_add, gate_zero (offset_off o), y, app_scale, app_smul, gate_unit,
    scale_smul, zero_add, zero_add, sub_smul, one_smul]
include hT
theorem high_key (dev) : (Rules.spec T dev).high key 0 0 = 0 := funext fun i => by
  have p : (Rules.spec T dev).point key 0 = fun _ => (4092 * T : Fq) := by
    rw [Rules.point, show key.1.2 = gate from rfl, gate_zero (offset_off _), add_zero]
    funext i; show (8184 * ((0 : ZMod (2 ^ 10)).val : Fq) + 4092 * (T : Fq)) = _; simp
  have z : ∀ T ≤ 17, useHint false (4092 * (T : ℕ) : Fq) = 0 := by decide +kernel
  rw [Rules.high, p, show (Rules.spec T dev).move key 0 0 i = 0 from if_neg (by simp), highBits_form, z T hT]; simp
theorem signs : (combine key.pk 0 pick.2 (modq (offsetVec o) + (modq (T • parts nonce).1 + scale challenge (modq unit)))).isSome := by
  have r := rounded_key (T := T) o 1
  rw [one_smul, sub_self, zero_smul] at r
  rw [combine_some ?_ ?_ ?_]
  · rfl
  · rw [← modq_scale, ← modq_add, ← modq_add]
    have a : size (offsetVec o) ≤ 1 := size_le_iff_abs.2 fun i => by simp only [offsetVec]; split_ifs <;> simp
    have b : size (T • parts nonce).1 ≤ 17000 := size_le_iff_abs.2 fun i => by
      rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul]
      simp only [parts, nonce, Pi.single_apply]
      split_ifs <;> rw [abs_le] <;> omega
    have c : size unit ≤ 1 := size_le_iff_abs.2 fun i => by simp only [unit, Pi.single_apply]; split_ifs <;> simp
    have d := size_scale_le (c := challenge) (w := 49) (by decide +kernel) unit
    have e := size_add_le (T • parts nonce).1 (scale challenge unit)
    exact ((size_centred_modq _).trans (size_add_le _ _)).trans_lt (by omega)
  · rw [show pick.2.c = challenge from rfl, r]
    refine lt_of_le_of_lt (size_le_iff_abs.2 fun i => ?_ : _ ≤ 0) (by norm_num)
    simp [centred]
  · have : useHint false 0 = 0 := by decide +kernel
    rw [show pick.2.c = challenge from rfl, r]
    simp [weight, hints, highBits_form, this]
omit hT
theorem silent (far : ∀ h, useHint h ((m - 1) * 2 ^ 22) ≠ 0) :
    combine key.pk 0 pick.2 (modq (offsetVec o) + (modq (T • parts nonce).1 + scale challenge (m • modq unit))) = none := by
  have c : scale challenge (Pi.single 0 (2 ^ 22) : Vec 6 Fq) 0 = 2 ^ 22 := by
    rw [scale, ringMul, sum_eq_single 0 (fun e _ he => by
      rw [Pi.single_eq_of_ne (fun z => he (Fin.ext (by have := congrArg Fin.val z; rw [finProdFinEquiv_apply_val] at this; exact this))), mul_zero]) (by simp)]
    decide +kernel
  unfold combine
  dsimp only
  rw [show pick.2.c = challenge from rfl, rounded_key, if_neg]
  rintro ⟨-, h, -⟩
  have := h 0
  rw [Pi.smul_apply, c] at this
  exact far _ this

/-! ## Parts -/
variable {ρ : Row} (hr : ρ ∈ rows) {x : Part}
include hr
/-- A part passes with the constant `κ` if its rest is a small constant in the third polynomial. -/
theorem small_passes (κ : x.kappa = flat 0) {t : ℝ} (ht : |t| ≤ 2) (rest : ∀ p k, x.rest p k = if p = 2 ∧ k = 0 then t else 0) :
    x.Passes ρ := by
  obtain ⟨a, b, -, d⟩ := empty_passes hr
  have e : (x.checked ρ).kappa = (empty.checked ρ).kappa := by simp only [Part.checked, κ]; rfl
  have e' : (x.checked ρ).kappaSq = (empty.checked ρ).kappaSq := funext fun j => by simp only [Glaze.Checked.kappaSq, e]
  refine ⟨e ▸ a, e ▸ b, fun j => ?_, e' ▸ d⟩
  obtain ⟨v₁, v₂⟩ := Scores.Proof.variances_ge hr
  have l : (x.checked ρ).load j = t ^ 2 / (variances ρ).1 := by
    rw [Glaze.Checked.load, sum_eq_single 2 (fun p _ hp => ?_) (by simp), Scores.Proof.dev_sq hr, if_pos (by decide),
      show (x.checked ρ).poly 2 = Glaze.Witness.const t from funext fun k => by simp [Part.checked, rest, Glaze.Witness.const],
      Glaze.Witness.value_const, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [Part.checked, rest, hp, Glaze.value]
  have w : (x.checked ρ).reserve ≤ 1 / 2 :=
    max_le ((div_le_iff₀ (by linarith)).2 (by linarith)) ((div_le_iff₀ (by linarith)).2 (by linarith))
  have s : t ^ 2 / (variances ρ).1 ≤ 1 / 2 ^ 21 := (div_le_iff₀ (by linarith)).2 (by nlinarith [abs_nonneg t, sq_abs t])
  have k := pow_le_pow_left₀ (by positivity) (b j) 2
  rw [l, e', div_le_iff₀ (by linarith), Glaze.Checked.kappaSq]
  norm_num at k s w ⊢
  nlinarith
theorem full_zero (κ : x.kappa = 0) : Full ρ x := by
  have a : (x.party ρ 0).lift = 0 := by
    have : (x.party ρ 0).kappa = 0 := by ext i j; simp [Part.party, Glaze.Checked.party, Part.checked, Glaze.times, κ, Relation.whole]
    rw [Glaze.Party.lift, this, Matrix.inv_zero, Matrix.mul_zero]
  have b : (empty.party ρ 0).lift = 0 := by
    have : (empty.party ρ 0).rest = 0 := by
      ext i j; simp [Part.party, Glaze.Checked.party, Glaze.Checked.matrix, Part.checked, Glaze.times, empty]
    rw [Glaze.Party.lift, this, Matrix.zero_mul]
  have e : JointTest.noise (x.party ρ 0) = JointTest.noise (empty.party ρ 0) := by rw [JointTest.noise, JointTest.noise, a, b]; rfl
  unfold Full
  rw [e]
  exact full_of hr (empty_passes hr)
end Pingo.Honest.Keyed
