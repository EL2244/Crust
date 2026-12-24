import Graupel.Keygen.Whole.Witness.RelayPath
/-! # Key generation: the shares add up, and the check K6 passes on true forms -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay.Path
open Classical Finset Function Common
open Moulin (Fp RowShare Claim)
variable {T N : ℕ} {C : Finset Party} {ρ : Path}

/-! ## Forms, checks and shares are additive -/
/-- The factor of a form at the share of 1. -/
def constant (bits : Checks.Bits) : Form → ℤ | .third r => 116906 * entry bits r 0 | _ => 0
theorem form_eq (v : View) (φ : Form) (z : Cell → Fp) (a : Fp) :
    v.form φ z a = ∑ c, φ.factor v.table v.bits v.weights c * z c - a * constant v.bits φ := by
  unfold View.form Form.on constant
  generalize ∑ c, (φ.factor v.table v.bits v.weights c : Fp) * z c = s
  cases φ <;> simp only [Int.cast_zero, mul_zero]
theorem linear_add {ι R : Type} [Fintype ι] [CommRing R] (w z z' : ι → R) (a a' k : R) :
    ∑ c, w c * (z + z') c - (a + a') * k = ∑ c, w c * z c - a * k + (∑ c, w c * z' c - a' * k) := by
  simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring
theorem form_add (v : View) (φ : Form) (z z' : Cell → Fp) (a a' : Fp) :
    v.form φ (z + z') (a + a') = v.form φ z a + v.form φ z' a' := by
  rw [form_eq, form_eq, form_eq]; exact linear_add ..
theorem claim_add {κ : Type} [Fintype κ] (c : Claim κ) (S S' : RowShare κ) : c.check (S + S') = c.check S + c.check S' := by
  simp only [Claim.check, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
theorem claim_zero {κ : Type} [Fintype κ] (c : Claim κ) : c.check 0 = 0 := by
  simp only [Claim.check, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero]
theorem check_add (v : View) (h h' : Held) : v.check (h + h') = v.check h + v.check h' := by
  simp only [View.check, Prod.fst_add, Prod.snd_add, Pi.add_apply, claim_add, sum_add_distrib]; ring
def checkHom (v : View) : Held →+ Moulin.F := .mk' v.check (check_add v)
theorem share_add (v : View) (ι : ℕ) (h h' : Held) (n n' : Cell → ℤ) (a a' : Fp) :
    v.share (h + h') (n + n') (a + a') ι = v.share h n a ι + v.share h' n' a' ι := by
  have form (φ) : v.form φ ((h + h').1 + (a + a') • v.shift) (a + a') =
      v.form φ (h.1 + a • v.shift) a + v.form φ (h'.1 + a' • v.shift) a' := by
    rw [← form_add, Prod.fst_add, add_smul, add_add_add_comm]
  unfold View.share
  dsimp only
  split <;> simp only [Prod.mk_add_mk, add_zero, check_add]
  · refine Prod.ext (funext fun c => ?_) rfl
    simp only [Prod.fst_add, Pi.add_apply, Int.cast_add]; ring
  · rfl
  · refine congrArg (fun y => ((0, 0, y, 0) : Padded)) (funext fun φ => ?_)
    cases φ
    exacts [(add_zero (0 : Fp)).symm, form _, form _, (add_zero (0 : Fp)).symm]
  · rfl
  · refine congrArg (fun y => ((0, 0, y, 0) : Padded)) (funext fun φ => ?_)
    cases φ
    exacts [(add_zero (0 : Fp)).symm, (add_zero (0 : Fp)).symm, (add_zero (0 : Fp)).symm, form _]
  · rfl
def shareHom (v : View) (ι : ℕ) : Held × (Cell → ℤ) × Fp →+ Padded :=
  .mk' (fun y => v.share y.1 y.2.1 y.2.2 ι) fun _ _ => share_add ..

/-! ## The sums over the honest parties -/
theorem sum_handed (fit : Fit T N C) (w : Held) : ∑ j ∈ honest N C, handed N C 0 w j = w := by
  simp only [handed, Pi.zero_apply, sum_const_zero, sub_zero, sum_ite_eq', if_pos fit.lead_mem]
/-- The honest shares of a round, with the share of 1 of a corrupt party 0, add up to the share of the whole. -/
theorem total_share (fit : Fit T N C) (v : View) (ι : ℕ) :
    (∑ j ∈ honest N C, (ρ.base N C).share T j v ι + if 0 ∈ C then v.share 0 0 1 ι else 0) =
      v.share ρ.d.whole (ρ.own T N C) 1 ι := by
  have pos : 0 < N := (Nat.zero_le _).trans_lt (fit.few.trans_le fit.room)
  have e : (∑ j ∈ honest N C, (handed N C 0 ρ.d.whole j, if j.val < T then (ρ.f j).own else 0, if j = 0 then (1 : Fp) else 0) +
      if 0 ∈ C then (0, 0, 1) else 0) = (ρ.d.whole, ρ.own T N C, 1) := by
    simp only [← prod_mk_sum, sum_handed fit, ← sum_filter (fun j : Party => j.val < T), sum_ite_eq', mem_honest]
    by_cases m : 0 ∈ C
    · rw [if_pos m, if_neg fun u => u.2 m]
      exact Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))
    · rw [if_neg m, if_pos ⟨pos, m⟩, add_zero]; rfl
  have := congrArg (shareHom v ι) e
  rw [map_add, map_sum, apply_ite (shareHom v ι), map_zero] at this
  exact this

/-! ## The returned forms are true -/
theorem truth_congr {v v' : View} (a : v.came = v'.came) (φ : Form)
    (b : φ.factor v.table v.bits v.weights = φ.factor v'.table v'.bits v'.weights) (c : v.bits = v'.bits) :
    ρ.truth v φ = ρ.truth v' φ := by
  have e : v.shift = v'.shift := by unfold View.shift View.gamma View.opened; rw [a]
  rw [truth, truth, form_eq, form_eq, e, b, c]
theorem truth_bit (v : View) (b : Fin 2) : ρ.truth v (.bit b) = ρ.d.value (.bit b) := by
  rw [truth, form_eq, Fintype.sum_eq_single (.bit b) fun c h => ?_]
  · simp only [Form.factor, constant, if_true, Int.cast_one, one_mul, Int.cast_zero, sub_zero]
    exact add_zero _
  · rcases c with _ | b' | _
    · exact (congrArg (· * _) Int.cast_zero).trans (zero_mul _)
    · rw [Form.factor, if_neg fun e => h (by rw [e]), Int.cast_zero, zero_mul]
    · exact (congrArg (· * _) Int.cast_zero).trans (zero_mul _)
theorem factor_second (t t' bits w w' r) : (Form.second r).factor t bits w = (Form.second r).factor t' bits w' := by
  funext c
  rcases c with _ | _ | x
  exacts [rfl, rfl, by cases x <;> rfl]
theorem factor_third (t t' bits w w' r) : (Form.third r).factor t bits w = (Form.third r).factor t' bits w' := by
  funext c
  rcases c with p | _ | x
  exacts [by cases p <;> rfl, rfl, by cases x <;> rfl]
theorem forms_true (same : ∀ v J, ρ.sums v J = J) (φ : Form) : ρ.truth (ρ.v31 T N C) φ = (ρ.v31 T N C).forms φ := by
  rcases φ with b | r | r | d
  · show _ = ρ.d.value (.bit b) - (ρ.own T N C (.bit b) : ℤ)
    rw [truth_bit, own, Finset.sum_apply, sum_eq_zero (f := fun i => (ρ.f i).own (.bit b)) fun _ _ => rfl, Int.cast_zero, sub_zero]
  · exact truth_congr (v := ρ.v31 T N C) (v' := ρ.v26 T N C) rfl (.second r) (factor_second ..) rfl
  · exact truth_congr (v := ρ.v31 T N C) (v' := ρ.v26 T N C) rfl (.third r) (factor_third ..) rfl
  · have e : (ρ.v31 T N C).forms (.digit d) = ρ.sums (ρ.v28 T N C) (fun d => ρ.truth (ρ.v28 T N C) (.digit d)) d := rfl
    rw [e, same]
    exact truth_congr (v := ρ.v31 T N C) (v' := ρ.v28 T N C) rfl (.digit d) rfl rfl

/-! ## The check value -/
theorem claim_true {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ι → Fp) (b : κ → Fp) (y : κ → Moulin.F) (z : ι → Fp)
    (key : Moulin.F) (h : ∀ f, ∑ c, a f c * z c = b f) :
    Claim.check ⟨fun c => ∑ f, a f c • y f, ∑ f, b f • y f⟩ (key, fun c => z c • key) = 0 := by
  simp only [Claim.check, ← h, sum_smul, sum_mul, smul_mul_assoc, mul_smul_comm, smul_sum, smul_smul, mul_comm (z _)]
  rw [sum_comm, sub_self]
theorem coin_true (c : Fin 3 → Fp) (key : Moulin.F) :
    Claim.check ⟨Moulin.basis, Moulin.coords.symm c⟩ (key, fun a => c a • key) = 0 := by
  simp only [Claim.check, Moulin.coords, Module.Basis.equivFun_symm_apply, sum_mul, mul_smul_comm, smul_mul_assoc, sub_self]
theorem long_true {v : View} (h : ∀ φ, ρ.truth v φ = v.forms φ) (c s) :
    v.check (ρ.d.value, ρ.d.whole.2.1, c, s) =
      ∑ k, ∑ r, Claim.check ⟨Moulin.basis, Moulin.coords.symm (v.coin k r)⟩ (s k r) := by
  have long := claim_true (fun φ c => (φ.factor v.table v.bits v.weights c : Fp)) (fun φ => v.forms φ - v.form φ v.shift 1)
    v.factors ρ.d.value ρ.d.key fun φ => by
      have := form_add v φ ρ.d.value v.shift 0 1
      rw [zero_add, form_eq v φ ρ.d.value, zero_mul, sub_zero] at this
      rw [← h, truth, this, add_sub_cancel_right]
  unfold View.check Drawn.whole
  dsimp only
  rw [long, zero_add]
/-- The check on the long row alone. -/
theorem check_long (fit : Fit T N C) (same : ∀ v J, ρ.sums v J = J) :
    ∑ j ∈ honest N C, (ρ.v31 T N C).check (((ρ.base N C).held j).1, ((ρ.base N C).held j).2.1, 0, 0) = 0 := by
  let π : Held →+ Held := .mk' (fun h => (h.1, h.2.1, 0, 0)) fun _ _ => by simp only [Prod.mk_add_mk, add_zero]; rfl
  replace same := forms_true (T := T) (N := N) (C := C) same
  have := map_sum ((checkHom (ρ.v31 T N C)).comp π) (handed N C 0 ρ.d.whole) (honest N C)
  rw [sum_handed fit] at this
  generalize ρ.v31 T N C = v at this same ⊢
  have e := long_true same 0 0
  simp only [Pi.zero_apply, claim_zero, sum_const_zero] at e
  simp only [AddMonoidHom.comp_apply, π, checkHom, AddMonoidHom.mk'_apply] at this
  exact this.symm.trans e
theorem check_all (fit : Fit T N C) (same : ∀ v J, ρ.sums v J = J) (coins : ρ.P.coin = ρ.d.coin) :
    ∑ j ∈ honest N C, (ρ.v31 T N C).check ((ρ.base N C).held j) = 0 := by
  have e : (ρ.v31 T N C).coin = ρ.d.coin := coins ▸ funext fun k => by fin_cases k <;> rfl
  refine (map_sum (checkHom (ρ.v31 T N C)) (handed N C 0 ρ.d.whole) _).symm.trans ?_
  rw [sum_handed fit]
  refine (long_true (forms_true same) _ _).trans ?_
  simp only [e, coin_true, sum_const_zero]
end Graupel.Keygen.Whole.Relay.Path
