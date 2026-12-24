import Seed.Statement.LockBatch
import Seed.Proof.Keys.Law
/-! Given the squares and the matrix seed, ω, t and pack(s) are affine in the values, and onto when the row has a key. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Bt
open Classical Finset Seed.Keys
variable {C : Type} (k : Timelock.Kem C) (y : Fin 8224 → Zp) (r : Rho)

theorem signs_add (a b : Fin 8224 → Zp) : signs y (a + b) = signs y a + signs y b := by
  unfold signs
  split_ifs
  · funext t i c; simp only [Pi.add_apply, add_div, Finset.sum_add_distrib, mul_add]
  · simp
theorem signs_smul (c : Zp) (a : Fin 8224 → Zp) : signs y (c • a) = c • signs y a := by
  unfold signs
  split_ifs
  · funext t i e; simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum]; ring
  · simp
theorem app_add (A : Mat) (a b : Keys.Vec) : app A (a + b) = app A a + app A b := by
  funext i c
  simp only [app, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring
theorem app_smul (A : Mat) (c : Zp) (a : Keys.Vec) : app A (c • a) = c • app A a := by
  funext i e
  simp only [app, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- The linear part of pack. -/
def packL (s : Keys.Vec) : Fin 205 → Zp := fun g => ∑ e : Fin 5, 5 ^ (e : ℕ) *
  if h : 5 * g.val + e < 1024 then s ⟨(5 * g + e) / 256, by omega⟩ (.ofNat _ (5 * g + e)) else 0
theorem pack_eq (s : Keys.Vec) : pack s = packL s + pack 0 := by
  funext g
  simp only [pack, packL, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [mul_add]
theorem packL_add (a b : Keys.Vec) : packL (a + b) = packL a + packL b := by
  funext g
  simp only [packL, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring
theorem packL_smul (c : Zp) (a : Keys.Vec) : packL (c • a) = c • packL a := by
  funext g
  simp only [packL, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- The linear part of forms. -/
def lin : Vals →ₗ[Zp] Forms where
  toFun a := (a.2, app (k.Ex r) (signs y a.1 0) + signs y a.1 1, packL (signs y a.1 0))
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, signs_add, Pi.add_apply, app_add, packL_add, Prod.mk_add_mk]
    rw [add_add_add_comm]
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, signs_smul, Pi.smul_apply, app_smul, packL_smul, Prod.smul_mk,
      RingHom.id_apply, smul_add]

theorem forms_eq (a : Vals) : forms k y r a = lin k y r a + (0, 0, pack 0) := by
  simp only [forms, lin, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero]
  rw [pack_eq]
theorem forms_sub (a : Vals) : forms k y r a - forms k y r 0 = lin k y r a := by
  rw [forms_eq, forms_eq, map_zero]; abel
theorem forms_add (a b : Vals) : forms k y r (a + b) = forms k y r a + lin k y r b := by
  rw [forms_eq, forms_eq, map_add]; abel

theorem slot_inj {t t' : Fin 2} {i i' : Fin 4} {c c' : Fin 256} {e e' : Fin 4} (h : slot t i c e = slot t' i' c' e') :
    (t, i, c) = (t', i', c') ∧ e = e' := by
  have := congrArg Fin.val h
  simp only [slot] at this
  have h1 : t.val = t'.val := by omega
  have h2 : i.val = i'.val := by omega
  have h3 : c.val = c'.val := by omega
  have h4 : e.val = e'.val := by omega
  exact ⟨by rw [Fin.ext h1, Fin.ext h2, Fin.ext h3], Fin.ext h4⟩

theorem signs_pos {y : Fin 8224 → Zp} (h : HasKey y) (a : Fin 8224 → Zp) : signs y a = fun t i c => 2⁻¹ * ∑ e,
    a (used y h (slot t i c e)) / root (y (used y h (slot t i c e))) := dif_pos h

theorem signs_unsign {a : Fin 8224 → Zp} (h : HasKey (a * a)) (z : Fin 2 → Keys.Vec) :
    signs (a * a) (unsign (a * a) z) = z := by
  let m : Fin 2 × Fin 4 × Fin 256 → Fin 8224 := fun q => used (a * a) h (slot q.1 q.2.1 q.2.2 0)
  have hm : Function.Injective m := fun q q' e => (slot_inj ((used _ h).injective e)).1
  rw [show unsign (a * a) z = Function.extend m (fun q => 2 * root ((a * a) (m q)) * z q.1 q.2.1 q.2.2) 0 from
    dif_pos h]
  funext t i c
  rw [signs_pos h]
  show 2⁻¹ * ∑ e, Function.extend m _ 0 (used (a * a) h (slot t i c e)) /
    root ((a * a) (used (a * a) h (slot t i c e))) = _
  rw [Finset.sum_eq_single 0]
  · have := hm.extend_apply (fun q => 2 * root ((a * a) (m q)) * z q.1 q.2.1 q.2.2) 0 (t, i, c)
    have hr : root ((a * a) (m (t, i, c))) ≠ 0 := root_ne (used_ne h _)
    show 2⁻¹ * (Function.extend m _ 0 (m (t, i, c)) / root ((a * a) (m (t, i, c)))) = _
    rw [this]
    have := two_ne
    field_simp
  · intro e _ he
    rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => he (slot_inj ((used _ h).injective hq)).2.symm]
    simp
  · simp

theorem packL_low (o : Fin 205 → Zp) : packL (unpackLow o) = o := by
  funext g
  unfold unpackLow
  rw [packL, Finset.sum_eq_single 0]
  · have hg : 5 * g.val + (0 : Fin 5) < 1024 := by have := g.isLt; simp; omega
    rw [dif_pos hg, if_pos (by simp [Fin.ofNat]; omega)]
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
    apply Fin.ext
    simp [Fin.ofNat]; omega
  · intro e _ he
    have : e.val ≠ 0 := fun h => he (Fin.ext h)
    have := e.isLt
    split_ifs with h1 h2
    · exfalso; simp [Fin.ofNat] at h2; omega
    · simp
    · simp
  · simp

theorem lin_back {a : Fin 8224 → Zp} (h : HasKey (a * a)) (z : Forms) : lin k (a * a) r (back k (a * a) r z) = z := by
  simp only [back, lin, LinearMap.coe_mk, AddHom.coe_mk, signs_unsign h, Matrix.cons_val_zero, Matrix.cons_val_one,
    packL_low]
  simp

theorem back_zero : back k y r 0 = 0 := by
  have e : unpackLow 0 = 0 := by funext i c; simp [unpackLow]
  have e2 : app (k.Ex r) 0 = 0 := by simpa using app_smul (k.Ex r) 0 0
  refine Prod.ext ?_ rfl
  simp only [back, Prod.snd_zero, Prod.fst_zero, e, e2, sub_zero, unsign]
  split_ifs
  · funext u
    unfold Function.extend
    split_ifs with hu
    · have : ∀ (t : Fin 2) i c, (![0, 0] : Fin 2 → Keys.Vec) t i c = 0 := fun t _ _ => by fin_cases t <;> rfl
      exact (congrArg (_ * ·) (this _ _ _)).trans (mul_zero _)
    · rfl
  · rfl

theorem tell_eq (a : Vals) (τ : Fin 205 → Zp) : tell k a τ = (a.1 * a.1,
    if HasKey (a.1 * a.1) then some (forms k (a.1 * a.1) (rho a.2) a - (0, 0, τ)) else none) := by
  refine Prod.ext rfl ?_
  by_cases h : HasKey (a.1 * a.1)
  · have e : secret a.1 = some (signs (a.1 * a.1) a.1) := (secret_pos h).trans (congrArg some (signs_pos h a.1).symm)
    simp only [tell, e, Option.map_some, if_pos h, forms, Timelock.Kem.keyOf, Prod.mk_sub_mk, sub_zero]
  · simp only [tell, secret_neg h, Option.map_none, if_neg h]
end Seed.Setup.Bt
