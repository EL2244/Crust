import GyreHelped.Engine.Statement.Check
import MoulinMajority.Model.Irreducible
/-! # The field of coins

The map `Ext.ev` sends sixteen coordinates to `ℤ/q[Z]/(Z^16 - 5)`, which is a field since `Z^16 - 5` is irreducible modulo `q`.
It is a bijection and turns each operation on coordinates into the field's. Interpolation at the nodes is the field's. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function

/-- The modulus `Z^16 - 5`. -/
abbrev modulus : Fq[X] := X ^ 16 - C 5
instance : Fact (Irreducible modulus) := ⟨MoulinMajority.five_irreducible⟩
/-- The field with `q^16` elements. -/
abbrev F16 := AdjoinRoot modulus
theorem modulus_monic : modulus.Monic := monic_X_pow_sub_C _ (by norm_num)
/-- The root `Z`. -/
def zroot : F16 := AdjoinRoot.root _
theorem zroot_pow : zroot ^ 16 = (5 : F16) := by
  have h := AdjoinRoot.eval₂_root modulus
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [sub_eq_zero] at h
  exact h.trans (map_ofNat _ 5)

namespace Ext
/-- The element of the field with these coordinates. -/
def ev (a : Ext Fq) : F16 := ∑ k, algebraMap Fq F16 (a k) * zroot ^ (k : ℕ)
/-- The polynomial with these coefficients. -/
def poly (a : Ext Fq) : Fq[X] := ∑ k : Fin 16, C (a k) * X ^ (k : ℕ)
theorem ev_eq_mk (a : Ext Fq) : ev a = AdjoinRoot.mk _ (poly a) := by
  simp only [ev, poly, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, zroot, AdjoinRoot.algebraMap_eq]
theorem coeff_poly (a : Ext Fq) (k : Fin 16) : (poly a).coeff k = a k := by
  simp only [poly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [sum_eq_single k (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]) (by simp)]
  simp
@[simp] theorem ev_add (a b : Ext Fq) : ev (a + b) = ev a + ev b := by
  simp only [ev, Pi.add_apply, map_add, add_mul, sum_add_distrib]
@[simp] theorem ev_zero : ev (0 : Ext Fq) = 0 := by simp [ev]
@[simp] theorem ev_neg (a : Ext Fq) : ev (-a) = -ev a := by simp [ev]
@[simp] theorem ev_sub (a b : Ext Fq) : ev (a - b) = ev a - ev b := by simp [sub_eq_add_neg]
@[simp] theorem ev_smul (x : Fq) (a : Ext Fq) : ev (x • a) = algebraMap Fq F16 x * ev a := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]
@[simp] theorem ev_sum {ι : Type} (s : Finset ι) (f : ι → Ext Fq) : ev (∑ j ∈ s, f j) = ∑ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [sum_insert h, ih]
theorem ev_eq_zero {a : Ext Fq} (h : ev a = 0) : a = 0 := by
  rw [ev_eq_mk, AdjoinRoot.mk_eq_zero] at h
  have h0 : poly a = 0 := by
    by_contra h0
    refine modulus_monic.not_dvd_of_degree_lt h0 ?_ h
    rw [degree_X_pow_sub_C (by norm_num)]
    exact degree_sum_fin_lt _
  funext k
  rw [← coeff_poly a k, h0, coeff_zero]; rfl
theorem ev_injective : Injective ev := fun a b h => sub_eq_zero.1 (ev_eq_zero (by rw [ev_sub, h, sub_self]))
@[simp] theorem ev_inj {a b : Ext Fq} : ev a = ev b ↔ a = b := ev_injective.eq_iff
theorem ev_surjective : Surjective ev := fun x => by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  have hd : (f %ₘ modulus).degree < (16 : ℕ) := by
    have := degree_modByMonic_lt f modulus_monic
    rwa [degree_X_pow_sub_C (by norm_num)] at this
  refine ⟨fun k => (f %ₘ modulus).coeff k, ?_⟩
  have e : poly (fun k : Fin 16 => (f %ₘ modulus).coeff k) = f %ₘ modulus := by
    simp only [poly, C_mul_X_pow_eq_monomial]
    exact (sum_fin (fun i a => monomial i a) (fun _ => map_zero _) hd).trans (sum_monomial_eq _)
  rw [ev_eq_mk, e, AdjoinRoot.mk_eq_mk]
  exact ⟨-(f /ₘ modulus), by have := modByMonic_add_div f modulus; linear_combination this⟩
theorem shift_pow {R : Type} [CommRing R] {x : R} (hx : x ^ 16 = 5) (m e : Fin 16) :
    (if e ≤ m + e then 1 else 5) * x ^ ((m + e : Fin 16) : ℕ) = x ^ (m : ℕ) * x ^ (e : ℕ) := by
  have hm := m.isLt
  have he := e.isLt
  rw [← pow_add]
  by_cases h : (m : ℕ) + e < 16
  · have h1 : ((m + e : Fin 16) : ℕ) = m + e := by rw [Fin.val_add]; omega
    rw [if_pos (by rw [Fin.le_def]; omega), h1, one_mul]
  · have h1 : ((m + e : Fin 16) : ℕ) + 16 = m + e := by rw [Fin.val_add]; omega
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx]
    ring
theorem act_apply (r x : Ext Fq) (k : Fin 16) :
    r.act x k = ∑ i, (if i ≤ k then 1 else 5) * (r i * x (k - i)) := by
  simp only [act, smul_eq_mul, mul_assoc]
@[simp] theorem ev_act (a b : Ext Fq) : ev (a.act b) = ev a * ev b := by
  have e1 : a.act b = fun k => ∑ i, (if i ≤ k then 1 else 5) * (a i * b (k - i)) := funext (act_apply a b)
  rw [e1]
  simp only [ev, map_sum, map_mul, sum_mul, apply_ite (algebraMap Fq F16), map_one, map_ofNat]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have := shift_pow zroot_pow m e
  by_cases hc : e ≤ m + e <;> simp only [hc, if_true, if_false] at this ⊢ <;>
    linear_combination (algebraMap Fq F16 (a e) * algebraMap Fq F16 (b m)) * this
@[simp] theorem ev_mul (a b : Ext Fq) : ev (a.mul b) = ev a * ev b := ev_act a b
@[simp] theorem ev_of (x : Fq) : ev (Ext.of x) = algebraMap Fq F16 x := by
  simp only [ev, Ext.of]
  rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp
@[simp] theorem ev_pow (a : Ext Fq) (n : ℕ) : ev (a.pow n) = ev a ^ n := by
  induction n with
  | zero => simp [Ext.pow]
  | succ n ih => simp [Ext.pow, ih, pow_succ]
@[simp] theorem ev_scale (r : Ext Fq) (x : Fq) : ev (r.scale x) = ev r * algebraMap Fq F16 x := by
  simp only [ev, scale, smul_eq_mul, map_mul, sum_mul]
  exact sum_congr rfl fun _ _ => by ring
theorem mul_comm' (a b : Ext Fq) : a.mul b = b.mul a := ev_injective (by simp [mul_comm])
theorem mul_assoc' (a b c : Ext Fq) : (a.mul b).mul c = a.mul (b.mul c) := ev_injective (by simp [mul_assoc])
end Ext

/-- Coordinates and field elements. -/
def toF16 : Ext Fq ≃ F16 := Equiv.ofBijective Ext.ev ⟨Ext.ev_injective, Ext.ev_surjective⟩
@[simp] theorem toF16_apply (a : Ext Fq) : toF16 a = a.ev := rfl
instance : Fintype F16 := Fintype.ofEquiv _ toF16
theorem card_ext : Fintype.card (Ext Fq) = q ^ 16 := by simp [ZMod.card]
theorem card_F16 : Fintype.card F16 = q ^ 16 := (Fintype.card_congr toF16).symm.trans card_ext
theorem Ext.ev_ne_zero {a : Ext Fq} (h : a ≠ 0) : a.ev ≠ 0 := fun h0 => h (Ext.ev_eq_zero h0)
/-- Small numbers are distinct in the field. -/
theorem cast_F16_inj {i j : ℕ} (hi : i < q) (hj : j < q) (h : (i : F16) = j) : i = j := by
  have h1 : algebraMap Fq F16 (i : Fq) = algebraMap Fq F16 (j : Fq) := by simpa using h
  have h2 := (algebraMap Fq F16).injective h1
  have := (ZMod.natCast_eq_natCast_iff' i j q).1 h2
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
theorem cast_F16_injOn {s : Finset ℕ} (hs : ∀ i ∈ s, i < q) : Set.InjOn (Nat.cast : ℕ → F16) s := fun _ hi _ hj h =>
  cast_F16_inj (hs _ hi) (hs _ hj) h
@[simp] theorem Ext.ev_of_nat (j : ℕ) : (Ext.of (j : Fq)).ev = (j : F16) := by simp

/-- The Lagrange weight as a product. -/
theorem ev_weight (lo n j : ℕ) (r : Ext Fq) :
    (nodeWeight lo n j r).ev = ∏ i ∈ (Ico lo (lo + n)).erase j, ((j : F16) - i)⁻¹ * (r.ev - i) := by
  have key : ∀ (l : List ℕ) (w : Ext Fq), (l.foldl (fun w (i : ℕ) => ((j : Fq) - i)⁻¹ • w.mul (r - .of (i : Fq))) w).ev =
      w.ev * (l.map fun i : ℕ => ((j : F16) - i)⁻¹ * (r.ev - i)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih => intro w; simp only [List.foldl_cons, ih, Ext.ev_smul, Ext.ev_mul, Ext.ev_sub, Ext.ev_of, map_inv₀,
        map_sub, map_natCast, List.map_cons, List.prod_cons]; ring
  have hl : ∀ l : List ℕ, (l >>= fun a => pure (a : Fq)) = l.map (Nat.cast : ℕ → Fq) := fun l => by
    induction l <;> simp_all
  rw [nodeWeight, hl, List.foldl_map, key, Ext.ev_of, map_one, one_mul, ← List.prod_toFinset _ ((List.nodup_range').filter _)]
  congr 1
  ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range', Finset.mem_erase, Finset.mem_Ico, ne_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, h⟩; exact ⟨h, by omega, by omega⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨⟨i - lo, by omega, by omega⟩, h⟩
theorem ev_weight_basis (lo n j : ℕ) (r : Ext Fq) :
    (nodeWeight lo n j r).ev = (Lagrange.basis (Ico lo (lo + n)) (Nat.cast : ℕ → F16) j).eval r.ev := by
  simp [ev_weight, Lagrange.basis, Lagrange.basisDivisor, eval_prod]
/-- Interpolation is the field's. -/
theorem ev_interp (lo n : ℕ) (v : ℕ → Ext Fq) (r : Ext Fq) :
    (interp lo n v r).ev = (Lagrange.interpolate (Ico lo (lo + n)) (Nat.cast : ℕ → F16) fun j => (v j).ev).eval r.ev := by
  simp [interp, ev_weight_basis, Lagrange.interpolate_apply, eval_finsetSum, mul_comm]
theorem interp_node {lo n j : ℕ} (hn : lo + n ≤ q) (hj : j ∈ Ico lo (lo + n)) (v : ℕ → Ext Fq) :
    interp lo n v (.of (j : Fq)) = v j :=
  Ext.ev_injective (by
    rw [ev_interp, Ext.ev_of_nat]
    exact Lagrange.eval_interpolate_at_node _ (cast_F16_injOn fun i hi => by simp at hi; omega) hj)
end GyreHelped.Engine
