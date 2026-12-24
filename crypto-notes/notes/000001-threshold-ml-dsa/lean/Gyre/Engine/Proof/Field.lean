import Gyre.Engine.Statement.Plan
import Common.Tools.RingSlots
/-! # The ring S[X]/(X^16 - 10), and the field with q^16 elements

The map `Ext.ev` sends sixteen coefficients to the quotient ring. It is injective and turns each operation on `Ext` into the ring's.
Over `F_q` the quotient is a field, since the Frobenius map turns a root of `X^16 - 10` through sixteen values. -/
noncomputable section
namespace Gyre.Engine
open Common Classical Finset Polynomial Function
variable {S : Type} [CommRing S]

abbrev modulus (S : Type) [CommRing S] : S[X] := X ^ 16 - C 10
/-- The quotient ring. -/
abbrev Tower (S : Type) [CommRing S] := AdjoinRoot (modulus S)
theorem modulus_monic : (modulus S).Monic := monic_X_pow_sub_C _ (by norm_num)
def Tower.root : Tower S := AdjoinRoot.root _
theorem Tower.root_pow : (Tower.root : Tower S) ^ 16 = 10 := by
  have h := AdjoinRoot.eval₂_root (modulus S)
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [sub_eq_zero] at h
  exact h.trans (map_ofNat _ 10)

namespace Ext
/-- The element of the quotient ring with these coefficients. -/
def ev (a : Ext S) : Tower S := ∑ k, algebraMap S _ (a k) * Tower.root ^ (k : ℕ)
def poly (a : Ext S) : S[X] := ∑ k : Fin 16, C (a k) * X ^ (k : ℕ)
theorem ev_eq_mk (a : Ext S) : ev a = AdjoinRoot.mk _ (poly a) := by
  simp only [ev, poly, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Tower.root, AdjoinRoot.algebraMap_eq]
theorem coeff_poly (a : Ext S) (k : Fin 16) : (poly a).coeff k = a k := by
  simp only [poly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [sum_eq_single k (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]) (by simp)]
  simp
@[simp] theorem ev_add (a b : Ext S) : ev (a + b) = ev a + ev b := by
  simp only [ev, Pi.add_apply, map_add, add_mul, sum_add_distrib]
@[simp] theorem ev_zero : ev (0 : Ext S) = 0 := by simp [ev]
@[simp] theorem ev_neg (a : Ext S) : ev (-a) = -ev a := by simp [ev]
@[simp] theorem ev_sub (a b : Ext S) : ev (a - b) = ev a - ev b := by simp [sub_eq_add_neg]
@[simp] theorem ev_smul (x : S) (a : Ext S) : ev (x • a) = algebraMap S _ x * ev a := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]
@[simp] theorem ev_sum {ι : Type} (s : Finset ι) (f : ι → Ext S) : ev (∑ j ∈ s, f j) = ∑ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [sum_insert h, ih]
theorem ev_eq_zero {a : Ext S} (h : ev a = 0) : a = 0 := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · funext k; exact Subsingleton.elim _ _
  rw [ev_eq_mk, AdjoinRoot.mk_eq_zero] at h
  have h0 : poly a = 0 := by
    by_contra h0
    refine modulus_monic.not_dvd_of_degree_lt h0 ?_ h
    rw [degree_X_pow_sub_C (by norm_num)]
    exact degree_sum_fin_lt _
  funext k
  rw [← coeff_poly a k, h0, coeff_zero]; rfl
theorem ev_injective : Injective (ev (S := S)) := fun a b h =>
  sub_eq_zero.1 (ev_eq_zero (by rw [ev_sub, h, sub_self]))
@[simp] theorem ev_inj {a b : Ext S} : ev a = ev b ↔ a = b := ev_injective.eq_iff
theorem ev_surjective [Nontrivial S] : Surjective (ev (S := S)) := fun x => by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  have hd : (f %ₘ modulus S).degree < (16 : ℕ) := by
    have := degree_modByMonic_lt f (modulus_monic (S := S))
    rwa [degree_X_pow_sub_C (by norm_num)] at this
  refine ⟨fun k => (f %ₘ modulus S).coeff k, ?_⟩
  have e : poly (fun k : Fin 16 => (f %ₘ modulus S).coeff k) = f %ₘ modulus S := by
    simp only [poly, C_mul_X_pow_eq_monomial]
    exact (sum_fin (fun i a => monomial i a) (fun _ => map_zero _) hd).trans (sum_monomial_eq _)
  rw [ev_eq_mk, e, AdjoinRoot.mk_eq_mk]
  exact ⟨-(f /ₘ modulus S), by have := modByMonic_add_div f (modulus S); linear_combination this⟩
theorem shift_pow {R : Type} [CommRing R] {x : R} (hx : x ^ 16 = 10) (m e : Fin 16) :
    (if e ≤ m + e then 1 else 10) * x ^ ((m + e : Fin 16) : ℕ) = x ^ (m : ℕ) * x ^ (e : ℕ) := by
  have hm := m.isLt
  have he := e.isLt
  rw [← pow_add]
  by_cases h : (m : ℕ) + e < 16
  · have h1 : ((m + e : Fin 16) : ℕ) = m + e := by rw [Fin.val_add]; omega
    rw [if_pos (by rw [Fin.le_def]; omega), h1, one_mul]
  · have h1 : ((m + e : Fin 16) : ℕ) + 16 = m + e := by rw [Fin.val_add]; omega
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx]
    ring
@[simp] theorem ev_mul (a b : Ext S) : ev (a.mul b) = ev a * ev b := by
  simp only [ev, Ext.mul, map_sum, map_mul, sum_mul, apply_ite (algebraMap S (Tower S)), map_one, map_ofNat]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have := shift_pow (Tower.root_pow (S := S)) m e
  by_cases hc : e ≤ m + e <;> simp only [hc, if_true, if_false] at this ⊢ <;>
    linear_combination (algebraMap S (Tower S) (a e) * algebraMap S (Tower S) (b m)) * this
@[simp] theorem ev_of (x : S) : ev (Ext.of x) = algebraMap S _ x := by
  simp only [ev, Ext.of]
  rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp
@[simp] theorem ev_pow (a : Ext S) (n : ℕ) : ev (a.pow n) = ev a ^ n := by
  induction n with
  | zero => simp [Ext.pow]
  | succ n ih => simp [Ext.pow, ih, pow_succ]
theorem mul_comm' (a b : Ext S) : a.mul b = b.mul a := ev_injective (by simp [mul_comm])
theorem mul_assoc' (a b c : Ext S) : (a.mul b).mul c = a.mul (b.mul c) := ev_injective (by simp [mul_assoc])
theorem mul_add' (a b c : Ext S) : a.mul (b + c) = a.mul b + a.mul c := ev_injective (by simp [mul_add])
theorem add_mul' (a b c : Ext S) : (a + b).mul c = a.mul c + b.mul c := ev_injective (by simp [add_mul])
theorem of_one_mul (a : Ext S) : (Ext.of 1).mul a = a := ev_injective (by simp)
/-- Over `F_q` a public value acts by the product. -/
theorem act_eq (r x : Ext Fq) : r.act x = r.mul x := rfl
@[simp] theorem ev_act (r x : Ext Fq) : ev (r.act x) = ev r * ev x := ev_mul r x
end Ext

/-! ## The field -/
/-- A 16th root of unity whose eighth power is -1. -/
theorem zeta_pow_eight : ((10 : Fq) ^ 523776) ^ 8 = -1 := by
  rw [← pow_mul]
  have : ((10 : Fq) ^ (523776 * 8)) = ((8380416 : ℕ) : Fq) := by
    rw [show (10 : Fq) = ((10 : ℕ) : Fq) from rfl, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
    decide +kernel
  rw [this]; decide +kernel
theorem modulus_irreducible : Irreducible (modulus Fq) := by
  set ζ : Fq := 10 ^ 523776 with hζ
  have hz : IsPrimitiveRoot ζ 16 := by
    have ho : orderOf ζ = 2 ^ (3 + 1) := orderOf_eq_prime_pow (p := 2) (n := 3)
      (by rw [show 2 ^ 3 = 8 from rfl, zeta_pow_eight]; decide +kernel)
      (by rw [show 2 ^ (3 + 1) = 8 * 2 from rfl, pow_mul, zeta_pow_eight]; simp)
    exact (show 2 ^ (3 + 1) = 16 from rfl) ▸ ho ▸ IsPrimitiveRoot.orderOf ζ
  let L := AlgebraicClosure Fq
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (10 : L) (n := 16) (by norm_num)
  have h10 : (10 : L) ≠ 0 := by
    have : algebraMap Fq L 10 ≠ 0 := (_root_.map_ne_zero _).2 (by decide +kernel)
    simpa [map_ofNat] using this
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact h10 ha.symm
  have hint : IsIntegral Fq a := Algebra.IsIntegral.isIntegral a
  have hroot : aeval a (modulus Fq) = 0 := by simp [ha, map_ofNat]
  let F := FiniteField.frobeniusAlgHom Fq L
  have hF : ∀ x, F x = x ^ q := fun x => by simp [F, ZMod.card]
  have hFa : F a = algebraMap Fq L ζ * a := by
    rw [hF, show a ^ q = a ^ (16 * 523776 + 1) from rfl, pow_succ, pow_mul, ha, hζ, map_pow, map_ofNat]
  have hk : ∀ k : ℕ, aeval (algebraMap Fq L ζ ^ k * a) (minpoly Fq a) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := congrArg F ih
      rw [map_zero, ← aeval_algHom_apply, map_mul, map_pow, AlgHom.commutes, hFa] at this
      rwa [pow_succ, mul_assoc]
  have hzL : IsPrimitiveRoot (algebraMap Fq L ζ) 16 := hz.map_of_injective (algebraMap Fq L).injective
  have hdeg : 16 ≤ (minpoly Fq a).natDegree := by
    have hne : (minpoly Fq a).map (algebraMap Fq L) ≠ 0 := map_monic_ne_zero (minpoly.monic hint)
    have hsub : (range 16).image (fun k => algebraMap Fq L ζ ^ k * a) ⊆
        ((minpoly Fq a).map (algebraMap Fq L)).roots.toFinset := by
      intro x hx
      obtain ⟨k, -, rfl⟩ := mem_image.1 hx
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_map_algebraMap]
      exact hk k
    have hc := card_le_card hsub
    rw [card_image_of_injOn (fun i hi j hj h => hzL.pow_inj (mem_range.1 hi) (mem_range.1 hj) (mul_right_cancel₀ ha0 h)),
      card_range] at hc
    exact hc.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))
  have hd : (modulus Fq).natDegree = 16 := natDegree_X_pow_sub_C
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) modulus_monic (minpoly.dvd Fq a hroot) (hd ▸ hdeg)]
  exact minpoly.irreducible hint
instance : Fact (Irreducible (modulus Fq)) := ⟨modulus_irreducible⟩
/-- The field with `q^16` elements. -/
abbrev K := Tower Fq
/-- Coefficients and field elements. -/
def toK : Ext Fq ≃ K := Equiv.ofBijective Ext.ev ⟨Ext.ev_injective, Ext.ev_surjective⟩
@[simp] theorem toK_apply (a : Ext Fq) : toK a = a.ev := rfl
@[simp] theorem ev_toK_symm (x : K) : (toK.symm x).ev = x := toK.apply_symm_apply x
instance : Fintype K := Fintype.ofEquiv _ toK
theorem card_ext : Fintype.card (Ext Fq) = q ^ 16 := by simp [ZMod.card]
theorem card_K : Fintype.card K = q ^ 16 := (Fintype.card_congr toK).symm.trans card_ext
theorem Ext.ev_ne_zero {a : Ext Fq} (h : a ≠ 0) : a.ev ≠ 0 := fun h0 => h (Ext.ev_eq_zero h0)
/-- Small numbers are distinct in the field. -/
theorem cast_K_inj {i j : ℕ} (hi : i < q) (hj : j < q) (h : (i : K) = j) : i = j := by
  have h1 : algebraMap Fq K (i : Fq) = algebraMap Fq K (j : Fq) := by simpa using h
  have h2 := (algebraMap Fq K).injective h1
  have := (ZMod.natCast_eq_natCast_iff' i j q).1 h2
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
theorem cast_K_injOn {n : ℕ} (hn : n ≤ q) : Set.InjOn (Nat.cast : ℕ → K) (range n : Finset ℕ) := fun _ hi _ hj h =>
  cast_K_inj (lt_of_lt_of_le (mem_range.1 hi) hn) (lt_of_lt_of_le (mem_range.1 hj) hn) h
/-- The Lagrange weight as a product. -/
theorem ev_lagrange (n j : ℕ) (r : Ext Fq) :
    (lagrange n j r).ev = ∏ i ∈ (range n).erase j, ((j : K) - i)⁻¹ * (r.ev - i) := by
  have key : ∀ (l : List ℕ) (w : Ext Fq), (l.foldl (fun w (i : ℕ) => ((j : Fq) - i)⁻¹ • w.mul (r - .of i)) w).ev =
      w.ev * (l.map fun i : ℕ => ((j : K) - i)⁻¹ * (r.ev - i)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih => intro w; simp only [List.foldl_cons, ih, Ext.ev_smul, Ext.ev_mul, Ext.ev_sub, Ext.ev_of, map_inv₀, map_sub,
        map_natCast, List.map_cons, List.prod_cons]; ring
  have hl : ∀ l : List ℕ, (l >>= fun a => pure (a : Fq)) = l.map (Nat.cast : ℕ → Fq) := fun l => by
    induction l <;> simp_all
  rw [lagrange, hl, List.foldl_map, key, Ext.ev_of, map_one, one_mul, ← List.prod_toFinset _ (List.nodup_range.filter _)]
  congr 1
  ext i; simp [and_comm]
theorem ev_lagrange_basis (n j : ℕ) (r : Ext Fq) :
    (lagrange n j r).ev = (Lagrange.basis (range n) (Nat.cast : ℕ → K) j).eval r.ev := by
  simp [ev_lagrange, Lagrange.basis, Lagrange.basisDivisor, eval_prod]
/-- Interpolation is the field's. -/
theorem ev_interpolate (n : ℕ) (v : ℕ → Ext Fq) (r : Ext Fq) :
    (interpolate n v r).ev = (Lagrange.interpolate (range n) (Nat.cast : ℕ → K) fun j => (v j).ev).eval r.ev := by
  simp [interpolate, ev_lagrange_basis, Lagrange.interpolate_apply, eval_finsetSum, mul_comm]
theorem interpolate_node {n j : ℕ} (hn : n ≤ q) (hj : j < n) (v : ℕ → Ext Fq) : interpolate n v (.of j) = v j :=
  Ext.ev_injective (by
    rw [ev_interpolate, Ext.ev_of, map_natCast]
    exact Lagrange.eval_interpolate_at_node _ (cast_K_injOn hn) (mem_range.2 hj))
end Gyre.Engine
