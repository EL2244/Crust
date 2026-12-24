import Block.Statement.Messages
import Moulin.Proof.CoverAlgebra
import Common.Tools.Norm
/-! # Three values as one element, and the parts of the key vector -/
noncomputable section
namespace Block
open Common Moulin MoulinUnaided Finset Classical Function
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {m n : ℕ}

theorem coords_group (x : Fin m → Fp) (g : ℕ) (a : Fin 3) :
    coords (group x g) a = if h : 3 * g + a.val < m then x ⟨3 * g + a, h⟩ else 0 := by
  rw [group, LinearEquiv.apply_symm_apply]
/-- `group` as a linear map. -/
def groupMap (m g : ℕ) : (Fin m → Fp) →ₗ[Fp] F where
  toFun x := group x g
  map_add' x y := coords.injective (funext fun a => by
    simp only [map_add, Pi.add_apply, coords_group]; split_ifs <;> simp)
  map_smul' c x := coords.injective (funext fun a => by
    simp only [map_smul, Pi.smul_apply, coords_group, RingHom.id_apply]; split_ifs <;> simp)
theorem group_add (x y : Fin m → Fp) (g : ℕ) : group (x + y) g = group x g + group y g := (groupMap m g).map_add x y
theorem group_sub (x y : Fin m → Fp) (g : ℕ) : group (x - y) g = group x g - group y g := (groupMap m g).map_sub x y
theorem group_zero (g : ℕ) : group (0 : Fin m → Fp) g = 0 := (groupMap m g).map_zero
theorem group_smul (c : Fp) (x : Fin m → Fp) (g : ℕ) : group (c • x) g = c • group x g := (groupMap m g).map_smul c x
theorem group_sum {ι : Type} (s : Finset ι) (x : ι → Fin m → Fp) (g : ℕ) : group (∑ i ∈ s, x i) g = ∑ i ∈ s, group (x i) g :=
  map_sum (groupMap m g) x s
theorem ungroup_group (h : m ≤ 3 * n) (x : Fin m → Fp) : ungroup (fun g : Fin n => group x g) = x := funext fun i => by
  have h1 : i.val / 3 < n := by have := i.2; omega
  have h2 : 3 * (i.val / 3) + i.val % 3 < m := by have := i.2; omega
  rw [ungroup, dif_pos h1, coords_group, dif_pos h2]
  exact congrArg x (Fin.ext (Nat.div_add_mod _ _))
theorem group_injective (h : m ≤ 3 * n) : Injective fun (x : Fin m → Fp) (g : Fin n) => group x g :=
  LeftInverse.injective (ungroup_group h)
/-- All groups of a list vanish just when the list does. -/
theorem group_eq_zero (h : m ≤ 3 * n) {x : Fin m → Fp} : (∀ g : Fin n, group x g = 0) ↔ x = 0 :=
  ⟨fun e => group_injective h (funext fun g => (e g).trans (group_zero _).symm), fun e _ => e ▸ group_zero _⟩
theorem group_eq_iff (h : m ≤ 3 * n) {x y : Fin m → Fp} : (∀ g : Fin n, group x g - group y g = 0) ↔ x = y := by
  simp only [← group_sub, group_eq_zero h, sub_eq_zero]
theorem ungroup_add (u v : Fin n → F) : (ungroup (u + v) : Fin m → Fp) = ungroup u + ungroup v := funext fun i => by
  simp only [ungroup, Pi.add_apply, map_add]; split_ifs <;> simp
theorem ungroup_sub (u v : Fin n → F) : (ungroup (u - v) : Fin m → Fp) = ungroup u - ungroup v := funext fun i => by
  simp only [ungroup, Pi.sub_apply, map_sub]; split_ifs <;> simp
theorem ungroup_zero : (ungroup (0 : Fin n → F) : Fin m → Fp) = 0 := funext fun i => by
  simp only [ungroup, Pi.zero_apply, map_zero]; split_ifs <;> rfl
theorem el_mul (c : Fp) (y : F) : el c * y = c • y := (Algebra.smul_def c y).symm
theorem mul_el (c : Fp) (y : F) : y * el c = c • y := by rw [mul_comm, el_mul]
theorem el_injective : Injective el := (algebraMap Fp F).injective
/-- A full group, as a sum over the basis. -/
theorem group_eq_sum (x : Fin m → Fp) (g : ℕ) (h : 3 * g + 2 < m) :
    group x g = ∑ a : Fin 3, basis a * el (x ⟨3 * g + a.val, by omega⟩) := by
  rw [group, show ∀ y, coords.symm y = basis.equivFun.symm y from fun _ => rfl, Module.Basis.equivFun_symm_apply]
  exact sum_congr rfl fun a _ => by rw [dif_pos (by omega), mul_el]
theorem basis_zero : basis 0 = 1 := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.coe_basis]; exact pow_zero _
theorem coords_basis (a b : Fin 3) : coords (basis a) b = if a = b then 1 else 0 := basis.equivFun_self a b
theorem fst_el (x : Fp) : fst (el x) = x := by
  rw [fst, show el x = x • basis 0 by rw [basis_zero, ← el_mul, mul_one], map_smul, Pi.smul_apply, coords_basis]; simp
theorem fst_add (x y : F) : fst (x + y) = fst x + fst y := by simp [fst]
theorem fst_sub (x y : F) : fst (x - y) = fst x - fst y := by simp [fst]
/-- The element of two bits gives the bits. -/
theorem bits_injective : Injective bitsOf := fun b b' e => by
  unfold bitsOf at e
  have e0 := congrArg (coords · 0) e; have e1 := congrArg (coords · 1) e
  have h (x : Fp) : el x = x • basis 0 := by rw [basis_zero, ← el_mul, mul_one]
  simp only [el_mul] at e0 e1
  simp only [h, map_add, map_smul, Pi.add_apply, Pi.smul_apply, coords_basis] at e0 e1
  obtain ⟨_ | _, _ | _⟩ := b <;> obtain ⟨_ | _, _ | _⟩ := b' <;> simp_all

/-! ## The key vector -/
namespace KeyVec
open MoulinUnaided.KeyVec
variable (u v : KeyVec)
theorem values_add : values (u + v) = u.values + v.values := ungroup_add u v
theorem values_sub : values (u - v) = u.values - v.values := ungroup_sub u v
theorem s1_add : s1 (u + v) = u.s1 + v.s1 := funext fun _ => congrFun (values_add u v) _
theorem s2_add : s2 (u + v) = u.s2 + v.s2 := funext fun _ => congrFun (values_add u v) _
theorem gamma_add : gamma (u + v) = u.gamma + v.gamma := funext fun _ => congrFun (values_add u v) _
theorem s1_sub : s1 (u - v) = u.s1 - v.s1 := funext fun _ => congrFun (values_sub u v) _
theorem s2_sub : s2 (u - v) = u.s2 - v.s2 := funext fun _ => congrFun (values_sub u v) _
theorem gamma_sub : gamma (u - v) = u.gamma - v.gamma := funext fun _ => congrFun (values_sub u v) _
theorem s1_zero : s1 0 = 0 := funext fun _ => congrFun ungroup_zero _
theorem modP_pair : modP v.pair = (v.s1, v.s2) := Prod.ext (funext fun k => ZMod.coe_valMinAbs (v.s1 k)) (funext fun k => ZMod.coe_valMinAbs (v.s2 k))
end KeyVec
theorem values_keyVec (s : Pair) : (keyVec s).values = keyValues s := ungroup_group (by norm_num) _
theorem s1_keyVec (s : Pair) : (keyVec s).s1 = (modP s).1 := funext fun k => by
  rw [KeyVec.s1, values_keyVec, keyValues, dif_pos k.2]; rfl
theorem s2_keyVec (s : Pair) : (keyVec s).s2 = (modP s).2 := funext fun k => by
  have := k.2
  rw [KeyVec.s2, values_keyVec, keyValues, dif_neg (by simp), dif_pos (by simp; omega)]
  exact congrArg (fun i => ((s.2 i : ℤ) : Fp)) (Fin.ext (by simp))
theorem gamma_keyVec (s : Pair) : (keyVec s).gamma = fun k => (gammaOf s k : Fp) := funext fun k => by
  rw [KeyVec.gamma, values_keyVec, keyValues, dif_neg (by simp; omega), dif_neg (by simp)]
  exact congrArg (fun i => ((gammaOf s i : ℤ) : Fp)) (Fin.ext (by simp))
theorem valMinAbs_small {x : ℤ} (h : |x| ≤ 2 ^ 40) : (x : Fp).valMinAbs = x := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  rw [abs_le] at h
  rw [Set.mem_Ioc, show ((P : ℕ) : ℤ) = 16476570255361 from rfl]
  omega
/-- The key vector of a short key gives the key back. -/
theorem pair_keyVec {s : Pair} (h : size s.1 ≤ 4 ∧ size s.2 ≤ 4) : (keyVec s).pair = s := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · show ((keyVec s).s1 k).valMinAbs = _
    rw [s1_keyVec]; exact valMinAbs_small ((size_le_iff_abs.1 h.1 k).trans (by norm_num))
  · show ((keyVec s).s2 k).valMinAbs = _
    rw [s2_keyVec]; exact valMinAbs_small ((size_le_iff_abs.1 h.2 k).trans (by norm_num))
end Block
