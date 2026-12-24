import GyreHelped.Statement.Layer
import GyreHelped.Statement.Handoff
import Fips204.Proof.Ring
import Mathlib.FieldTheory.KummerPolynomial
/-! # The field of the locks and the points of the hand-off, as the crate fixes them

The model's claims hold for every lock field and for all distinct points. The crate computes in
`𝔽_q[Z]/(Z¹¹ - 2)`, holds an element as its eleven coordinates, and packs `(Ē, ψ, ψ')` into 284 elements: first the 308 values
of `Ē`, eleven to an element, and then, for each slot of FIPS 204's transform, the five values of `ψ` and the six of `ψ'` there.
Helper `a` has the point `a + 1`, and lane `s` has the point `-s`. -/
noncomputable section
namespace Refine.GyreHelped
open Classical Finset Function Polynomial Common _root_.GyreHelped
open Fips204.Ntt (ntt elt)

/-- `Z¹¹ - 2`. -/
def modulus : Fq[X] := X ^ 11 - C 2
theorem modulus_monic : modulus.Monic := monic_X_pow_sub_C _ (by decide)
/-- It is irreducible, since 11 is prime and 2 is no eleventh power: `2^((q - 1)/11) ≠ 1`. -/
theorem modulus_irreducible : Irreducible modulus := by
  refine X_pow_sub_C_irreducible_of_prime (by norm_num) fun b hb => ?_
  have h0 : b ≠ 0 := by rintro rfl; exact absurd hb (by decide)
  have h1 : b ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h0
  rw [show q - 1 = 11 * (93 * 2 ^ 13) from rfl, pow_mul, hb, pow_mul] at h1
  have sq (x : Fq) (n : ℕ) : x ^ 2 ^ (n + 1) = (x * x) ^ 2 ^ n := by rw [pow_succ', pow_mul, pow_two]
  simp only [sq, pow_one] at h1
  revert h1
  decide +kernel
instance : Fact (Irreducible modulus) := ⟨modulus_irreducible⟩

/-- The field of the locks. -/
abbrev F11 := AdjoinRoot modulus
/-- The element with the coordinates `c`: `∑ₖ cₖ Zᵏ`. -/
def elem (c : Fin 11 → Fq) : F11 := ∑ k, c k • AdjoinRoot.root modulus ^ (k : ℕ)
/-- The coordinates of an element: the coefficients of its representative of degree below 11. -/
def coords (y : F11) : Fin 11 → Fq := fun k => (AdjoinRoot.modByMonicHom modulus_monic y).coeff k
theorem modulus_degree : modulus.degree = 11 := degree_X_pow_sub_C (by decide) _
theorem elem_eq (c : Fin 11 → Fq) : elem c = AdjoinRoot.mk modulus (∑ k, C (c k) * X ^ (k : ℕ)) := by
  simp only [elem, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
theorem coords_elem (c : Fin 11 → Fq) : coords (elem c) = c := by
  funext k
  rw [coords, elem_eq, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff modulus_monic).2
    (modulus_degree ▸ degree_sum_fin_lt c), finsetSum_coeff]
  simp [coeff_C_mul, coeff_X_pow, Fin.val_inj]
theorem elem_coords (y : F11) : elem (coords y) = y := by
  have h : (AdjoinRoot.modByMonicHom modulus_monic y).degree < 11 := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.modByMonicHom_mk, ← modulus_degree]
    exact degree_modByMonic_lt f modulus_monic
  rw [elem_eq]
  unfold coords
  rw [sum_fin (fun i a => C a * X ^ i) (by simp) h, sum_C_mul_X_pow_eq]
  exact AdjoinRoot.mk_leftInverse modulus_monic y
theorem elem_injective : Injective elem := LeftInverse.injective coords_elem
theorem elem_add (a b : Fin 11 → Fq) : elem (a + b) = elem a + elem b := by
  simp only [elem, Pi.add_apply, add_smul, sum_add_distrib]
theorem elem_smul (x : Fq) (a : Fin 11 → Fq) : elem (x • a) = x • elem a := by
  simp only [elem, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]
instance : Fintype F11 := .ofSurjective elem fun y => ⟨_, elem_coords y⟩

/-- Coordinate `b` of element `a` of the packed values. -/
def coord (v : (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) (a : Fin 284) (b : Fin 11) : Fq :=
  if ha : a.val < 28 then v.1 ⟨11 * a + b, by omega⟩
  else if hb : b.val < 5 then ntt (elt v.2.1 ⟨b, hb⟩) ⟨a - 28, by omega⟩
  else ntt (elt v.2.2 ⟨b - 5, by omega⟩) ⟨a - 28, by omega⟩
/-- The crate's map into `F^284`. -/
def pack : ((Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) →ₗ[Fq] (Fin 284 → F11) where
  toFun v a := elem (coord v a)
  map_add' x y := by
    funext a
    rw [Pi.add_apply, ← elem_add]
    congr 1
    funext b
    simp only [coord, Pi.add_apply]
    split_ifs
    · rfl
    all_goals simp [ntt, elt, add_mul, sum_add_distrib]
  map_smul' c x := by
    funext a
    rw [RingHom.id_apply, Pi.smul_apply, ← elem_smul]
    congr 1
    funext b
    simp only [coord, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rfl
    all_goals simp [ntt, elt, mul_sum, mul_assoc]
theorem pack_injective : Injective pack := by
  intro x y h
  have e (a : Fin 284) (b : Fin 11) : coord x a b = coord y a b := congrFun (elem_injective (congrFun h a)) b
  have ext {n : ℕ} {u v : Vec n Fq} (h : ∀ j p, ntt (elt u j) p = ntt (elt v j) p) : u = v := by
    funext i
    obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    have e : ntt (elt u j) = ntt (elt v j) := by funext p; exact h j p
    have : elt u j = elt v j := Fips204.Ntt.ntt_injective e
    exact congrFun this k
  refine Prod.ext (funext fun i => ?_) (Prod.ext (ext fun j p => ?_) (ext fun j p => ?_))
  · have := e ⟨i / 11, by omega⟩ ⟨i % 11, by omega⟩
    simp only [coord, dif_pos (show i.val / 11 < 28 by omega)] at this
    convert this using 3 <;> omega
  · have := e ⟨28 + p, by omega⟩ ⟨j, by omega⟩
    simpa only [coord, dif_neg (show ¬ 28 + p.val < 28 by omega), dif_pos j.2, Nat.add_sub_cancel_left] using this
  · have := e ⟨28 + p, by omega⟩ ⟨j + 5, by omega⟩
    simpa only [coord, dif_neg (show ¬ 28 + p.val < 28 by omega), dif_neg (show ¬ j.val + 5 < 5 by omega), Nat.add_sub_cancel,
      Nat.add_sub_cancel_left] using this
/-- The lock field of the crate. -/
abbrev lock : Layer.LockField := ⟨F11, 284, pack, pack_injective⟩

/-- The points of `m` helpers and `k` lanes. -/
def points (m k : ℕ) (h : m + k ≤ q) : Handoff.Points m k where
  helper a := (a.val + 1 : ℕ)
  lane s := -(s.val : Fq)
  helper_inj a b e := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    have ha := a.2; have hb := b.2
    by_cases c : a.val + 1 = q <;> by_cases d : b.val + 1 = q <;> ext <;> unfold q at * <;> omega
  lane_inj a b e := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (neg_injective e)
    have ha := a.2; have hb := b.2
    ext; unfold q at *; omega
  apart a s e := by
    have : ((a.val + 1 + s.val : ℕ) : Fq) = 0 := by rw [Nat.cast_add, e, neg_add_cancel]
    have := (ZMod.natCast_eq_zero_iff _ _).1 this
    have ha := a.2; have hb := s.2
    have := Nat.le_of_dvd (by omega) this
    omega
end Refine.GyreHelped
