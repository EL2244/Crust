import Gyre.Async.Proof.Keys.Field
/-! # A field that holds both degrees

This module builds the field `K48` with q^48 elements. Since 12 and 16 both divide 48, this field holds a subfield of
degree 12 and a subfield of degree 16 over `Fq`. The module also gives a power basis of each such subfield. With
these, the last premise of `Setup.Ok` can be met. -/
open Common
noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Polynomial Classical
variable {L : Type} [Field L] [Algebra Fq L] {e : ℕ}

theorem mem_field {x : L} : x ∈ field L e ↔ x ^ q ^ e = x := by
  show x ∈ AlgHom.equalizer _ _ ↔ _
  rw [AlgHom.mem_equalizer, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  rfl
theorem finrank_field [Finite L] (he : e ≠ 0) (h : e ∣ Module.finrank Fq L) : Module.finrank Fq (field L e) = e := by
  have : _root_.Fact (Nat.Prime q) := ⟨by norm_num⟩
  have := Fintype.ofFinite L
  have := Fintype.ofFinite (GaloisField q e)
  have hq : 1 < q := by norm_num
  have hc : Fintype.card (field L e) = q ^ Module.finrank Fq (field L e) := by
    rw [Module.card_eq_pow_finrank (K := Fq), ZMod.card]
  have hG : Fintype.card (GaloisField q e) = q ^ e := by rw [← Nat.card_eq_fintype_card, GaloisField.card q e he]
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := Fq) (K := GaloisField q e) (L := L)
    (by rwa [GaloisField.finrank q he])
  have lo : q ^ e ≤ Fintype.card (field L e) := hG ▸ Fintype.card_le_of_injective
    (fun x => ⟨f x, mem_field.2 (by rw [← map_pow, ← hG, FiniteField.pow_card])⟩)
    fun x y hxy => f.injective (congrArg Subtype.val hxy)
  have h1 : 1 < q ^ e := Nat.one_lt_pow he hq
  have hi : Fintype.card (field L e) ≤ q ^ e := by
    rw [← FiniteField.X_pow_card_sub_X_natDegree_eq L h1, ← Finset.card_univ]
    refine le_trans (Finset.card_le_card_of_injOn Subtype.val (fun x _ => ?_) Subtype.val_injective.injOn)
      ((Multiset.toFinset_card_le _).trans (card_roots' _))
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero L h1), IsRoot,
      eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact mem_field.1 x.2
  exact Nat.pow_right_injective hq (hc.symm.trans (le_antisymm hi lo))
instance : _root_.Fact (Nat.Prime q) := ⟨by norm_num⟩
/-- The Galois field with q^48 elements. -/
abbrev K48 := GaloisField q 48
/-- This gives a power basis over `Fq` of the field `field K48 e`. It exists because every finite field extension is
separable. -/
def basesOf48 (e : ℕ) : PowerBasis Fq (field K48 e) := Field.powerBasisOfFiniteOfSeparable Fq _
theorem basesOf48_dim : (basesOf48 12).dim = 12 ∧ (basesOf48 16).dim = 16 := by
  have h : Module.finrank Fq K48 = 48 := GaloisField.finrank q (by norm_num)
  constructor <;> rw [← PowerBasis.finrank] <;> exact finrank_field (by norm_num) (by rw [h]; norm_num)
theorem dims_of48 (p : Setup K48) (h : p.X = basesOf48) : p.Dims := fun r => by
  rcases degree_cases r with e | e <;> rw [h, e]
  exacts [basesOf48_dim.1, basesOf48_dim.2]
end Gyre.Async.Game
