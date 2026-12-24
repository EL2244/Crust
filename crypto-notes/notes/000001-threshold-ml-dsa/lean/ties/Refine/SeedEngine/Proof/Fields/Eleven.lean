import Refine.SeedEngine.Proof.Fields.Basis
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
/-! # F is a field -/
noncomputable section
namespace Refine.SeedEngine.Proof.Rings
open Finset Polynomial

instance _root_.Refine.SeedEngine.Proof.primeQ : Fact (Nat.Prime q) := ⟨by norm_num⟩

theorem monic_F : (X ^ 11 - C 2 : Fq[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
theorem degree_F : (X ^ 11 - C 2 : Fq[X]).natDegree = 11 := natDegree_X_pow_sub_C
theorem card_F : Nat.card F = q ^ 11 := by rw [card_adjoin monic_F, degree_F, Nat.card_zmod]

/-- 2 is no eleventh power modulo q, since 2 ^ ((q - 1) / 11) is not 1. -/
theorem two_no_power (b : Fq) : b ^ 11 ≠ 2 := by
  intro e
  have two : ((2 : ℕ) : Fq) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; decide
  have hb : b ≠ 0 := by rintro rfl; exact two (by simpa using e.symm)
  have h1 := ZMod.pow_card_sub_one_eq_one hb
  have h2 : ((powMod q 2 761856 : ℕ) : Fq) = ((1 : ℕ) : Fq) := by
    rw [cast_powMod, Nat.cast_ofNat, ← e, ← pow_mul, Nat.cast_one]; exact h1
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  revert h2
  decide +kernel

theorem irreducible_F : Irreducible (X ^ 11 - C 2 : Fq[X]) := X_pow_sub_C_irreducible_of_prime (by norm_num) two_no_power

theorem _root_.Refine.SeedEngine.Proof.isField_F : IsField F :=
  haveI := Fact.mk irreducible_F
  Field.toIsField (AdjoinRoot (X ^ 11 - C 2 : Fq[X]))

theorem _root_.Refine.SeedEngine.Proof.genF_pow : genF ^ 11 = 2 := by
  have root := AdjoinRoot.eval₂_root (X ^ 11 - C 2 : Fq[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at root
  exact root.trans (map_ofNat _ 2)

theorem fOf_eq (l : List ℕ) : fOf l = ∑ i ∈ range l.length, (l.getD i 0 : F) * genF ^ i := by
  rw [fOf, List.mapIdx_eq_ofFn, List.sum_ofFn, Finset.sum_range]
  exact sum_congr rfl fun i _ => by simp

theorem cast_q_inj {a b : ℕ} (ha : a < q) (hb : b < q) (e : (a : Fq) = b) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e

theorem _root_.Refine.SeedEngine.Proof.fOf_inj {a b : List ℕ} (ha : a.length = 11) (hb : b.length = 11) (ra : ∀ x ∈ a, x < q) (rb : ∀ x ∈ b, x < q)
    (h : fOf a = fOf b) : a = b := by
  have z := coeffs_zero monic_F degree_F (fun i => (a.getD i 0 : Fq) - b.getD i 0) (by
    rw [fOf_eq, fOf_eq, ha, hb, ← sub_eq_zero, ← sum_sub_distrib] at h
    rw [← h]
    exact sum_congr rfl fun i _ => by rw [map_sub, map_natCast, map_natCast, sub_mul]; rfl)
  refine List.ext_getElem (ha.trans hb.symm) fun i h1 h2 => ?_
  have e := sub_eq_zero.1 (z i (ha ▸ h1))
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e
  exact cast_q_inj (ra _ (List.getElem_mem h1)) (rb _ (List.getElem_mem h2)) e

theorem isUnit_sub_q {a b : ℕ} (ha : a < q) (hb : b < q) (h : a ≠ b) : IsUnit ((a : Fq) - b) :=
  (sub_ne_zero.2 fun e => h (cast_q_inj ha hb e)).isUnit

end Refine.SeedEngine.Proof.Rings
