import LargeTables.Proof.Rings.Check
import Common.Basic

/-! # Residues modulo q, with the check field of degree 11 -/
noncomputable section
namespace LargeTables.Proof
open Finset Function Classical Module SeedEngine Common

theorem q_prime : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
attribute [local instance] q_prime
theorem isUnit_cast {a b : ℤ} (h : a ≠ b) (l : |a - b| < q) : IsUnit ((a : Fq) - b) := by
  rw [isUnit_iff_ne_zero, ← Int.cast_sub, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun d => h (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd d l))

variable {M κ : ℕ} (h : M + κ < q)
/-- Residues modulo q: one coordinate and one lane. Slot s is -s, and holder j is j + 1. -/
@[reducible] def residueRing : Ring (Fin M) (Fin κ) where
  N := q
  P := Fq
  pts := ⟨fun j => ((j.val + 1 : ℤ) : Fq), fun j l ne => isUnit_cast (by simpa [Fin.ext_iff] using ne) (by rw [abs_lt]; omega)⟩
  slots := ⟨fun s => ((-s.val : ℤ) : Fq), fun s j => isUnit_cast (by omega) (by rw [abs_lt]; omega),
    fun s t ne => isUnit_cast (by simpa [Fin.ext_iff] using ne) (by rw [abs_lt]; omega)⟩
  w := 1
  basis := Basis.singleton (Fin 1) Fq
  dual := Basis.singleton (Fin 1) Fq
  tr := LinearMap.id
  pairs t u := by simp [Subsingleton.elim t u]
  Lane := Unit
  inn := LinearMap.proj ()
  out := LinearMap.pi fun _ => LinearMap.id
  out_mul _ _ := rfl
  inn_one := rfl
theorem exists_residueCheck : ∃ c : Check (residueRing h), residues c.Λ = q ^ 11 ∧ c.p = q ∧ c.d = 11 ∧ c.ℓ = 11 := by
  have card : Nat.card Fq = q := Nat.card_zmod q
  obtain ⟨c, a, b⟩ := exists_check (residueRing h) (K := Fq) q (RingHom.id _) surjective_id (fun y e => (show y = 0 from e) ▸ dvd_zero _)
    ⟨1, by rw [pow_one]; exact ZMod.natCast_self q⟩ 11 (by rw [card]; norm_num [q])
  exact ⟨c, by rw [a, card], b⟩
/-- The same with the check field of q^11 elements. -/
@[reducible] def residueKind : Kind (Fin M) (Fin κ) := (exists_residueCheck h).choose.kind
theorem residueKind_spec : residues (residueKind h).Λ = q ^ 11 ∧ (residueKind h).p = q ∧ (residueKind h).d = 11 ∧ (residueKind h).ℓ = 11 :=
  (exists_residueCheck h).choose_spec
include h in
theorem exists_residues : ∃ k : Kind (Fin M) (Fin κ), k.N = q ∧ k.w = 1 ∧ Fintype.card k.Lane = 1 ∧ Fintype.card k.P = q ∧ residues k.Λ = q ^ 11 :=
  ⟨residueKind h, rfl, rfl, rfl, ZMod.card q, (residueKind_spec h).1⟩

end LargeTables.Proof
