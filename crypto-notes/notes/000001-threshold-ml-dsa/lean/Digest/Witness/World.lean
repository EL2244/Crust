import Digest.Proof.World
import Digest.Proof.Decode

/-! # Witness and control for the trapdoor of a planted table -/

namespace Digest.Witness

open Finset Matrix

/-- A planted table on 4,096 distinct addresses has a trapdoor. -/
theorem world_full (j : Fin 4096) : ∃ K T, (K, T) ∈ (world (Fin 4096)).support ∧
    IsTrapdoor (fun i => shift j T i) univ j K := by
  obtain ⟨⟨K, T⟩, h⟩ := (world (Fin 4096)).support_nonempty
  exact ⟨K, T, h, worldTrapdoor K T id univ j h (Set.injOn_id _) (mem_univ _) (by simp)⟩

/-- Control: two indices with one matrix, as at one address, have no trapdoor for one of them. -/
theorem same_address (K : Trapdoor) (G : KeyMatrix) : ¬ IsTrapdoor (fun _ : Bool => G) univ true K := by
  rintro ⟨-, -, -, hM⟩
  obtain ⟨E, hE, h1⟩ := hM true (mem_univ _)
  obtain ⟨E', hE', h2⟩ := hM false (mem_univ _)
  rw [h1, if_pos rfl, if_neg (by simp), add_zero, add_assoc, add_right_inj] at h2
  have h3 : ((E 0 0 0 + Λ : ℤ) : ZMod P) = (E' 0 0 0 : ℤ) := by
    have := congrArg (fun B : Matrix (Fin 2) (Fin 2) RP => B 0 0 0) h2
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, nsmul_eq_mul, Poly.add_apply,
      Poly.natCast_mul_apply, Poly.one_apply, if_pos rfl, mul_one] at this
    rw [Int.cast_add, Int.cast_natCast]
    exact this
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Λ_eq, P_eq] at h3
  have := hE 0 0 0; have := hE' 0 0 0
  omega

end Digest.Witness
