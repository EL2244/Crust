import Refine.Glaze.Proof.Joined
import Refine.Glaze.Proof.Rotation
/-! # Statements at the numbers of a row -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

theorem atRow_with [Ext] {g A L K Z F} (m : Formed g A L) : AtRow g (ownWith g A L K Z F) := by
  unfold AtRow
  intro S h
  obtain ⟨-, z⟩ := m.sized
  obtain ⟨-, -, ends, unit⟩ := rowsHold
  have hb : 0 ≤ (setting g).b ∧ (setting g).b < 2 ^ 16 := ⟨z.scaled.1.1, z.scaled.1.2.1⟩
  have hm : 1 ≤ (setting g).m0 ∧ (setting g).m0 ≤ 12 := z.scaled.2
  refine ⟨Argument.tight _ _ _ _ (le_trans (by norm_num) z.scale.1) le_rfl ?_, ?_⟩
  · have := z.half
    rw [show ((setting g).b : ℝ) = g.derived.b.val from rfl, show (h : ℝ) = g.derived.half_b2_units.val from rfl]
    exact this.trans unit
  intro p t j b k c content sent links block values hc hv st e
  simp only [Pool.statement, ownWith, own, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at e
  obtain ⟨rot, ⟨r, er, rfl⟩, rfl⟩ := e
  split at er
  swap; · cases er
  rename_i h64
  have hr := expand_range h64 er
  have cast (x : ℤ) (h0 : 0 ≤ x) : ((x.toNat : ℕ) : ℝ) = x := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg h0)
  have len := matrix_length cshake r
  generalize em : Rotation.matrix cshake r = M at len
  refine ⟨⟨hv, len, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), fun x hx => ?_, by dsimp only; omega,
    by dsimp only; omega⟩, stretches cshake r _ hr em.symm fun x hx => (ends x hx).trans_lt (by norm_num), rfl, ?_, ?_,
    fun x hx => ends x (List.mem_append_right _ hx)⟩
  · have := abs_lt.1 (hc x (by simpa using hx)); omega
  · dsimp only; rw [cast _ (by omega)]; exact z.scale.2.2
  · dsimp only; rw [cast _ hb.1]
theorem atRows : AtRows := fun _ _ _ _ _ m => own_none .. ▸ atRow_with m.formed

end Refine.Glaze
