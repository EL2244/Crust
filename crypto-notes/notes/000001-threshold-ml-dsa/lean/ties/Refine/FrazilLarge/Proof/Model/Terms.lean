import Refine.FrazilLarge.Proof.Model.Weights
import LargeTables.Proof.Signer.Verdict.Constants
/-! # The two integers, the index of the verdict bit and the terms in K -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Refine.LargeEngine.Proof Classical Finset
open frazil_large.profile (Profile)
open large_engine.base (Ring)
open Common (Vec)
open _root_.LargeTables (gain lead index Long)
open _root_.LargeTables.Wire (Rings Mine keepers share weighted cellOf)


theorem firstCell_eq (D : Long) : (firstCell D.val : ℤ) = index D % 128 := by
  have e : index D = -(-((D.val + lead : ℕ) : ℤ) / ((2 ^ 57 : ℕ) : ℤ)) := by
    rw [index, ← Rat.ceil_natCast_div_natCast]; norm_num
  rw [e, LargeTables.Signer.constants.2, firstCell, upTo]
  omega
theorem numbers : Numbers := by
  refine ⟨?_, ?_, firstCell_eq, fun π v i => ?_⟩
  · rw [LargeTables.Signer.constants.1]; unfold profile.FACTOR; rfl
  · rw [LargeTables.Signer.constants.2]; unfold profile.LEVEL; rfl
  · rw [cellOf, ← firstCell_eq, Int.toNat_natCast]
    exact Nat.mod_mod _ _

theorem blind_eq {π : LargeTables.Profile} {R : Rings π} (m : LargeTables.Wire.AttemptPoints R) (φ : R.K →+* K)
    {O : Finset π.Party} {l : π.Party} (h : l ∈ O) : φ (m.blindOf O l) =
      if h : (listed O).idxOf l.val < π.T then φ (m.blind ⟨_, h⟩) else 0 := by
  rw [LargeTables.Wire.AttemptPoints.blindOf, ← rank_listed h]
  split
  · rename_i c
    rw [sum_eq_single_of_mem ⟨_, c⟩ (by simp) fun b hb ne => absurd (Fin.ext (mem_filter.1 hb).2) ne]
  · rename_i c
    refine (congrArg φ (sum_eq_zero fun b hb => ?_)).trans (map_zero φ)
    exact absurd ((mem_filter.1 hb).2 ▸ b.2) c
theorem terms : Terms := by
  intro p π R ρ hp h m j A y L blind
  refine ⟨fun l O _ => ?_, fun v O _ l hl => ⟨fun κ hκ => ?_, fun i => ⟨?_, ?_⟩⟩⟩
  · simp only [Mine.term, map_mul, weight_K hp h, L, mul_comm]
  · simp only [Mine.term, map_mul, map_sub, weight_K hp h, blind_eq _ ρ.k hl, Option.mem_def.1 hκ, Option.map_some, Option.getD_some,
      CharTwo.sub_eq_add, L, blind]
    ring
  · simp only [Mine.term, map_mul, map_sub, map_one, weight_K hp h, blind_eq _ ρ.k hl, CharTwo.sub_eq_add, L, blind]
    ring
  · simp only [Mine.term, map_mul, weight_K hp h, blind_eq _ ρ.k hl, L, blind]
    ring

end Refine.FrazilLarge.Model
