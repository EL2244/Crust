import Sylvanite.Proof.Impl.GamesDefs
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Math.Nizk.Prob
import Sylvanite.Proof.Math.Nizk.RomSoundPot
import Sylvanite.Proof.Math.Sampler.Uniform
/-!
Agreement with the code under SHAKE256 alone does not tie a game program to the code. Any program
has a twin that mentions no Keccak, behaves the same under SHAKE256, and is almost never won
against a random oracle. Agreement under every oracle, which `Games` states, rules the twin out.
-/
open ENNReal
namespace Sylvanite.Witness
open Bridge Impl.Rust

/-- The first 136 bytes of SHAKE256 of the empty string, written out. -/
def emptyBlock : Block := ![1408967024370891078#64, 2660288676776327971#64, 9375289784279420223#64, 3420155637137870005#64, 68328982030081495#64, 17767462936550376907#64, 9706552727850222332#64, 13746313944957331776#64, 6285249846908952084#64, 16382605403949050985#64, 8904622027833477084#64, 5992187373461210351#64, 13227060313046097460#64, 1175488182848616386#64, 16506064000904152792#64, 9714007992783491733#64, 15933519556721693171#64]

theorem shake_empty : Hash.shakeBlock [] = emptyBlock := by rw [Hash.shakeBlock_lanes]; decide +kernel

/-- Runs `G` only if the oracle answers the empty string with `emptyBlock`. -/
def twin (G : Comp Bytes (RB Bytes Block) Bool) : Comp Bytes (RB Bytes Block) Bool :=
  .query [] fun a => if a = emptyBlock then G else .pure false

theorem twin_shake (G) : letI := Hashing.shake; underHash (twin G) = underHash G := by
  simp only [underHash, hashFn, twin, Comp.eval, shake_empty, if_true]

/-- Under an oracle that answers the empty string otherwise, the twin is never won. -/
theorem twin_other (G) (O) (h : O [] ≠ emptyBlock) :
    letI := Hashing.oracle O; underHash (twin G) = PMF.pure (some false) := by
  simp only [underHash, hashFn, twin, Comp.eval, h, if_false, PMF.pure_map]

theorem twin_rom (G) : inRom (twin G) true ≤ (2 ^ 1088)⁻¹ := by
  have hc : (Fintype.card Block : ℝ≥0∞) = 2 ^ 1088 := by
    have : Fintype.card Word = 2 ^ 64 := by
      rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
    rw [Fintype.card_fun, this, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Pr_eq_apply, inRom, Privacy.Pr_map, twin, Comp.run,
    show ro (unif (RB Bytes Block)) [] [] = (Nizk.U Block).map fun r => (r, [⟨[], r⟩]) from rfl,
    PMF.bind_map, ← hc, ← Nizk.Pr_U_eq emptyBlock, Privacy.Pr_bind, Nizk.Pr_eq_Ex]
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl ?_
  by_cases h : a = emptyBlock
  · simpa [h] using Privacy.Pr_le_one _ _
  · simp [h]

end Sylvanite.Witness
