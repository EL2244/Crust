import Faest.Proof.SepFinal
/-! The separation for A2*. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx

theorem separationTree_of (h1 : BrkBreaksHiding) (h2 : BrkHarmless) (hN : ∀ C, Good C → ∀ a, Figure C a) :
    SeparationTree := forBrk_two h1 h2 fun _ C a hg _ _ h1 h2 qs h20 hq h64 L ε η η' n t hL hη hη' h => by
  obtain ⟨-, B, ⟨-, u, c, w, ro⟩, real, ideal⟩ := h1 qs h64
  obtain ⟨l, len, uses, bound⟩ := h _ (Ctx.brkLaw _ a) B u c w ro
  have fig := hN C hg a qs h64 h20 hq
  have prp := sum_le fun B' hB => ((h2 t η hη).1 B').1 (uses B' hB)
  have p0 := prpBrk_nonneg C a t
  have s1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans prp
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 len) p0)) hL
  have i0 : 0 ≤ (C.brkLaw a).mean fun E x => probROM ((B.inWorld E x).lift C.treeIdeal) :=
    expect_nonneg _ fun _ => expect_nonneg _ fun _ => by
      show 0 ≤ probROM _
      rw [probROM_eq]; exact wp_nonneg _ _ fun _ => ind_nonneg _
  have i1 := Rat.mul_le_mul_of_nonneg_right hη' i0
  have k : (0.62 : Rat) + 2 * (1 / 2 ^ 50) ≤ 0.63 := by decide +kernel
  simp only [Law.tree] at bound real ideal
  rw [Rat.mul_assoc]
  grind

end Faest.Sep
