import Common.OracleGames.Proof.Chains
import Rime.Mldsa87.Masked.Proof.Sessions.PlanSpec
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share
open Shared.Games Common
theorem chance_nonneg {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (A : I → Prog Q R α) : 0 ≤ Γ.chance A :=
  ENNReal.toReal_nonneg
theorem join (h1 : Splits) (h2 : Clashes) (h3 : Draws) (h4 : Seals) (h5 : Redraws) (h6 : Parts) (h7 : Factors) (h8 : Evens)
    (h9 : Flats) (h10 : Boxes) : Sessions := by
  intro ρ W C' weak B t c v N hv hN a ha
  have s1 := h1 ρ W C' weak B t c
  have s2 := h2 ρ W C' weak B t c v N hv hN
  have s3 := h3 ρ W C' weak B t c
  obtain ⟨p, p0, s4, near⟩ := h4 ρ W C' weak B t c v N hv hN
  have s5 := h5 ρ W C' weak B t c
  have s6 := h6 ρ W C' weak B t c v N hv hN
  have s7 := h7 ρ W C' weak B t c v N hv hN
  have s8 := h8 ρ W C' weak B t c a ha
  have s9 := (h9 ρ W C' weak B t c).trans (h10 ρ W C' weak B t c)
  have e0 : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have m0 : 0 ≤ maskMoment a ^ (drawn ρ W / a) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have s10 := s8.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (chance_nonneg _ _) s9 e0) m0)
  simp only [terms]
  set x := v.hideX 1 (mine ρ N) (W.qC / 2 ^ 384)
  set e := v.hideE 1 (mine ρ N) (W.qC / 2 ^ 384)
  set y := maskMoment a ^ (drawn ρ W / a) * (triesMasked ρ W C' weak).chance ((toSums C').run B) ^ (1 - 1 / a)
  have le : (stored C' false late weak false).chance B + e ≤
      y + v.factor 1 (mine ρ N) (2 ^ 512) + v.collide 1 (mine ρ N) (1 / 2 ^ 512) + e := by linarith
  have r := chains.2.2.2 p _ x 0 p0 (chains.2.2.1 p _ (y + v.factor 1 (mine ρ N) (2 ^ 512) + v.collide 1 (mine ρ N) (1 / 2 ^ 512) + e)
    x x e 0 (by linarith) le_rfl near)
  rw [add_zero] at r
  linarith
end Rime.Mldsa87.MaskedForm.Share
