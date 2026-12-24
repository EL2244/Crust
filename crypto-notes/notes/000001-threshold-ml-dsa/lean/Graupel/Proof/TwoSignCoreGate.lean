import Common.Hops.Proof.RenyiBase
import Graupel.Proof.SignCoreGate
import Graupel.Proof.TwoSignCoreEarly
open Common.Hop
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Holder Inner avg_le_one environment fired_real lift_bound worth)
export Graupel (testedKey firstGood roundedGamma)
end Graupel.Proof.Two.Sign
noncomputable section
namespace Graupel.Proof.Two.Sign
open Classical Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine) (k : Holder)

theorem holders_mem {k : Holder} (h : k ∈ (holders E).support) : k.s ∈ testedKey.support ∧ k.γ ∈ (roundedGamma (E.centre k.s)).support := by
  simp only [holders, holder, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨_, -, s, hs, γ, hγ, D, -, rfl⟩ := h
  exact ⟨hs, hγ⟩
theorem worth_top (m B) : avg (holders E) (worth C E m B) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one fun _ => PMF.coe_le_one _ _)
theorem hop14 : Hop14 := fun C E L P B => by
  obtain ⟨cg, es, -⟩ := P.signs
  rw [tried_eq, tried_eq, lift_bound (worth_top C E _ B) (worth_top C E _ B) cg es (by norm_num)]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right (Moment.jensen _ _ (by norm_num) (by norm_num)) _) _)
  rw [← avg_mul, ← avg_const (holders E) (.ofReal L.est), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  have := P.theoremG _ (holders_mem E hk).1 _ (holders_mem E hk).2 fun _ => environment C k (B k.given)
  rw [fired_real, fired_real] at this
  exact (lift_bound (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) cg es (by norm_num)).1 this
end Graupel.Proof.Two.Sign
