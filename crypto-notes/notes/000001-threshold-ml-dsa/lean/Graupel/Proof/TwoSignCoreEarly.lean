import Common.OracleGames.Proof.ReprogramWhole
import Graupel.Proof.SignCoreEarly
import Graupel.Proof.TwoSignPlan
open Common.Hop
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Holder Inner Smooth avg_le_one chance_mean eSmooth phi phi_nonneg rough smooth_few worth worth_le)
export Graupel (SlotField testedKey firstGood roundedGamma)
end Graupel.Proof.Two.Sign
noncomputable section
namespace Graupel.Proof.Two.Sign
open Classical Function Graupel.Proof.Games Common
open Graupel (Key)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add avg_bind')
open Graupel.Lock (Stage)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood

theorem avg_holders (E : Engine) (F : Holder → ℝ≥0∞) : avg (holders E) F = avg (unif Key) fun rho => avg (unif Mat) fun A =>
    avg testedKey fun s => avg (roundedGamma (E.centre s)) fun γ => avg Lock.secrets fun D =>
      F ⟨⟨rho, A, high (image A s)⟩, image A s, s, γ, D⟩ := by
  rw [holders, Reprogram.unif_prod]; simp only [holder, avg_bind', Hops.Core.avg_map]

variable (C : Caps) (E : Engine)
theorem tried_eq (m B) : (tried C E m).chance B = (avg (holders E) (worth C E m B)).toReal := by
  rw [tried, chance_mean]; simp only [decide_true, Bool.and_true, id_map']; rfl
theorem hop13 : Hop13 := fun C E B => by
  have one (m k) : worth C E m B k ≤ 1 := PMF.coe_le_one _ _
  have top (m) : avg (holders E) (worth C E m B) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one (one m))
  have pos : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have fin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := C.tries) (ENNReal.ofReal_ne_top (r := phi))) (top .early)
  rw [tried_eq, tried_eq, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_ofReal phi_nonneg, ← ENNReal.toReal_pow,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_
  have bad : avg (holders E) (fun k => rough k.pk.A) ≤ .ofReal eSmooth := by
    rw [avg_holders]; simp only [avg_const]
    refine le_of_eq_of_le ?_ smooth_few
    rw [chance, PMF.toOuterMeasure_apply]
    exact tsum_congr fun A => by by_cases s : Smooth A <;> simp [s, rough]
  refine le_trans ?_ (add_le_add_right bad _)
  rw [← avg_mul, ← avg_add, avg_holders, avg_holders]
  refine avg_le_avg fun rho _ => avg_le_avg fun A _ => avg_le_avg fun s _ => avg_le_avg fun γ _ => avg_le_avg fun D _ => ?_
  unfold rough; split_ifs with G
  exacts [(worth_le C E B _ rfl G).trans le_self_add, (one ..).trans le_add_self]
end Graupel.Proof.Two.Sign
