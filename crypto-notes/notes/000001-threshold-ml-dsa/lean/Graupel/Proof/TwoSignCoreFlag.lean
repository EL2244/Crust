import Graupel.Proof.SignCoreFlag
import Graupel.Proof.TwoSignCoreGate
open Common.Hop Graupel.Proof.Hops
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps avg_comm avg_le_one bare environment fired fired_le flagging flags_fired keyed_le lift_bound plain_eq top_of)
export Graupel (testedKey keyTestRate)
end Graupel.Proof.Two.Sign
noncomputable section
namespace Graupel.Proof.Two.Sign
open Classical Function Common
open Graupel.Proof.Games
open Graupel (Key)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open scoped ENNReal
variable (C : Caps) (E : Engine)

theorem hop15 : Hop15 := fun C E L P B => by
  obtain ⟨-, -, eg, fr, -⟩ := P.signs
  have ps : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have lift {a b : ℝ≥0∞} {c : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : 0 ≤ c) :
      a.toReal ≤ L.eγ + c * b.toReal ↔ a ≤ .ofReal c * b + .ofReal L.eγ := by
    simpa only [Real.rpow_one, ENNReal.rpow_one, add_comm] using lift_bound ha hb hc eg zero_le_one
  rw [tried_eq, plain_eq, lift (worth_top C E _ B) (top_of fun _ => avg_le_one fun _ => avg_le_one fun _ =>
    avg_le_one fun _ => fired_le ..) (mul_nonneg fr ps), avg_holders, avg_comm, ← avg_mul,
    ← avg_const (unif Mat) (.ofReal L.eγ), ← avg_add]
  refine avg_le_avg fun A _ => ?_
  rw [Core.avg_map, avg_comm Stock.key, ← avg_mul, ← avg_const (unif Key) (.ofReal L.eγ), ← avg_add]
  refine avg_le_avg fun rho _ => ?_
  rw [ENNReal.ofReal_mul fr, mul_assoc]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right (avg_le_of_le keyed_le _) _) _)
  rw [← avg_mul, ← avg_const testedKey (.ofReal L.eγ), ← avg_add]
  refine avg_le_avg fun s _ => ?_
  have := P.gamma (E.centre s) fun _ => Prod.fst <$>
    (environment C (bare rho A (image A s)) (B (rho, A, image A s))).serve (flagging C E) ([], [])
  rw [flags_fired, flags_fired, lift (top_of fun _ => fired_le ..) (top_of fun _ => fired_le ..) fr, Core.avg_map] at this
  exact le_of_eq_of_le (congrArg _ (funext fun γ => avg_const Lock.secrets
    (fired C E (E.mock (E.rounding s γ)) (bare rho A (image A s)) (B (rho, A, image A s))))) this
end Graupel.Proof.Two.Sign
