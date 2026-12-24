import Graupel.Proof.LastMessage.SignFirst
import Graupel.Proof.LastMessage.SignPlan
import Graupel.Proof.TwoSignCoreFlag
open Common.Hop Graupel.Proof.Hops Graupel.Proof.Signer
/-! # Graupel: the rejection test, for a last step that reads no list -/
noncomputable section
namespace Graupel.Proof.Two.Sign.Blind
export Graupel.Proof.Sign.Blind (worth worth_le)
end Graupel.Proof.Two.Sign.Blind
namespace Graupel.Proof.Two.Sign.Blind
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel (Key)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add avg_bind')
open Graupel.Lock (Stage)
open scoped ENNReal
attribute [local irreducible] least offsetPoint firstGood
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
end Graupel.Proof.Two.Sign.Blind
namespace Graupel.Proof.Two.Sign.Blind
export Graupel.Proof.Sign.Blind (environment fired_real worth)
end Graupel.Proof.Two.Sign.Blind
namespace Graupel.Proof.Two.Sign.Blind
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add)
open scoped ENNReal
attribute [local irreducible] least offsetPoint firstGood
variable (C : Caps) (E : Engine) (k : Holder)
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
end Graupel.Proof.Two.Sign.Blind
namespace Graupel.Proof.Two.Sign.Blind
export Graupel.Proof.Sign.Blind (environment fired fired_le flags_fired plain_eq)
end Graupel.Proof.Two.Sign.Blind
namespace Graupel.Proof.Two.Sign.Blind
open Classical Function Common Graupel.Proof.Hops.Tool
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
end Graupel.Proof.Two.Sign.Blind
