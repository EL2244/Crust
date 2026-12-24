import Common.OracleGames.Proof.ReprogramWhole
import Graupel.Proof.Gauss.Core.Dom
import Graupel.Proof.SignSetStop
import Graupel.Proof.TwoSignPlan
open Common.Hop
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps chance_mean code eApart eSmooth)
export Graupel (SlotField)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.SetAt
export Graupel.Proof.Sign.SetAt (chance_avg good_few lazy_stop worth worth_le)
end Graupel.Proof.Two.Sign.SetAt
noncomputable section
namespace Graupel.Proof.Two.Sign.SetAt
open Classical Function Graupel.Proof.Games Common
open Common (Game)
open Graupel (chance)
open Graupel.Proof.Hops.Core (avg_add avg_bind')
open scoped ENNReal
variable (C : Caps) (E : Engine)

theorem avg_holders (F : Mat → ℝ≥0∞) : avg (holders E) (fun k => F k.pk.A) = avg (unif Mat) F := by
  have one (rho A) : avg (holder E rho A) (fun k => F k.pk.A) = F A := by
    simp only [holder, avg_bind', avg_map, comp_def, avg_const]
  rw [holders, Reprogram.unif_prod]
  simp only [avg_bind', one, avg_const]
theorem tried_mean (m ok B) :
    (tried C E m ok).chance B = (avg (holders E) fun k => if ok k.pk.A then worth C E m B k else 0).toReal := by
  rw [tried, chance_mean]
  refine congrArg _ (congrArg _ (funext fun k => ?_))
  refine (congrArg (lazy Sign.Inner.dist · (fun _ => none) true) (_root_.map_bind (· && decide (ok k.pk.A))
    (Prog.serve _ (B k.given) _) fun r => (code C E m k).forges k.pk r.1 r.2).symm).trans ((lazy_stop ..).trans ?_)
  simp only [decide_eq_true_eq]; rfl
theorem mean_ne_top (m B) (ok : Mat → Prop) : (avg (holders E) fun k => if ok k.pk.A then worth C E m B k else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun k _ => ?_).trans (avg_const _ 1).le)
  split_ifs; exacts [worth_le .., zero_le]
theorem tried_drop (m ok B) : (tried C E m ok).chance B ≤ (tried C E m).chance B := by
  rw [tried_mean, tried_mean]
  refine ENNReal.toReal_mono (mean_ne_top C E m B fun _ => True) (avg_le_avg fun k _ => ?_)
  rw [if_pos trivial]; split_ifs; exacts [le_rfl, zero_le]
theorem tried_add (m B) {ok : Mat → Prop} {e : ℝ} (pos : 0 ≤ e) (few : chance (unif Mat) (¬ ok ·) ≤ .ofReal e) :
    (tried C E m).chance B ≤ (tried C E m ok).chance B + e := by
  rw [tried_mean, tried_mean, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_add (mean_ne_top C E m B ok) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_ne_top C E m B ok, ENNReal.ofReal_ne_top⟩) ?_
  refine le_trans ?_ (add_le_add le_rfl few)
  rw [chance_avg, ← avg_holders E, ← avg_add]
  refine avg_le_avg fun k _ => ?_
  by_cases h : ok k.pk.A
  · simp only [h, if_true]; exact le_self_add
  · simp only [h, if_true, if_false, not_false_eq_true, zero_add]; exact worth_le ..
theorem hop7 : Hop7 := fun C E B =>
  tried_add C E .real B (by unfold eSmooth eApart; positivity) good_few

end Graupel.Proof.Two.Sign.SetAt
