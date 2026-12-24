import Ml87.Nilas.Proof.Collides
import Ml87.Nilas.Proof.Steps.Plan
-- A copy of `Nilas.Proof.Steps.Collides` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Two messages with one digest, for the events that test no vouch -/
noncomputable section
namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out}

theorem fixed_split_passes (g : (x : Point I.PK P.b) → x.Ans) (x) :
    fixed g ((fun e : Prop => decide e) <$> Steps.passesIf P I (honest P I) x) true ≤
      fixed g ((fun e : Prop => decide e) <$> Steps.passesIf P I (honestApart P I) x) true + fixed g (clash P I x) true := by
  by_cases d : eval g (apart P I x.1 x.2.1 x.2.2 (eval g (certVouch P I x.1 x.2.1)))
  · refine le_trans (le_of_eq ?_) le_self_add
    rw [fixed_map, fixed_map]
    congr 2
    unfold Steps.passesIf
    simp only [fixed_bind, fixed_eval g (noDraw_certVouch _ _), PMF.pure_bind, honest, honestApart,
      fixed_eval g (noDraw_apart _ _ _ _), fixed_pure, d, true_and]
  · refine le_trans (PMF.coe_le_one ..) (le_add_left (le_of_eq ?_))
    rw [fixed_eval g (noDraw_clash x), PMF.pure_apply, if_pos]
    simp only [clash, eval_bind, eval_pure, d, not_false_eq_true, decide_true]
theorem _root_.Nilas.Steps.collides : Steps.Collides := by
  intro P I n qS U w qI 𝒜 v giv hv
  refine le_trans ?_ (add_le_add le_rfl (clash_le (n := n) giv hv.1))
  have e : (clashGame P I n).chance 𝒜 = (lazy Point.law (run P I n 𝒜 >>= clash P I) (fun _ => none) true).toReal := by
    rw [run_play]; exact chance_on ..
  have r (p : Code I.PK P.b Prop) :
      (real P I).prob p = (lazy Point.law ((fun e : Prop => decide e) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_decide]; exact congrArg (fun t => (lazy Point.law t (fun _ => none) True).toReal) (via_self p)
  rw [e, r, r, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  simpa using lazy_le Point.law _ _ (run P I n 𝒜 >>= clash P I) 1 0 fun g => by
    simp only [fixed_bind, bind_true, one_mul, add_zero]
    rw [avg_eq_mean, avg_eq_mean, avg_eq_mean, ← mean_add]
    exact mean_mono _ fun x _ => fixed_split_passes g x
end Nilas.Plan
