import Potluck.Static.Rules
import Potluck.Static.Key
import Potluck.Static.Outer
import Potluck.Static.Inner
import Faest.Proof.CSConv
import Faest.Proof.GFIrred
/-! The theorems of `Spec/StaticStatement.lean`. (`rulesGiveSingleUse` is in `Votes.lean`.) -/
namespace Faest.Static

theorem unforgeable : Unforgeable := by
  intro s T b n t f records hn G E hc hs A q hA H F strong
  have hF : ∀ s : ParamSet, GF.IsField s.params.lam := fun s => by
    cases s <;> first | exact isField128 | exact isField192 | exact isField256
  haveI : GF.IsField G.C.P.lam := hF s
  exact Glue.game_le E H (keyHop E hc hn) (outerHop E hc hn hs) (innerHop E s.paramsOK) hA F strong

theorem resources : Resources := fun _ _ _ _ _ _ _ _ E _ _ _ _ hA =>
  ⟨Cnt.reduction_bounded E hA, Cnt.finder_bounded E hA, Cnt.experiment_bounded E hA⟩

theorem rulesSuffice : RulesSuffice := fun _ E hc H F => Rules.forges_le E H F hc

end Faest.Static
