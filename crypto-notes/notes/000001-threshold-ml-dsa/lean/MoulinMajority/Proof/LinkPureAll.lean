import MoulinMajority.Proof.LinkPureFresh
import MoulinMajority.Proof.LinkPureLog
namespace MoulinMajority.Linking.Keep
theorem readsFun : ReadsFun := fun _ _ _ _ _ _ F ne _ _ _ => Pure.reads_fun F ne
theorem chainInj : ChainInj := fun _ _ _ _ _ _ F ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Pure.chain_inj F ne
theorem freshly : Freshly := fun _ _ _ _ _ ok F ne _ _ => Pure.freshly ok F ne
theorem logs : Logs := fun _ _ _ _ _ ok F ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Pure.logs ok F ne
theorem unnamed : Unnamed := fun _ _ _ _ _ ok F ne _ _ => Pure.unnamed ok F ne
theorem openCalm : OpenCalm := fun _ _ _ _ _ ok F ne _ => Pure.open_calm ok F ne
theorem pairCalm : PairCalm := fun _ _ _ _ _ ok F ne _ mo _ h hj _ _ _ c l _ _ => Pure.pair_calm ok F ne mo h hj c l
theorem inherited : Inherited := fun _ _ _ _ _ _ F ne _ o i _ => Pure.inherited F ne o i
theorem named' : Named' := fun _ _ _ _ _ _ F ne _ h x' m e =>
  let u := Pure.rec_same F ne h (F.recs x' m).1 e; ⟨u.1, u.2.1⟩
end MoulinMajority.Linking.Keep
