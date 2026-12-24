import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Shared.Games Common
variable {G : Setting}
theorem quorum (h : G.t ≤ G.n) : Nonempty (SignerSet G) :=
  let ⟨S, _, e⟩ := exists_subset_card_eq (s := (univ : Finset (Party G))) (n := G.t) (by simpa); ⟨⟨S, e⟩⟩
end Rime.Estimates.Whole
