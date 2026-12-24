import Stateless.Proof.Cover
import Stateless.Proof.Fiber
import Stateless.Proof.Masks
import Stateless.Proof.Rare
import Stateless.Proof.Fit.Backward
/-! # One attempt of the four-party signer meets the generic core

The four properties of `Wrapped`, for the attempt of the stateless four-party signer: the masks are read only through
`A m - m'` (`masks`), a uniform `A m - m'` gives a uniform view (`uniform`, from coverage), an accepted outcome has `κ` times the
chance that a stock pass signs and Fit rebuilds it (`fits`, from coverage and the count), and a uniform view rarely passes
(`rare`). The early part alone already hides the nonce (`hides`). -/
noncomputable section
namespace Stateless

/-- **The early part hides the nonce** (Lemma 4). -/
theorem hides : Hides := hides_of hidden_eq_w

/-- **Uniform**: on a uniform `A m - m'` the view is uniform (Lemma 4). -/
theorem uniform : prep.Uniform := uniform_of hidden_eq_w hidden_eq_nonce card_gFiber

/-- **Backward**: a stock pass that signs and fits comes from one accepted draw. -/
theorem backward : Backward := backward_of cover_back_nonce

/-- **Fit**: an accepted outcome has `κ` times the chance that a stock pass signs and Fit rebuilds it (Lemma 3). -/
theorem fits : prep.Fit := fit_of backward card_gFiber

/-- **One distribution and a uniform view** (Lemmas 3 and 4): the attempt meets the four properties of the generic core. -/
theorem meetsCore : MeetsCore := ⟨masks, uniform, fits, rare⟩
end Stateless
