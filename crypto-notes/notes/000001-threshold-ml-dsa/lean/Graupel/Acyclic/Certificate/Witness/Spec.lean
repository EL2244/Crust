import Graupel.Acyclic.Certificate.Statement.Keys
/-! # Graupel with no key cycle: the bounds on keys can be met, and they can fail -/
noncomputable section
namespace Graupel.Acyclic.Certificate
open Classical Finset Common
open Graupel.Proof.Noise (Emb odd Kept ex)

/-- Some draw of the dealer lies within all bounds, with 39 keys that are not 0. -/
def Met : Prop := ∃ κ ∈ keyGenDist.support, Drawn κ ∧ ∀ j, κ.sk.1 j ≠ 0
/-- Control: some key that the dealer may draw leaves all three bounds, so no bound holds for every draw. -/
def Left : Prop := ∃ v ∈ (partsOf sparseTernary).support, (∃ σ : Emb, smax < ‖σ (RingSk.element v)‖) ∧
  (∃ σ : Emb, ex < ∑ τ : Emb with odd τ = odd σ, ‖τ (RingSk.element v)‖ ^ 2) ∧
  etot < ∑ σ : Emb with Kept σ, ‖σ (RingSk.element v)‖ ^ 2
end Graupel.Acyclic.Certificate
