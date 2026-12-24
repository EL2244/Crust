import Rime.Proof.Lists.Spec
noncomputable section
namespace Rime.Lists
open Classical Function Shared.Games Common Rime.Open Rime.Sess

abbrev bothOra {ℓ : Line} : Tries.Call ℓ ⊕ Call (Digests ℓ) → Bool := Sum.elim Tries.Call.isOra Call.isOra
end Rime.Lists
