import Rime.Proof.Lemmas.Sampler.SDefs

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Cert
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

def SumsOK (m : List ℕ) (S Mx : List ℕ) : Prop :=
  ∀ n ≤ NN,
    (PowerSeries.coeff n (rhoS m) ^ 2 + ∑ l ∈ Finset.range m.length, lev2 m l n) * 2 ^ 64 ≤ (S.getD n 0 : ℝ) ∧
    (|PowerSeries.coeff n (rhoS m)| + ∑ l ∈ Finset.range m.length, levS m l n) * 2 ^ 64 ≤ (Mx.getD n 0 : ℝ)

end Rime.Lemmas.Sampler.S.Cert
