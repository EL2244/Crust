import Ml87.Glaze.Moulin.Engine.Rules
-- For ML-DSA-65 these facts are lemmas in `Moulin.Proof.Engine.EndCountBuilt` and `BaseSampler`.
/-! # The table samplers as programs

The engine's parties draw their Gaussian values from the distributions `Dist.pmf false`, which are defined by `table` and `Dist.built` in `Moulin/Engine/Ring`, a second writing of the
samplers as programs. The games of the bounds on forgery sample such a distribution in one step (`Moulin/Engine/Reductions`). Only `around` in `Moulin/Engine/Network` runs the programs.

A party (`Moulin/Engine/Party`) asks for `small` and for the ten sums of `chains` alone. This list is read from that file, and the claim does not check it against the program. A party never asks
for `Dist.around`, which has no table sampler: its program returns 0. The second clause also covers sums outside the range of `Laws`, for which no bound is claimed.

*Left out:* the uniform and interval draws of a party, which are exact coins, the streams that give the bytes, the joint distribution of a value with its bytes or its summands, timing, and a
tie to the code. -/
namespace Moulin.Engine
open Moulin.Sampler

/-- The pairs `(i, last)` of the wide values that a party draws. -/
def chains : List (ℕ × ℕ) := [(3, 0), (5, 5778), (6, 0), (13, 0), (13, 28143753123), (15, 881438214802), (16, 9062201101803), (21, 182778553957199204), (45, 0), (51, 0)]
/-- **On fresh uniform bytes, these programs have the distributions of `Statement/Sampler`.** The flag `false` names the table sampler. `Dist.pmf` fixes the hash to 0, and the samplers never call it.
As programs of the engine they have the same distributions under each hash, and the ten sums lie in the range that `Laws` bounds. -/
def SamplersBuilt : Prop := Dist.pmf false .small = Sampler.draw 4.2 48 16 ∧
  (∀ i last, Dist.pmf false (.wide i last) = value (Sampler.draw 13.2 155 16) (weights i last)) ∧
  (∀ (H : Common.Bytes → Common.Out) (l : Dist), distM H (l.built : M ℤ) = l.pmf false) ∧
  ∀ p ∈ chains, 1 ≤ p.1 ∧ p.2 ≤ w (p.1 + 1)
end Moulin.Engine
