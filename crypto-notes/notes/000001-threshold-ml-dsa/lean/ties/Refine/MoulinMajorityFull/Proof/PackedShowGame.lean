import Rust.MoulinMajorityFull.Types.Quorum
import Rust.Std.SpecFuns
import MoulinMajority.Model.PackedSteps
/-! # The openings of a packed batch, round by round

Each round from 3 to 11 of a packed batch opens values, each under a cover, and the covers depend on reply 3, which
names the audited candidates. kindAt says how a value comes back, in the terms of Kind in packed/reveal.rs. The code
names four kinds before it sends the values: the squares of round 3, the values that lead rounds 5 and 6, and the tied
values that end round 11. outsOf gives a party's shares of the outputs of one reveal, as packed/program.rs keeps them. -/
open MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority
variable {G : Setup} (t : MoulinMajority.Task G)

/-- How value j of round n comes back, where r is reply 3. Round 3 opens squares, mixed values lead round 5, nonce values
lead round 6, and tied values follow the first two values for each group of attempts in round 11. Any other value is
masked if its relation has products, and else it comes back in clear. -/
def kindAt (r : Broadcast G) (n j : ℕ) : Kind :=
  if n = 3 then .Square else if n = 5 ∧ j < polysPerVector t then .Mixed else if n = 6 ∧ j < polysPerVector t then .Nx
  else if n = 11 ∧ 2 * attemptGroups t ≤ j then .Tie
  else if ((showsAt t r n)[j]?.map (·.pairs.isEmpty)).getD true then .Good else .Masked
/-- The kind and the number of the cover of each value that round n opens. -/
def opensIn (r : Broadcast G) (n : ℕ) : List (Kind × ℕ) :=
  (List.range (openedIn t n)).map fun j => (kindAt t r n j, coverOf t r n j)
def roundsTo (r : Broadcast G) (n : ℕ) : List (Kind × ℕ) := (List.range' 3 (n - 3)).flatMap (opensIn t r)
def placesTo (n : ℕ) : ℕ := ∑ e ∈ Finset.Ico 3 n, openedIn t e
def Named (n j : ℕ) : Prop := n = 3 ∨ j < Packed.ahead t n ∨ (n = 11 ∧ 2 * attemptGroups t ≤ j)

def outsOf (V : Dealt) (γ : ℕ → Broadcast G) (κ : Kind) (n j0 len : ℕ) : List Moulin.Fp :=
  match κ with
  | .Square => (List.range (2 * len)).map fun g => V false (place t false 3 + g)
  | .Masked => (List.range len).map fun x => V false (place t false n + j0 + x - if n = 6 then polysPerVector t else 0)
  | .Mixed => (List.range len).map fun x => MoulinMajority.read V (mixed t (j0 + x))
  | .Nx => (List.range (t.slots * len)).map fun y => MoulinMajority.read V (nonceSlot t (γ 3) (j0 + y / t.slots) (y % t.slots))
  | .Tie | .Good => (List.range (t.slots * len)).map fun y => MoulinMajority.read V (got t γ (y % t.slots) (j0 + y / t.slots)).2
end Refine.MoulinMajorityFull.Packed
