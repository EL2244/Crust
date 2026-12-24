import MoulinMajority.Sealed.Keys.Secret
import MoulinMajority.Sealed.Keys.Witness
/-! # Controls for keys and shares in key runs under the sealed layer

The networks of `Keys/Witness` make a key, and move it to another committee. An adversary that runs such a network and then names the key, or
the share of a party, wins the game of `Keys/Secret` with a chance above 0. The guesses are fixed before the run. For a new party no other value is right.

Limits. Those of `Keys/Witness` hold. All parties are honest, the oracles are chosen, and in the proofs the key and the new shares are 0. The matrix
and t are 0 there too, so each s1 in range is right beside s2 = 0, and the control on the key tests little. The set-ups of the proofs meet the premises of the bounds for one step at most, so no claim shows a chance above 0 under these premises. No control shows a loss outside
the budget. -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
variable {G : Setup}

/-- The two guesses of the share v of party i in the sharing k. -/
def guesses (i : Party G) (k : KeyInfo) (v : Vals) : List (Guess G) := [.modP i k (both fun c => (v c).1), .modQ i k fun c => (v c).2]
/-- After the key generation among three parties, each holds a record, and the guess of the key 0 is right. -/
def KeyFalls : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (k : KeyInfo), G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧
  G.members 0 = univ ∧ Undoes W dec ∧ 0 < exposure W (fun _ => (fun _ => .key k 0) <$> making W dec N) ∧ ∀ o', Akin o o' →
  ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => making W dec N)).support, Budget y.2.log ∧ Capped y.2.log ∧
    (∀ i, ((y.2.state i).2.records.lookup k).isSome) ∧ fixed o' (found (.key k 0) y.2) = .pure True
/-- After the key has moved, where each old party has sealed its message of round 6, both guesses of each old share and of each new share are right,
and each other value for a new share is wrong. -/
def SharesFall : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (k k' : KeyInfo) (rid : Dig) (c c' : ℕ → Vals),
  let old (i : Party G) := curve (G.f 0) c (G.point i); let new (i : Party G) := curve (G.f 1) c' (G.point i)
  let right (a : Guess G) := (∃ i ∈ G.members 0, a ∈ guesses i k (old i)) ∨ ∃ i ∈ G.members 1, a ∈ guesses i k' (new i)
  G.Ok ∧ G.corrupt = ∅ ∧ Undoes W dec ∧ (G.members 0).Nonempty ∧ (G.members 1).Nonempty ∧ k.committee = 0 ∧ k'.committee = 1 ∧
  (k'.keyNo, k'.rho, k'.t) = (k.keyNo, k.rho, k.t) ∧ c 0 = c' 0 ∧ (∀ a, right a → 0 < exposure W fun _ => (fun _ => a) <$> moving W dec N) ∧ ∀ o', Akin o o' →
  ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => moving W dec N)).support, Budget y.2.log ∧ Capped y.2.log ∧
    (∀ i ∈ G.members 0, (y.1.1 i).word matches .sealed _ ∧ (y.1.1 i).mark = some (.reshare (G.members 0) k 1, rid, 4)) ∧
    (∀ a, right a → fixed o' (found a y.2) = .pure True) ∧ ∀ i ∈ G.members 1,
      (∀ x, .modP i k' x ∉ guesses i k' (new i) → fixed o' (found (.modP i k' x) y.2) = .pure False) ∧
      ∀ x, .modQ i k' x ∉ guesses i k' (new i) → fixed o' (found (.modQ i k' x) y.2) = .pure False
end MoulinMajority.Sealed.Keys
