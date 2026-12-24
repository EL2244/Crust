import MoulinHelped.Sealed.Keys.Secret
import MoulinHelped.Sealed.Keys.Witness
/-! # Controls for keys and shares in key runs of helped Moulin under the sealed layer

The networks of `Keys/Witness` make a key, and move it to another committee. An adversary that runs such a network and then names the key, or
the share of a party, wins the game of `Keys/Secret` with a chance above 0. The guesses are fixed before the run. No other value for a share is right, and some secret in range is wrong.

Limits. Those of `Keys/Witness` hold. All parties are honest, the oracles are chosen, and in the proofs the key is 0 and all new shares are equal. These claims
do not name the premises of the bounds, so no claim shows a right guess with a chance above 0 under them. No control shows a loss outside
the budget. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
variable {G : Setup}

/-- The two guesses of the share v of party i in the sharing k. -/
def guesses (i : Party G) (k : KeyInfo) (v : Vals) : List (Guess G) := [.modP i k (both fun c => (v c).1), .modQ i k fun c => (v c).2]
/-- After the key generation among three parties, each holds a record, the guess of the key 0 is right, and another secret in range is wrong. -/
def KeyFalls : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (k : KeyInfo), G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧
  G.members 0 = univ ∧ W.Undoes dec ∧ 0 < exposure W (fun _ => (fun _ => .key k 0) <$> making W dec N) ∧ ∀ o', Akin o o' →
  ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => making W dec N)).support, Budget y.2.log ∧ Capped y.2.log ∧
    (∀ i, ((y.2.state i).2.records.lookup k).isSome) ∧ fixed o' (found (.key k 0) y.2) = .pure True ∧
    ∃ s : Pair, (size s.1 ≤ 4 ∧ size s.2 ≤ 4) ∧ fixed o' (found (.key k s) y.2) = .pure False
/-- After the key has moved from the parties S, each of which has sealed its message of round 6, both guesses of each old share and of each new share are
right, and each other value is wrong. -/
def SharesFall : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (S : Finset (Party G)) (k k' : KeyInfo) (rid : Dig)
  (c c' : ℕ → Vals),
  let old (i : Party G) := curve (G.f 0) c (G.point i); let new (i : Party G) := curve (G.f 1) c' (G.point i)
  let right (a : Guess G) := (∃ i ∈ G.members 0, a ∈ guesses i k (old i)) ∨ ∃ i ∈ G.members 1, a ∈ guesses i k' (new i)
  G.Ok ∧ G.corrupt = ∅ ∧ W.Undoes dec ∧ (S ⊆ G.members 0 ∧ #S = G.threshold 0 ∧ #S ≤ 2 * G.f 0) ∧ (G.members 1).Nonempty ∧ k.committee = 0 ∧ k'.committee = 1 ∧
  (k'.keyNo, k'.rho, k'.t) = (k.keyNo, k.rho, k.t) ∧ c 0 = c' 0 ∧ (∀ a, right a → 0 < exposure W fun _ => (fun _ => a) <$> moving W dec N S) ∧ ∀ o', Akin o o' →
  ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => moving W dec N S)).support, Budget y.2.log ∧ Capped y.2.log ∧
    (∀ i ∈ S, (y.1.1 i).word matches .sealed _ ∧ (y.1.1 i).mark = some (.reshare S k 1, rid, 4)) ∧
    (∀ a, right a → fixed o' (found a y.2) = .pure True) ∧ ∀ i key v, i ∈ G.members 0 ∧ (key, v) = (k, old i) ∨ i ∈ G.members 1 ∧ (key, v) = (k', new i) →
      (∀ x, .modP i key x ∉ guesses i key v → fixed o' (found (.modP i key x) y.2) = .pure False) ∧
      ∀ x, .modQ i key x ∉ guesses i key v → fixed o' (found (.modQ i key x) y.2) = .pure False
end MoulinHelped.Sealed.Keys
