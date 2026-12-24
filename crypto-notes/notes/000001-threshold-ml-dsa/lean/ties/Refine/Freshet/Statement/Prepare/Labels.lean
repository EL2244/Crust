import Refine.Freshet.Statement.Prepare.Relay
/-! # One label for each use of G

The game from Hello on answers some labels from tables, some by marks and the others by one fixed function. Two uses that share a label of the last two kinds
change no claim on that game, since only the term for failed links reads them. The claim here names the label of each use. -/
noncomputable section
namespace Refine.Freshet.Whole
open Common Spec Prepare
open Refine.Nilas (label)

/-- The function f of the oracles reads G under the labels l alone. -/
def Under (l : List String) {α : Type} (f : Oracles → α) : Prop := ∀ (O : Oracles) g gq values,
  (∀ s ∈ l, g (label s) = O.g (label s) ∧ gq (label s) = O.gq (label s) ∧ values (label s) = O.values (label s)) → f { O with g, gq, values } = f O
/-- The labels in the order of the claim. -/
def uses : List String := ["once", "ek", "session", "join", "commit", "cover", "listed", "stream", "link", "sieve", "echo", "stamp", "column", "leaf", "root", "digests",
  "back", "parcel", "header", "deal", "plan", "spins", "coins", "draw", "spares", "weights", "grain", "spot", "table", "members", "digest", "multipliers", "spice",
  "tag", "check", "key", "salt", "pad", "kem", "request", "dealer", "rho"].map ("freshet/" ++ ·)
/-- **No two uses share a label.** The 42 labels are different strings of 1 to 64 bytes. Each of 38 hashes of the specification reads its own label alone. The seeds
of ML-KEM, the digest of a request and the coins of a dealer stand inside Join and Deal, which read the labels named. -/
def Labels : Prop := (uses.map label).Nodup ∧ (∀ s ∈ uses, label s ≠ [] ∧ (label s).length ≤ 64) ∧ ∀ [Lock], let U (i : ℕ) := @Under [uses[i]!]
  U 0 onceSeed ∧ U 1 keyDig ∧ U 2 sessionId ∧ U 3 joinBody ∧ U 4 commit ∧ U 5 Prepare.cover ∧ U 6 listed ∧ U 7 stream ∧ U 8 link ∧ U 9 sieve ∧ U 10 echoTag ∧
  U 11 stamp ∧ U 12 columnPad ∧ U 13 leaf ∧ U 14 root ∧ U 15 digestsDig ∧ U 16 backDig ∧ U 17 parcelDig ∧ U 18 headerDig ∧ U 19 dealDig ∧ U 20 planDig ∧
  U 21 spin ∧ U 22 coins ∧ U 23 draw ∧ U 24 sort ∧ U 25 testWeights ∧ U 26 salted ∧ U 27 spotSums ∧ U 28 readTable ∧ U 29 newMembers ∧ U 30 Spec.digest ∧
  U 31 multiplier ∧ U 32 spice ∧ U 33 Spec.tag ∧ U 34 (check · · 0) ∧ U 35 (check · · 1) ∧ U 36 salt ∧ U 37 pad ∧
  Under ([1, 2, 3, 38].map (uses[·]!)) Greeted.join ∧ Under ([1, 3, 4, 5, 6, 7, 23, 39, 40].map (uses[·]!)) Joined.draw

end Refine.Freshet.Whole
