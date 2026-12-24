import MoulinHelped.Sealed.Keys.Stored.Statement
import MoulinHelped.Sealed.Keys.Witness
/-! # A witness and controls for stored shares of helped Moulin under the sealed layer

The network of `Keys/Witness` makes a key in one committee of three and moves it to another from T = 2 f old parties. Here it adds a vector δ to the masked share that the old parties open.
At the chosen oracles the streams of the resharing are 0, so the coin of its tag test is 0, and the test reads no block and no tag and passes. With δ = 0 the six stored shares
fit one key with true tags. With any other δ on the places of the tagged share the new shares are shares of another value, within the budget and the caps, so the
goal can be reached under the premises of the bounds. This is an event that the term for each run pays for.

Limits. Those of `Keys/Witness` hold. All parties are honest, the oracles are chosen, and in the proof the key, the matrix and all pair keys are 0. So all blocks but the
blinding block are 0 with tags 0, and no run refuses a false tag or tells a resharing that moves a key from one that drops it. No run has a copy, a corrupt party or a second resharing. No control shows a loss outside the budget, and none reaches the term for each key. `Keys/Stored/Pairs` has the control on names of pair keys. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
variable {G : Setup} (W : Wire G)

/-- A reply with δ added to the sum in its common part. -/
def Given.plus (δ : Vals) : Given G → Given G
  | .layer (.reply r handed tags sum list) => .layer (.reply { r with sum := r.sum + δ } handed tags sum list)
  | x => x
/-- One round of process p, in which the network adds δ to the sum. It reads the next hash from the reply for party i. -/
def bentOn (dec : Bytes → Inner G) (δ : Vals) (i : Party G) (p : ℕ) (t : Task G) (x : Dig × (Party G → Said G)) : Net W (Dig × (Party G → Said G)) := do
  let z ← replyOn W dec t (everyone t) false x
  let th ← match (z.2 i).plus δ with | .layer (.reply r _ _ _ list) => hashed W (.view x.1 r (only (everyone t) list)) | _ => pure 0
  pure (th, ← toEach W (everyone t) fun j => .give p ((z.2 j).plus δ))
/-- Committee 0 makes a key, with N rounds up to the commit point, and its parties S move it to committee 1. The network adds δ to the masked share that the old
parties open in round 4. The new parties alone take the replies to rounds 6 to 8. -/
def bending (dec : Bytes → Inner G) (N : ℕ) (S : Finset (Party G)) (δ : Vals) (i : Party G) : Net W Unit := do
  let made ← meetOn W 0 (.keygen 0) >>= roundsOn W dec 0 (.keygen 0) (N + 1) >>= roundOn W dec 0 (.keygen 0) true >>= roundsOn W dec 0 (.keygen 0) 5
  let some key := (List.finRange G.n).findSome? fun i => (made.2 i).stored | pure ()
  let t : Task G := .reshare S key 1
  let x ← meetOn W 1 t >>= roundsOn W dec 1 t 2 >>= bentOn W dec δ i 1 t >>= roundOn W dec 1 t false
  let _ ← closing W dec t x 1
/-- The key moves from T = 2 f old parties, and the network meets the premises of the bounds with at most M moves of any kind. For each δ on the places of the tagged share, the run ends within the budget and the caps, and each member of either committee holds one share, under one key number. The shares
are torn exactly if δ is not 0, and then the goal has a chance above 0. -/
def Bends : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (S : Finset (Party G)) (i : Party G) (k k' : KeyInfo) (old : Party G → Vals) (u : Vals),
  G.Ok ∧ G.corrupt = ∅ ∧ W.Undoes dec ∧ (S ⊆ G.members 0 ∧ #S = G.threshold 0 ∧ #S = 2 * G.f 0) ∧
  (∃ M ≤ 2 ^ 64, Room G M ∧ ∀ δ c, Law.Calls c (bending W dec N S δ i) M) ∧ G.f 0 + 1 < #(G.members 0) ∧ G.f 1 + 1 < #(G.members 1) ∧ k.committee = 0 ∧ k'.committee = 1 ∧ k'.keyNo = k.keyNo ∧
  ∀ δ, cut (5912, 2608) δ = δ → (δ ≠ 0 → 0 < risk W parted fun _ => bending W dec N S δ i) ∧ ∀ o', Akin o o' →
    ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => bending W dec N S δ i)).support, Budget y.2.log ∧ Capped y.2.log ∧
      (∀ x, x ∈ kept y.2 ↔ x.1 ∈ G.members 0 ∧ x.2 = (k, old x.1) ∨ x.1 ∈ G.members 1 ∧ x.2 = (k', u + δ)) ∧ fixed o' (parted () y.2) = .pure (δ ≠ 0)
/-- Five ways in which a list is torn: another share under the key number has another seed or another public vector; no key in range that passes the key
test has the image t; shares of members lie on no polynomial of degree at most f; a member holds two values under one public part; more than f shares of members interpolate to a value with false tags. `Bends` has the value at 0. -/
def Tears : Prop := ∀ (G : Setup) (l : Kept G) A, G.Ok → ∀ x ∈ l,
  ((∃ y ∈ l, y.2.1.keyNo = x.2.1.keyNo ∧ (y.2.1.rho, y.2.1.t) ≠ (x.2.1.rho, x.2.1.t)) ∨
    (¬ ∃ k, InRange k ∧ Moulin.Proof.Passes (G.params x.2.1.committee).row k ∧ Common.image (A x.2.1.rho) k = x.2.1.t) ∨
    (∃ v : Party G → Vals, ∃ s ⊆ G.members x.2.1.committee, (∀ j ∈ s, (j, x.2.1, v j) ∈ l) ∧ fit G.point s (G.f x.2.1.committee) v = none) ∨
    (x.1 ∈ G.members x.2.1.committee ∧ ∃ v ≠ x.2.2, (x.1, x.2.1, v) ∈ l) ∨
    ∃ v : Party G → Vals, ∃ s ⊆ G.members x.2.1.committee, G.f x.2.1.committee < #s ∧ (∀ j ∈ s, (j, x.2.1, v j) ∈ l) ∧ let u := through G.point s v 0
      byCoef (369, 81) (fun b => shareBlock u b * tagKey u - tagAt u b) ≠ 0) → l.Torn A
end MoulinHelped.Sealed.Keys
