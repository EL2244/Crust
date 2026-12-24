import Block.Engine.Witness.Game
/-! # A relay that runs the engine's code for the corrupt parties

The relay passes the messages of honest parties on, and it runs the engine's own code for each corrupt party of the session. It adds the
messages of these parties to the sums, and what they deal to the points of honest receivers. For the tosses and for the points that such a
party gets it takes uniform values, so a run goes on with a positive chance and no more. -/
open _root_.Common MoulinBlock.Engine MoulinBlock.Engine.Witness
noncomputable section
namespace Block.Played
open Classical Finset
open Moulin.Engine (Setup Party Dealt Coin honest family)
variable {G : Setup} (F : Face G) (D : Scene G) (o : ℕ)

abbrev Player := Prog (Move F) Move.Reply
/-- Where the code of a party stands: at its end, or at a message with the steps that follow. -/
abbrev Stand (G : Setup) := Option (Kept G) ⊕ Sent G × (Got G → PartyProg G (Option (Kept G)))
def message (r : Stand G) : Sent G := r.elim (fun _ => {}) (·.1)
/-- The honest parties in the order of their runs. -/
def crowd (t : Task G) : List (Party G) := honest t.old ++ honest (t.new \ t.old)
/-- The code of each corrupt party runs up to its next message. -/
def onward (p : Party G → PartyProg G (Stand G)) : Player F (Party G → Stand G) :=
  sample (lawD false (family fun j => if j ∈ (D.t.old ∪ D.t.new) ∩ G.C then p j else pure (.inl none)))
/-- One round, on the last replies `z.1` of the honest runs and the places `z.2` of the corrupt parties. -/
def round (z : (Party G → Seen G) × (Party G → Stand G)) (_ : ℕ) : Player F ((Party G → Seen G) × (Party G → Stand G)) := do
  let m (j : Party G) : Body G := if j ∈ G.C then (message (z.2 j)).body else (z.1 j).elim {} (·.1)
  let b : Common G := ⟨common D.t D.L m, fun i => if i ∈ crowd D.t then .inl (o + (crowd D.t).idxOf i) else .inr 0, fun _ => [], 0⟩
  let y ← ofCoins (roll (crowd D.t) none fun c j =>
    Coin.call (Move.reply (F := F) (o + c) b (held D.t D.L m j) (∑ i ∈ D.t.old ∩ G.C, (message (z.2 i)).dealing j)))
  let own ← onward F D fun j => (z.2 j).elim (pure <| .inl ·) fun x => do
    let u ← Coin.unif (Dealt × Coins G × Coin); upTo (x.2 ⟨b.body, held D.t D.L m j, u.1, u.2.1, u.2.2, none⟩)
  pure (y, own)
/-- The starts and the `n` rounds of a session whose honest runs have the numbers from `o`. -/
def rounds (n : ℕ) : Player F Unit := do
  let y ← ofCoins (roll (crowd D.t) none fun _ j => Coin.call (Move.start (F := F) j D.t))
  let own ← onward F D fun j => upTo (if j ∈ D.t.old then (do D.party j (← drawn j D.L.block) : Steps G _) else newcomer j (D.t.to.getD 0)).run
  let _ ← (List.range n).foldlM (round F D o) (y, own)
end Block.Played
