import MoulinHelped.Proof.CallWalkTake
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
variable {G : Setup}

def AtLock (g : Fix') (key : KeyInfo) (t : Task G) (i : Party G) (κ : PrepResult G) (l' : Link G) (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G)
    (z : St G) : Prop := ∃ (l : Link G) (M : Party G → Parts G) (L : Party G → Link G) (word : Bytes) (given : Bool → Party G → MoulinMajority.Vals),
  l.task = t ∧ l.party = i ∧ l.n = lockAt t ∧ l.attempts = 0 ∧ l.start = 0 ∧ l.live = 0 ∧ Fitted l M ∧ Written g l M L z ∧
  (∀ τ, κ.revealed τ ≠ none → τ < t.attempts) ∧ (∃ j v, (j, key, v) ∈ (lt z.2).stored) ∧
  (∀ j ∈ t.holders \ G.corrupt, c j ∈ m.1 ∧ z.1.links[c j]? = some (L j) ∧ (L j).isOpen ∧
    Locked κ (h[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)) (L j) z) ∧ let v := formReply l M word given
  h.getLast?.elim {} (·.2.2.1) = v ∧ l' = next g l (cutOf l v) v.common
end MoulinHelped.ByteBlame.Road
