import Refine.ChainBoard.Statement

/-!
# Each entry of a block that passes is signed

The claims on runs take as premises what honest members' entries say. Authored gives the step to signatures: an entry
that names an honest signer and that this member did not make is a forgery under its listed key, since the message fixes
the session and the entry (Entries). No game is played.
-/

noncomputable section
namespace Refine.ChainBoard

open Aeneas Aeneas.Std chain_prepared Spec
open Refine.Seed.Log (signedBy)

/-- Under the premises of Carried, each entry but a root in the blocks that the translated test passes after the one
that opens the session names a party of the set-up and bears a signature that passes under this party's key, on the name
of the session, the kind and the fields of the entry, in the context of entries. -/
def Authored [Ext] : Prop := Wide → ∀ H, CallsAre H →
  ∀ (w : U64) (h₀ E : ℕ) (height : ℕ → U64) (before : board.Board) st (r : ℕ → board.Record) (b : ℕ → board.Board),
    (∀ c ∈ before.session, Formed c ∧ c.since.val ≤ h₀) → SetUp st.val → h₀ + E + w.val < 2 ^ 64 →
    (∀ k ≤ E, (height k).val = h₀ + k) →
    board.Board.step before w (height 0) false (some st) (r 0) = .ok (some (b 0)) →
    (∀ k < E, board.Board.step (b k) w (height (k + 1)) false none (r (k + 1)) = .ok (some (b (k + 1)))) →
    (∀ c ∈ (b E).session, c.round.val < 65535) →
    ∀ k < E, ∀ e ∈ (record (r (k + 1))).entries, ∀ x ∈ e.place, 1 ≤ x.2.2 ∧ x.2.2 ≤ st.val.n.val ∧
      signedBy H.toCalls st.val.keys x.2.2 ("simplex-prepared/entry".toList.map Char.toNat)
        (Rust.nats st.val.sid.val ++ e.fields) e.sig

end Refine.ChainBoard
