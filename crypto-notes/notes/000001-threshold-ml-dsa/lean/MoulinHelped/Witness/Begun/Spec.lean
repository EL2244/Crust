import MoulinHelped.Statement
import MoulinHelped.Witness.Specs.WitSpec
/-! # Two runs where a phase that one honest signer has not begun excuses nothing

The runs have two signers and one helper. The witness chooses the table of the oracles and the draws. In its proof the matrix and the key
are 0 and H is constant, so each short response verifies: the claims test the win of the game and not the scheme. -/
open Common MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset MoulinHelped Shared.Games Moulin.Proof

/-- No party is corrupt, or one of the two signers is, which is T - 1. -/
def Sides (G : Setup) (bad : Bool) : Prop := if bad then #G.corrupt = 1 ∧ ∀ j ∈ G.corrupt, G.point j ∈ ({1, 2} : Finset ℕ) else G.corrupt = ∅
/-- After key generation and a batch, each honest holder but one signer has sent the first message of a phase of six rounds on m. These are the helper alone
beside a corrupt signer, or the helper and the other signer. Some valid signature on m wins the game of `Unforgeable`. -/
def Begun (bad : Bool) : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (no : ℕ) (y : Party G × KeyInfo × Vals) (d : Transcript G) (m mu : Bytes)
    (σ : Sig) (j₀ : Party G), let s := z.2.1; let t : Task G := tb y.2.1 4
  Duo G ∧ Sides G bad ∧ Reached g z ∧ s.stored[no]? = some y ∧ t.Ok ∧ d.task = t ∧ (y.2.1.keyNo, d, m, mu) ∈ s.sessions ∧ j₀ ∈ t.signers \ G.corrupt ∧
  (∀ j ∈ t.parties \ G.corrupt, j ≠ j₀ → ∃ τ ∈ s.tags, τ.1 = j ∧ τ.2.1 = d) ∧
  ∀ onMu, fixed g (KeyOnly.stock false onMu (.forged no m σ) s) = .pure true
/-- Some adversary with counted calls and moves forges with a chance above 0. The claim does not bound the counts or name the moves. -/
def Forges (bad : Bool) : Prop := ∃ (G : Setup) (A : Adversary G Win) (n M : ℕ), Duo G ∧ Sides G bad ∧ (∀ i, Law.Calls Move.isOra (A i) n) ∧
  Sends Move.isOra A M ∧ 0 < forgery G A
def Unexcused : Prop := ∀ bad, Begun bad ∧ Forges bad
end MoulinHelped.Fast.Witness
