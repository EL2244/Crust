import MoulinHelped.Adaptive.Witness.Rounds
/-! # The cap on attempts is read at the end

Paths, tables and places are as in `Witness/Spec`. The claim can hold at the cap 1 alone, since one attempt keeps the win and two lose it. In the
proof three parties with T = 2 make the key 0 under the matrix 0, and all openings lie on one batch. No session goes past its first message. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinHelped.Correct (Tables)
variable {G : Setup}

/-- The ready batch c opens a signing session on the attempts ts, in four rounds with no named pad or in six. -/
def opening (four : Bool) (c : ℕ) (ts : List ℕ) (msg : Bytes) : Act G := .move (.online (if four then .fastSign c ts msg 0 else .sign c ts msg))
/-- A control on the cap on attempts. A path with no fall and no opening reaches a state in which run c of the task t is ready at its least signer i,
run c' at its second least signer i' and run c'' at a helper h, who is the least holder. Naming the key at the place of a party other than i wins. The game refuses none of the openings by
signers below, in six rounds or in four, and logs each.

Openings add up: the output still wins after i opens one attempt, and it loses after i opens a second. It then wins again with the log emptied. With the log
kept it still loses once i has fallen, though the caps hold at the final set. Attempts count one by one: the output loses after i opens two attempts at once. The count passes to the next signer:
after i' opens two attempts the output wins while i stands, and it loses once i has fallen. A helper is not counted: the game refuses its opening in four
rounds, and after it opens two attempts in six rounds the output wins, also once i has fallen. -/
def AttemptsAtTheEnd : Prop := ∃ (G : Setup) (g : Tables) (xs : List (Act G)) (z : Stand G) (t : Task G) (i i' h : Party G) (c c' c'' τ τ' no : ℕ)
  (msg : Bytes) (s : Pair), let Gives (y : Stand G) (b : Bool) := ∀ onMu, fixed g (stock true onMu (.key no s) y) = .pure b
  G.Fit ∧ Path g .init xs z ∧ z.falls = [] ∧ z.opened = [] ∧ t.signers.min = some i ∧ (t.signers.erase i).min = some i' ∧ h ∈ t.holders \ t.signers ∧ t.holders.min = some h ∧
  (∃ a ∈ z.s.runs[c]?, a.party = i ∧ a.transcript.task = t) ∧ (∃ a ∈ z.s.runs[c']?, a.party = i' ∧ a.transcript.task = t) ∧
  (∃ a ∈ z.s.runs[c'']?, a.party = h ∧ a.transcript.task = t) ∧ (∃ y ∈ z.s.stored[no]?, y.1 ≠ i) ∧ Gives z true ∧
  (∀ y, Path g z [opening true c'' [τ] msg] y → y = z) ∧
  (∃ y, Path g z [opening false c'' [τ, τ'] msg] y ∧ y.opened = [(h, t, 2)] ∧ Gives y true ∧ Gives (y.without i) true) ∧ ∀ four,
    (∀ four', ∃ z₁ z₂, Path g z [opening four c [τ] msg] z₁ ∧ Path g z₁ [opening four' c [τ'] msg] z₂ ∧ z₁.opened = [(i, t, 1)] ∧
      z₂.opened = [(i, t, 1), (i, t, 1)] ∧ z₂.s.runs.length = z.s.runs.length + 2 ∧ Path g z₂ [.fall i] (z₂.without i) ∧
      Gives z₁ true ∧ Gives z₂ false ∧ Gives { z₂ with opened := [] } true ∧ Gives (z₂.without i) false ∧ CappedAt (z₂.without i) {i}) ∧
    (∃ z₃, Path g z [opening four c [τ, τ'] msg] z₃ ∧ z₃.opened = [(i, t, 2)] ∧ Gives z₃ false) ∧
    ∃ z₄, Path g z [opening four c' [τ, τ'] msg] z₄ ∧ z₄.opened = [(i', t, 2)] ∧ Path g z₄ [.fall i] (z₄.without i) ∧
      Gives z₄ true ∧ Gives (z₄.without i) false
end MoulinHelped.Adaptive.Witness
