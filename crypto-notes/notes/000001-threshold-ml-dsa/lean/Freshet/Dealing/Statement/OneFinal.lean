import Freshet.Dealing.Statement.Claims
/-! # Freshet: two quorums of finalize votes meet

The game of the preparation keeps records of votes by session, so an honest party may send finalize votes on two blocks of one
view in two sessions (`Dealing.Witness.TwoSessions`). The specification bars this by one record for each view under one note. The
claim here is the count behind this rule: two sets of `N - 2f` honest parties meet. The relation `same` says which blocks share a
record. It is any relation, since the game's numbers of views do not read the note, and a chain numbers views anew in each epoch.

The claim is a count on states, and no theorem on safety.
* It stands apart from the forgery bounds. No game of this folder keeps the record, and each has one output, so no claim here
  bounds two passing finalizations of one view. The tie to the code states that form for its own game.
* A state holds locked votes alone. Plain votes, lists and nullifications are left to Proposition 1 of `proofs/freshet.md`, on mixed forms.
* The specification records `μ`, and the rule here reads the block, which takes `μ` as free of collisions. -/
namespace Freshet.Dealing
open Common Finset

variable {G : Setting}
/-- No honest party sent finalize votes on two different blocks that share a record, in one session or in two. -/
def State.OneVote (s : State G) (same : Bytes → Bytes → Prop) : Prop := ∀ l ∉ G.C, ∀ κ κ' v v' M M', same M M' →
  (s.proc κ l).v3 v = some M → (s.proc κ' l).v3 v' = some M' → M = M'
/-- **Quorums meet.** In a state that keeps this rule, two blocks that share a record and have `N - 2f` honest finalize votes each,
under any two keys, are the same block. -/
def OneFinal : Prop := ∀ (G : Setting), G.Valid → ∀ (same : Bytes → Bytes → Prop) (s : State G) (a : Rho × Mat) (pk pk' : PK)
  (M M' : Bytes), s.OneVote same → same M M' →
  G.N - 2 * G.f ≤ #(s.finalizers a pk M) → G.N - 2 * G.f ≤ #(s.finalizers a pk' M') → M = M'
end Freshet.Dealing
