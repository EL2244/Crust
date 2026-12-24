import MoulinMajority.Strong.Marks.Statement
import MoulinMajority.Model.Bytes.ManyKeys
/-! # A win by count is a win by marks

These claims check that the game by marks excuses no more than the count. They add no bound on forgery, and the converse is not claimed.
The model is that of `Strong/Statement`: ideal channels, six rounds on plain or packed batches, and static corruption. Releases are read by
message. Over ideal channels calls have no cap, so the shadow of a quantum adversary is covered. The claim on bytes is for classical adversaries,
rests on IND-CCA of ML-KEM and has the limits of `Marks/Bytes/Statement`. In the runs of the witness all picks agree, so they do not test
which pick is excused. The count is `releases` and `outnumber` in `Strong`, and the marks
are `picks`, `Excused` and `Beats` in `Marks/Statement`. The term 2^-329 for each run comes from the route of the proof, whose invariants
hold after the step on the check. From the other side `Strong.Bounded` limits the count, `Marks.Simulated` needs each released mark to be
excused, and `Marks/Witness` shows a run that excuses one mark and no other. -/
noncomputable section
namespace MoulinMajority.Strong.Marks
open Common Classical Moulin.Proof
variable {G : Setup}
/-- The list wins by count and does not win by marks. -/
def beyond (o : ℕ × Many) (s : State G) : Box.X Bool := do
  let a ← Strong.wins false o s; let b ← wins false o s; pure (a && !b)
/-- A win by count is a win by marks in the same play of the game, but for 2^-329 for each run. -/
def Joint : Prop := ∀ G (A : Adversary G (ℕ × Many)), G.Ok → (game beyond).chance A ≤ G.maxRuns / 2 ^ 329
/-- So the chance to win by count is at most the chance to win by marks plus 2^-329 for each run. -/
def ImpliesCount : Prop := ∀ G (A : Adversary G (ℕ × Many)), G.Ok → Strong.forgery G A ≤ forgery G A + G.maxRuns / 2 ^ 329
/-- The same event on bytes, with the terms of the step to ideal channels. -/
def JointOnBytes : Prop := ∀ (G : Setup) (k : Kit G) (A : ByteAdversary G (ℕ × Many)) (n M : ℕ), k.Ok →
  (∀ i, Law.Calls ByteMove.isOra (A i) n) → Common.Sends ByteMove.isOra A M → ∃ x ≤ (G.maxRuns : ℝ) / 2 ^ 329,
    ManyKeys.Close' (k := k) beyond (Gains.counted n) M A x
/-- The pick e is one that `Excused` may read for the released attempt x. -/
def Behind (s : State G) (x : ℕ × ℕ) (e : OnlineRun G × ℕ × Option Pick) : Prop := (e.1.own.1, e.2.1) = x ∧
  ∃ y ∈ s.sessions, e.1.transcript.task = y.2.1.task ∧ y.2.1.past <:+ e.1.transcript.past ∧ Released s y.2.1 x
/-- At the μ that the adversary names, one released attempt has two different picks. -/
def twice (mu : Bytes) (s : State G) : Box.X Bool :=
  (fun l => decide (∃ x, ∃ e ∈ l, ∃ e' ∈ l, Behind s x e ∧ Behind s x e' ∧ e.2.2 ≠ e'.2.2)) <$> picks s mu
/-- The reason: for each μ, a released attempt has one pick. -/
def OnePick : Prop := ∀ G (A : Adversary G Bytes), G.Ok → (game twice).chance A ≤ G.maxRuns / 2 ^ 329
end MoulinMajority.Strong.Marks
