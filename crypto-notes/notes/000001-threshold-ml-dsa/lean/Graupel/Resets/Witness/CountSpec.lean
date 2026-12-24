import Graupel.Resets.Witness.CopySpec
/-! # Graupel under copies: the rule on signed messages decides in both directions

The adversaries below prepare one batch as an honest coordinator does, on strings of their choice. They hand a request to
some processes, and then sign a message by a search with unbounded time, which the model allows. So the signature is
always valid, and the verdict shows whether the message counts as signed and whether the budget holds.

The claims on these adversaries assume that each block passes. The message that the forger signs changes no process. So
where a signature on one message counts and one on another message does not, the rule on signed messages makes the
difference. The claims that a signature does not count are for the count at the opening alone. No adversary here runs
steps W2 and W3, so no claim shows a message that counts as signed at the last message or at a release. -/
noncomputable section
namespace Graupel.Resets.Counts
open Classical Finset Function Common Graupel.Resets.Copy
open Graupel.Control (Opens commitmentIn openerIn batchIn)
open Graupel.Reuse (signZero)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The coordinator -/
/-- Makes the moves m j for each party j of the list, and collects the replies. -/
def gather (m : Party → Player Output) : List Party → Player (ByParty Output)
  | [] => pure fun _ => none
  | j :: l => do let y ← m j; let r ← gather m l; pure (update r j (some y))
/-- Hands the input x for run r to the first process of each signer in S. -/
def round (t : Task) (r : ℕ) (x : Input) (S : Finset Party) : Player (ByParty Output) :=
  gather (fun j => call (Move.feed (slot t 0 j) r x)) S.toList
/-- Steps B1 to B4, where signer j gets the string σ j. The result is the batch's identifier with the bodies, which no
process has seen yet. -/
def commit (t : Task) (σ : Party → Seed) : Player (Digest × Bodies) := do
  let r ← gather (fun j => call (Move.start ⟨j, σ j, t⟩)) t.signers.toList
  let r ← round t 0 (.coinCommitments fun j => commitmentIn (r j)) t.signers
  let r ← round t 0 (.coinOpeners fun j => openerIn (r j)) t.signers
  pure ((batchIn (t.signers.toList.head?.bind r)).1,
    fun a => (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1)))
/-- Finds a short vector s with A s close to 2 ^ 13 t1 by search, and signs with the nonce 0. -/
def breaker (pk : PK) (msg : Bytes) : Player (Bytes × Sig) :=
  (msg, ·) <$> (signZero pk msg (epsilon (Opens pk))).via fun z => call (Move.oracle z)

/-! ## Three adversaries -/
variable (t : Task) (σ : Party → Seed) (I : Finset Attempt) (msg : Bytes)
/-- The signers in S get the request for msg, and no process is copied. The forger signs target. -/
def plain (S : Finset Party) (target : Bytes) : Adversary E := fun y => do
  let b ← commit t σ
  let _ ← round t 0 (.bodies b.2) t.signers
  let _ ← round t 1 (.sign t.signers b.1 I msg) S
  breaker y.1.pk target
/-- The process of signer j is copied after the step on the bodies. The copy and the other signers get the request for
msg, and the first process of j gets a request for other. The copy has the number #t.signers. -/
def split (j : Party) (other target : Bytes) : Adversary E := fun y => do
  let b ← commit t σ
  let _ ← round t 0 (.bodies b.2) t.signers
  let _ ← call (Move.copy (slot t 0 j))
  let _ ← call (Move.feed #t.signers 1 (.sign t.signers b.1 I msg))
  let _ ← round t 1 (.sign t.signers b.1 I msg) (t.signers.erase j)
  let _ ← round t 1 (.sign t.signers b.1 I other) {j}
  breaker y.1.pk target
/-- The bodies with 1 added to each entry of the sum for attempt 0. -/
def bump (x : Bodies) : Bodies := update x 0 ((x 0).1 + 1, (x 0).2)
/-- The process of signer j is copied before the step on the bodies, and the copy gets other bodies. The copy and the
other signers then get one and the same request. The first process of j gets no request. -/
def apart (j : Party) : Adversary E := fun y => do
  let b ← commit t σ
  let _ ← call (Move.copy (slot t 0 j))
  let _ ← call (Move.feed #t.signers 0 (.bodies (bump b.2)))
  let _ ← round t 0 (.bodies b.2) t.signers
  let _ ← call (Move.feed #t.signers 1 (.sign t.signers b.1 I msg))
  let _ ← round t 1 (.sign t.signers b.1 I msg) (t.signers.erase j)
  breaker y.1.pk msg

/-! ## Claims -/
/-- The chance that A wins the real game and the last state meets P. -/
def forgeAnd (P : World E → Prop) (k : Count) (A : Adversary E) : ℝ :=
  (gameWith F T N C (fun w => w.Within C ∧ P w) k).chance A
/-- Some process of each signer opened on one request for msg, each on a view of its own. -/
def EachOpened (w : World E) : Prop := ∃ rid, ∀ j ∈ t.signers, ∃ p ∈ w.procs, p.start.party = j ∧
  ∃ y r, p.Opened ⟨t.signers, rid, I, msg⟩ y r
/-- The hash gives different views of step W1 for the bodies x and bump x. -/
def Separates : Prop := ∀ rid x I μ,
  F.hash (.request (F.hash (.bodies rid (bump x))) I μ) ≠ F.hash (.request (F.hash (.bodies rid x)) I μ)
/-- One statement for each evaluator that passes all blocks, each set of at least T honest signers, each choice of
strings and each choice of attempts from the batch. -/
def Passing (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ), Finset Party → Task → (Party → Seed) → Finset Attempt →
    Bytes → Prop) : Prop :=
  ∀ E F T N C t σ I msg, (∀ table streams, E.passes (E.eval table streams)) → #C < T → T ≤ #t.signers →
    (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) → p E F T N C t σ I msg
/-- Once all signers have opened, a signature on msg does not count, and a signature on any other message counts. A
signature on msg counts if one signer has not opened. -/
def Plain : Prop := Passing fun _ F T N C t σ I msg =>
  forge F T N C .opened (plain t σ I msg t.signers msg) = 0 ∧
  (∀ k target, target ≠ msg → forge F T N C k (plain t σ I msg t.signers target) = 1) ∧
  ∀ k, ∀ j ∈ t.signers, forge F T N C k (plain t σ I msg (t.signers.erase j) msg) = 1
/-- Let there be two signers or more. A signature on msg does not count if signer j opened on a copy. A signature on any
other message counts, and that includes the message on which j alone opened. So the budget holds, while the histories
of j do not form a chain. -/
def Split : Prop := Passing fun _ F T N C t σ I msg => ∀ j ∈ t.signers, 2 ≤ #t.signers → ∀ other, other ≠ msg →
  forge F T N C .opened (split t σ I msg j other msg) = 0 ∧
  ∀ k target, target ≠ msg → forgeAnd F T N C (fun w => ¬ w.Chain ⟨j, σ j, t⟩) k (split t σ I msg j other target) = 1
/-- Let there be two signers or more, and let the hash separate the two views. A signature on msg counts, although some
process of each signer opened on the one request, since the copy of j opened on another view. -/
def Apart : Prop := Passing fun _ F T N C t σ I msg => ∀ j ∈ t.signers, 2 ≤ #t.signers → Separates F →
  ∀ k, forgeAnd F T N C (EachOpened t I msg) k (apart t σ I msg j) = 1
/-- A win with a further condition is a win. -/
def Wins : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C P k A, forgeAnd F T N C P k A ≤ forge F T N C k A
/-- Some evaluator passes all blocks, with a hash that separates the views. No claim says that this evaluator is correct. -/
def Met : Prop := ∃ (E : Evaluator) (F : Primitives E), (∀ table streams, E.passes (E.eval table streams)) ∧ Separates F
def Claims : Prop := Plain ∧ Split ∧ Apart ∧ Wins ∧ Met
end Graupel.Resets.Counts
