import MoulinHelped.Model.Further
import MoulinHelped.Model.Tight
/-! # The finding of one batch is sound

`Further.OneBatch` bounds the chance that one batch beside the honest coordinator ends in an empty finding. Here the same run also tells
the key, the chosen set and the parties that missed a deadline or refused, and its finding is sound. Each blamed party is corrupt, each
dispute pair has a corrupt end, each silent party is corrupt or has missed, and at a misfit the points of the honest parties fit.
The set is any one that `Chosen` allows, so it holds an honest party. If it gives no valid task, its honest parties refuse.

Limits. The ideal parts and the differences from the protocol are those of Model/Coordinator. As there, a finding counts only under a
key that an honest party has reported, and the blame for false seeds, keys and commitments is filtered by the corrupt set. The error
term is 2^-328 for each run and 2^-146 for each key that the setup's caps allow, and no premise bounds these caps.

No claim here says that a cheater is named.
* A sound finding may list only honest parties that the cheaters made late, or that gave no answer in the first round of the batch or of
a phase. By reading, these refused a task that is not valid, at a cap of the game or with no share, but no claim fixes the cause.
* A sound finding may be a dispute pair alone, or a misfit alone. This run does not decode a misfit, so blame by decoding is left to `tight`.
Where 2f + 1 parties hold f cheaters, the honest points fit whatever their values are.
* A batch or phase that ends with no finding is no failure. False rounding that the audit misses spoils attempts in this way, also in six
rounds: one attempt of a plain batch with chance 1/2, of a packed batch with 2/3 at 8 attempts and 4/5 from 16, and a whole plain batch
of four with 1/70 (computed). Small errors always pass the audit.
* A false value in four rounds gives no finding. Here the cheaters pick the kind of each phase, so they can spoil all phases, and nothing
bounds such misses. `Fallback` bounds them for a coordinator with the rule, while all helpers are in reach, which the cheaters decide.

In the proof's run of `Blames`, one of four parties is corrupt, and it is named for a response of the wrong kind in round 1. No witness
here reaches a later round (`Witness.Beside.phase` and `Witness.Beside.blames` do, beside the whole coordinator), and no control shows an unsound finding
once a premise is dropped. -/
noncomputable section
namespace MoulinHelped.OneBatch
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Further
variable {G : Setup}

/-- The key, the chosen parties with the followed party and the size, the finding, and the parties that missed. -/
structure Told (G : Setup) where
  (key : KeyInfo) (chosen : List (Party G) × Party G × Size) (finding : Option (Finding G)) (missed : Finset (Party G))
/-- The run of `once`, with all that it tells. -/
def told (B : Cheaters G) (c : CorruptReply G → List (Party G) × Party G × Size) (n : ℕ) : Adversary G (Told G) := fun _ =>
  let p : Coordinator G _ := do let a ← askCorrupt {}; (a, ·) <$> batch (c a).1 (c a).2.1 a.key (c a).2.2 n
  (fun y => ⟨y.1.1.1.key, c y.1.1.1, y.1.1.2.1, y.1.2.missed⟩) <$>
    (p.run {}).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) B.first
/-- The task of the batch. -/
def Told.task (y : Told G) : Task G := .batch y.chosen.1.toFinset y.key y.chosen.2.2
/-- The finding is not sound on the parties of the batch. A misfit is read on the parties that go on after the commit point. -/
def Told.Unsound (y : Told G) : Prop := ∃ f ∈ y.finding, ¬ f.Sound y.key.committee G.corrupt (G.corrupt ∪ y.missed)
  (if f.misfit.isSome then y.task.afterCommit else y.task).sortedParties
/-- The chance that bad holds for a key that an honest party has reported. -/
def odds (B : Cheaters G) (c : CorruptReply G → List (Party G) × Party G × Size) (n : ℕ) (bad : Told G → Prop) : ℝ :=
  (game fun y s => pure (decide (bad y ∧ ∃ j, (j, y.key) ∈ s.reports))).chance (told B c n)

/-- `once` is this run with its finding alone. -/
def SameRun : Prop := ∀ (G : Setup) (B : Cheaters G) c n i, once B c n i = (·.finding) <$> told B c n i
/-- The finding is sound, but for the error term of the claims on blame. -/
def Sound : Prop := ∀ (G : Setup) (B : Cheaters G) c n, G.Ok → (∀ a, Chosen a.key (c a)) → odds B c n Told.Unsound ≤ Tight.blameError G
/-- The finding is sound and not empty, but for that term and 2^-22.88. -/
def Fair : Prop := ∀ (G : Setup) (B : Cheaters G) c n, G.Ok → (∀ a, Chosen a.key (c a)) →
  odds B c n (fun y => y.Unsound ∨ ∃ f ∈ y.finding, ¬ f.Nonempty) ≤ Tight.blameError G + 1 / 2 ^ (22.88 : ℝ)
/-- Under the premises, some cheaters lead a valid batch to a finding that names corrupt parties alone, with no pair and no silent party. -/
def Blames : Prop := ∃ (G : Setup) (B : Cheaters G) (c : CorruptReply G → List (Party G) × Party G × Size), G.Ok ∧ (∀ a, Chosen a.key (c a)) ∧
  ∀ n, 0 < odds B c n fun y => y.task.Ok ∧ ∃ f ∈ y.finding, f.blamed ≠ [] ∧ (∀ i ∈ f.blamed, i ∈ G.corrupt) ∧ f.silent = [] ∧ f.disputes = []
end MoulinHelped.OneBatch
