import Common.Threshold.Refused.Statement.Deaf
import Common.Threshold.Statement.Rounds.Evidence
/-! # Sessions of several rounds: commands to reshare in runs of other coordinators

Each goal of Threshold/Rounds counts only if its task is safe, which asks that the key is protected at level 0 and that
each holding from which a machine was told to move it is fit. The cheaters may step each run of another coordinator. So
one command there, which names the key with an old committee that is not borne, ends all goals on this key, also if the
scheme ignores the command. By reading, a command to a member toward a committee that is not borne ends the protection of its
holding too. Here the goals are read on the log in which each command to reshare in such a run names a void committee
(Statement/Deaf). If neither the steps nor the model's rules read the old committee (Deaf), the same cheaters, with the
void committee written into these commands, reach the goal in the game as it stands with the same chance. They keep their
state, their name and their counts, and they evaluate the coordinator's rule link once for each step.

Limits.
* The gain needs a model that bears the empty set in the void committee, as static and adaptive models do. In another model
  each such command that names the key, with a label at which it is not borne, ends safety on this log, so the loss stays
  and is wider.
* Commands in the coordinator's own runs stay as they are, since the coordinator sends them on tasks that the cheaters pick,
  and they still lose the key. By reading, the coordinators of the votes and of the charges send none, which no claim
  states.
* A coordinator's rule for excuses reads this log too. One ignored command can still excuse each party, an excuse can be
  gained, and the excuse movedAway never holds. So this suits schemes that have no resharing and coordinators with no
  excuses. A task still counts only if its committees bear their unclean parties. By reading, a lower bound on served
  sessions can say less on this log.
* That the goals on this log are won at least as often is stated for safety alone, on logs. No claim gives the bounds as
  they stand from the new ones, and no control shows a gain in chance.
* Not restated here: Votes.Meet and MeetRandom, Evidence.Meet, the lower bounds on served sessions, the
  cost of the reduction for framing, the toys in the shape of FROST and ROAST, the toy with key generation and resharing,
  the forms Claims and public blame. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (own : ℕ → Prop)

/-- The input of a run, voided unless own holds of the run. -/
def voidedAway (run : ℕ) (x : Command τ ⊕ S.In) : Command τ ⊕ S.In := if own run then x else voided x
def Log.voidedAway (w : Log S) : Log S := ⟨w.pub, w.events.map fun
  | .step i run x out notes => .step i run (Threshold.voidedAway own run x) out notes
  | e => e⟩
/-- One move for each move. -/
def swapAway : (x : Move S) → Prog (Move S) Move.Reply x.Reply
  | .step i run x => call (Move.step i run (voidedAway own run x))
  | x => call x
namespace Rounds
variable (K : Coordinator S) (B : Cheaters S)
/-- The cheaters behind the swap, in the runs of other coordinators. -/
def Cheaters.swapped : Cheaters S := { B with
  pick l s := (B.pick l s).via (swapAway (K.link · = B.name))
  answer ask s := (B.answer ask s).via (swapAway (K.link · = B.name)) }
/-- The goal, read on the log with the commands in runs of other coordinators voided. -/
def Coordinator.away (win : ℕ → Goal S (List (Record S))) : ℕ → Goal S (List (Record S)) := fun s l g =>
  win s l { g with log := g.log.voidedAway (K.link · = s) }
end Rounds

namespace Refused.Rounds
open Threshold.Rounds Threshold.Witness
/-- **The chance on that log is the chance of the cheaters behind the swap**, under Deaf, for each coordinator and goal. With the
coordinator they keep each bound on moves of a kind that does not read the old committee. -/
def Exact : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (K : Coordinator S)
  (B : Cheaters S) (n : ℕ),
  (M.Deaf → ∀ (E : Env O RO) C win, K.adv B M E C n (K.away win) = K.adv (B.swapped K) M E C n win) ∧
  ∀ kind m x, (∀ i run y, kind (.step i run (voided y)) = kind (.step i run y)) →
    (K.beside B n x).Calls kind m → (K.beside (B.swapped K) n x).Calls kind m
/-- **Safety on that log.** Let the model bear the empty set in a committee with no party and threshold 1. A safe task stays safe, and one more command to reshare with no note, in a run of
another coordinator, keeps it safe. In the game as it stands, such a command ends safety if it names the key of the task
with an old committee that is not borne. -/
def Safe : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (own : ℕ → Prop) (w : Log S)
  (t : Task τ), (∀ l, M.tolerates ⟨1, ∅, l⟩ ∅) →
  (t.Safe M w → t.Safe M (w.voidedAway own)) ∧ ∀ i run h new aux o,
    let w' := w.add (.step i run (.inl (.reshare h new aux)) o [])
    (¬ own run → t.Safe M (w.voidedAway own) → t.Safe M (w'.voidedAway own)) ∧
    ∀ x ∈ t.old, h.key = x.1.key → ¬ M.Fit w' h → ¬ t.Safe M w'
/-- The votes under adaptive corruption of T - 1 members, with no rule on steps, meet the premises on the model. -/
def Met : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes) π s,
  let M : Model (votes (Γ := Γ) code π) := .adaptive fun c => c.T - 1
  Votes.Open M s ∧ M.Deaf ∧ ∀ l, M.tolerates ⟨1, ∅, l⟩ ∅
/-- **The votes over ML-DSA-65**, as in Votes.Mldsa, for each model whose rules do not read the old committee. -/
def VotesMldsa : Prop := ∀ (full : Bool) (p N : ℕ) (code : Ballot N → Bytes) (π a L B M C n s h),
  let K := Votes.coordinator (Γ := World.rom.mldsa full Stock.key p 55) code π a L
  let e : ℝ := N * (1 / 2 ^ 204 + 0.98 ^ (p * L))
  h + (2 * p + 4) * (N + 2 * s + 1) ≤ 2 ^ 80 → Votes.Open M B.name → M.Deaf → Votes.Spends (K.beside B n) s h →
  K.adv B M World.rom.env C n (K.away (K.stalled M {})) ≤ e ∧ K.adv B M World.rom.env C n (K.away (K.framed M 1)) ≤ e ∧
    K.adv B M World.rom.env C n (K.away (K.unexplained M {} 1)) ≤ e
/-- **The charges over ML-DSA-65**, as in the first clause of Evidence.Mldsa. The reduction runs the cheaters behind the swap. -/
def ChargesMldsa : Prop := ∀ (full : Bool) (p N : ℕ) (code : ℕ × Ballot N → Bytes) auth C n (s h : ℕ) B,
  let Γ := World.rom.mldsa full Stock.key p 55; let K := Evidence.coordinator (Γ := Γ) code id auth
  let e : ℝ := N * (1 / 2 ^ 204 + 0.98 ^ p); let M := Model.adaptive fun c => c.T - 1; let E := World.rom.env
  h + (2 * p + 4) * (N + 2 * s + 1) ≤ 2 ^ 80 → Injective code → Votes.Spends (K.beside B n) s h →
  K.adv B M E C n (K.away (K.framed M 1)) ≤ ∑ j ∈ univ \ C, Γ.euf E (Evidence.toEuf M C (K.beside (B.swapped K) n) j) + e ∧
    K.adv B M E C n (K.away (K.stalled M {})) ≤ e ∧ K.adv B M E C n (K.away (K.unexplained M {} 1)) ≤ e
end Refused.Rounds
end Common.Threshold
