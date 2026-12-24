import MoulinHelped.Fallback.Statement
/-! # The fallback: the log is tied to findings and to the stock verifier

The rule reads the log alone. These claims say that the log's entries stand for the kept phases, for the failed sets and for
signatures that the stock verifier accepts. Fallback/Calm says that short phases among honest holders are read rightly. The flag
linked of an entry is the cheaters' word. The message, kind, attempts and helpers of a phase with a finding stand under no claim. The
count of signatures repeats the coordinator's own program. Fallback/Apart says that no record with an attempt is kept twice. No claim ties the record of a short phase with a corrupt signer or helper
to a run. Fallback/Spent ties the sum of the log's attempts to the count of the game. -/
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Correct
variable {G : Setup}

/-- The phases of the log that meet P, as message, number of attempts, signatures and number of helpers. -/
def entries (P : Spent → Bool) (l : Log) : List (Bytes × ℕ × ℕ × ℕ) := (l.filter P).map fun x => (x.msg, x.attempts, x.signatures, x.helpers)
/-- The same values of kept phases. -/
def kept (l : List ((ℕ → Phase G) × ℕ)) : List (Bytes × ℕ × ℕ × ℕ) :=
  l.map fun v => ((v.1 0).msg, (v.1 0).attempts.length, v.2, #((v.1 0).d.task.parties \ (v.1 0).d.task.signers))
/-- Each phase with no finding is kept, under the coordinator's key. A phase with a finding counts no signature, and there are no
more such phases than failed sets. -/
def Tied (key : KeyInfo) (failed : ℕ) (M : Memory G) : Prop :=
  kept M.ended = entries (fun x => ¬ x.four ∧ ¬ x.finding) M.log ∧ kept M.short = entries (fun x => x.four ∧ ¬ x.finding) M.log ∧
  (∀ v ∈ M.ended ++ M.short, (v.1 0).key = key) ∧ (∀ x ∈ entries (·.finding) M.log, x.2.2.1 = 0) ∧ (entries (·.finding) M.log).length ≤ failed
def LogTied : Prop := ∀ (G : Setup) (B : Cheaters G) n L, (watched fun y _ => pure (decide ¬ Tied y.1.1 y.1.2.2.1.length y.2)).chance (beside B n L) = 0
/-- The number of attempts that v takes (Phase.taken) whose signature the stock verifier accepts on the message of v, with at most
55 hints. -/
def verified (v : ℕ → Phase G) : Box.X ℕ := do
  let A ← call (Box.Ora.a (v 0).key.rho); let mu ← digest hash ((v 0).key.pk A) (v 0).msg
  let l ← each 32 fun τ => ((v 0).digits A τ).elim (pure none) (pickOffset (v 0).d.task.row hash A mu)
  let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
  let ok ← each 32 fun τ => match pick τ, (v 0).digits A τ with
    | some p, some wt => KeyOnly.accepts hash 55 ((v 0).key.pk A) (v 0).msg (assemble ((v 0).key.pk A) wt p ((v τ).z pick p))
    | _, _ => pure False
  pure (((v 0).taken pick).countP fun τ => ∃ h : τ < 32, ok ⟨τ, h⟩)
/-- Each kept phase of either kind counts exactly that many signatures. -/
def CountsVerified : Prop := ∀ (G : Setup) (B : Cheaters G) n L, (watched fun y _ => do
  let l ← (y.2.ended ++ y.2.short).mapM fun v => (fun k => decide (k ≠ v.2)) <$> verified v.1
  pure (decide (true ∈ l))).chance (beside B n L) = 0
end MoulinHelped.Fallback
