import MoulinHelped.Live.Coordinator
import MoulinHelped.Model.CorrectFast
/-! # Liveness of helped Moulin: the signatures that the coordinator forms

After its last batch the coordinator forms, from what it saw of each session and with calls of the oracles alone, a
signature for each try that the session took, and asks the stock verifier. The event of liveness is that it forms no
valid signature under its key. -/
open MoulinMajority
open Moulin MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- One signature of the coordinator: the session as Model/Correct reads it, the batch's rid, the parties' run numbers,
the challenge, the opened test value, the response, the signature, and whether the stock verifier accepts it. -/
structure Outcome (G : Setup) where
  (phase : Phase G) (sid : Option (SessionId G)) (runs : Party G → ℕ) (c : Chal) (test : Fp) (z : Vec 5 Fq) (sig : Sig) (valid : Bool)

variable (b : BatchRecord G)
/-- The transcript of the batch up to the commit point. -/
def BatchRecord.transcript : Transcript G := ⟨b.task, (b.rounds.rounds.map (·.2.broadcast)).reverse⟩
/-- The transcript of the batch once it is ready. -/
def BatchRecord.ready : Transcript G := ⟨b.transcript.afterCommit.task, (b.opening.dropLast.map (·.view.broadcast)).reverse ++ b.transcript.afterCommit.past⟩
/-- The public part of the nonce of attempt τ, in a batch without packing. -/
def BatchRecord.publicNonce (τ : ℕ) : Both Fq := let r := rounded b.task ((b.revealed τ).getD 0) 0
  both (fun k => b.rounds.roundingSum b.task (2816 * roundingPair b.transcript τ + k)) + (modq r.1, modq r.2)

variable (w : SessionRecord G)
/-- Round n of the session, from 0. -/
def SessionRecord.round (n : ℕ) : RoundSeen G := w.seen.getD n ⟨fun _ => {}, {}, none⟩
/-- A short session as Model/CorrectFast reads it, at attempt τ. -/
def SessionRecord.short (τ : ℕ) : Correct.FastPhase G := let m (n j) := ((w.round n).messages j).sum; let h (n) := (w.round n).fitted.getD 0 0
  ⟨0, w.ready.key, ⟨w.batch.ready.task, { request := (w.attempts, w.msg), fast := true } :: w.batch.ready.past⟩, τ, w.batch.revealed, w.batch.publicNonce τ,
    (w.round 0).view.broadcast, (w.round 1).view.broadcast, (w.round 2).view.broadcast, m 0, m 1, m 2, m 3, h 0, h 1, h 2, h 3⟩
/-- The session as Model/Correct reads it, at attempt τ. -/
def SessionRecord.phase (τ : ℕ) : Phase G := if w.fast then (w.short τ).phase else
  ⟨0, w.ready.key, ⟨w.batch.ready.task, { request := (w.attempts, w.msg) } :: w.batch.ready.past⟩, τ, w.batch.revealed,
    fun j => ((w.round 1).messages j).toCoordinator, fun j => ((w.round 4).messages j).entry j, fun j => ((w.round 5).messages j).toCoordinator,
    (w.round 1).fitted.getD 0, (w.round 4).fitted.getD 0, (w.round 5).fitted.getD 0, w.batch.publicNonce τ⟩
/-- The signature of each attempt that six rounds accepted, or that has a pick in four rounds, formed as in Model/Correct. -/
def SessionRecord.outcomes : X (List (Outcome G)) := do
  let v := w.phase 0
  let A ← call (Ora.a v.key.rho); let pk := v.key.pk A; let mu ← digest hash pk v.msg
  let l ← each 32 fun τ => (v.digits A τ).elim (pure none) (pickOffset v.d.task.row hash A mu)
  let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
  let live := v.attempts.filter (pick · ≠ none)
  let gv (τ : ℕ) : Fp := ((if w.fast then (w.round 1).view.broadcast.sum else (w.round 3).fitted.getD 0 0) (live.idxOf τ)).1
  let outs ← (v.taken pick).mapM fun τ => match pick τ, v.digits A τ with
    | some p, some wt => do
      let σ := Correct.assemble pk wt p ((w.phase τ).z pick p); let ok ← KeyOnly.accepts hash 55 pk v.msg σ
      pure (some ⟨w.phase τ, w.batch.transcript.sid, w.runs, p.c, gv τ, (w.phase τ).z pick p, σ, decide ok⟩)
    | _, _ => pure none
  pure (outs.filterMap id)

/-- Some outcome is valid under the coordinator's key. -/
def Signed (y : RunSummary G × List (Outcome G)) : Prop := ∃ o ∈ y.2, o.valid = true ∧ o.phase.key = y.1.1
end MoulinHelped.Live
