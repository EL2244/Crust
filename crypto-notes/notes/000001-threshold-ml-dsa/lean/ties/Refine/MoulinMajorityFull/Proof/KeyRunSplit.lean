import Refine.MoulinMajorityFull.Proof.LocalRuns
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
variable {G : Setup} (K : Kem)

def keyEarlyRun (d : Duty G) : Run G (Last OutputShares) := do
  setup K d
  let H ← get
  let .done κ ← early K (H.l.task.plan.party H.l.task H.l.party) | lift (halt .fail)
  let keep ← pass κ 0
  pure (.done keep)

def keyLateRun (d : Duty G) : Last OutputShares → Run G (Last Bytes)
  | .done keep => do
    let H ← get
    let e ← late K keep (serve d keep) (keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0)
    match e with | .done _ => (Last.done ·.report) <$> get | .last m => pure (.last m)
  | .last m => pure (.last m)

theorem keyRun_split (d : Duty G) : keyRun K d = keyEarlyRun K d >>= keyLateRun K d := by
  simp only [keyRun, keyEarlyRun, LawfulMonad.bind_assoc]
  congr 1; funext u; congr 1; funext H
  congr 1; funext e
  rcases e with κ | m
  · rw [LawfulMonad.bind_assoc]; simp only [pure_bind]; rfl
  · rfl
end Refine.MoulinMajorityFull
