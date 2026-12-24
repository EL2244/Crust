import Refine.MoulinMajorityFull.Proof.JoinBase
import Refine.MoulinMajorityFull.Proof.StartPass
/-! # A run on bytes, cut at its commit point

Each run is a setup, the steps before the commit point, and a rest that commits and runs the later steps. -/
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {S α β γ : Type} (K : Kem)

theorem lateP_bind (p : Role G S) (keep : OutputShares) (serve : (x : Ask) → StateT S Prg x.Ans) (x : PostCommit G α)
    (g : α → PostCommit G β) : lateP p keep serve (x >>= g) = lateP p keep serve x >>= fun
      | .done a => lateP p keep serve (g a) | .last m => pure (Last.last m) := by
  induction x with
  | done a => show lateP p keep serve (g a) = _; simp [lateP]
  | fail =>
    show StateT.lift (halt .fail) = _
    ext s; simp [lateP, halt, StateT.run_bind, StateT.run_lift]
  | ask y k ih =>
    show (do let r ← serve y; lateP p keep serve (k r >>= g)) = _
    simp only [lateP, LawfulMonad.bind_assoc, ih]
  | send m k ih =>
    show lateP p keep serve (PartySteps.send m fun r l => k r l >>= g) = _
    simp only [lateP, LawfulMonad.bind_assoc]
    congr 1; funext y
    rcases y with ⟨r, l⟩ | m'
    · simp only [LawfulMonad.bind_assoc, ih]
    · simp

theorem lateP_map (p : Role G S) (keep : OutputShares) (serve : (x : Ask) → StateT S Prg x.Ans) (x : PostCommit G α)
    (f : α → β) : lateP p keep serve (f <$> x) = lateP p keep serve x >>= fun
      | .done a => pure (Last.done (f a)) | .last m => pure (Last.last m) := by
  show lateP p keep serve (x >>= fun a => pure (f a)) = _
  rw [lateP_bind]; rfl

def reportTail : Last (Option ReadyBatch) → Run G (Last Bytes)
  | .done _ => (Last.done ·.report) <$> get
  | .last m => pure (.last m)

/-- What a key generation does after its steps before the commit point. It commits, runs the game's last steps, and gives
the report or a last message. It fails if the earlier steps ended in a last message. -/
def keyRest (d : Duty G) : Last (PrepResult G) → Run G (Last Bytes)
  | .done κ => do
    let keep ← pass κ 0
    let H ← get
    let e ← late K keep (serve d keep) (keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0)
    match e with | .done _ => (Last.done ·.report) <$> get | .last m => pure (.last m)
  | _ => lift (halt .fail)
/-- The same for a resharing of key to committee ρ, which commits with the share of the duty d. -/
def reshareRest (d : Duty G) (key : KeyInfo) (ρ : ℕ) : Last (PrepResult G) → Run G (Last Bytes)
  | .done κ => do
    let keep ← pass κ d.share
    let H ← get
    let e ← late K keep (serve d keep) (resharing H.l.task H.l.party key ρ 0)
    match e with | .done _ => (Last.done ·.report) <$> get | .last m => pure (.last m)
  | _ => lift (halt .fail)

theorem keyRun_eq (d : Duty G) : keyRun K d =
    (do setup K d; let H ← get; early K (H.l.task.plan.party H.l.task H.l.party) >>= keyRest K d) := by
  unfold keyRun; congr 1
theorem reshareRun_eq (d : Duty G) (key : KeyInfo) (ρ : ℕ) : reshareRun K d key ρ =
    (do setup K d; let H ← get; early K (H.l.task.plan.party H.l.task H.l.party) >>= reshareRest K d key ρ) := by
  unfold reshareRun; congr 1

theorem keyRest_ends (d : Duty G) (ρ : ℕ) : EndsE K (.keygen ρ) 0 d (keyRest K d) reportTail := by
  intro κ H hH
  have hk : H.l.task.slots = 0 := by rw [hH]; rfl
  simp only [keyRest, StateT.run_bind, pass_run, Here.passed_of hk, pure_bind, StateT.run_get, entered, hH]
  simp only [late, lateP_map, StateT.run_bind, LawfulMonad.bind_assoc]
  congr 1; funext p
  rcases p with ⟨_ | _, H'⟩ <;> simp [reportTail]
theorem reshareRest_ends (d : Duty G) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) :
    EndsE K (.reshare S key ρ) d.share d (reshareRest K d key ρ) reportTail := by
  intro κ H hH
  have hk : H.l.task.slots = 0 := by rw [hH]; rfl
  simp only [reshareRest, StateT.run_bind, pass_run, Here.passed_of hk, pure_bind, StateT.run_get, entered, hH]
  simp only [late, lateP_map, StateT.run_bind, LawfulMonad.bind_assoc]
  congr 1; funext p
  rcases p with ⟨_ | _, H'⟩ <;> simp [reportTail]
end Refine.MoulinMajorityFull
