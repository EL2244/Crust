import Refine.MoulinCore.Proof.Encode.Math
import Refine.MoulinCore.Proof.Field.Fp
import Refine.MoulinCore.Proof.Field.Fq
import Refine.MoulinCore.Proof.Fips.BitsMath
import Refine.MoulinCore.Proof.Stream.Kept
import Refine.MoulinMajority.Statement.Sessions
import Shared.Games.Base.Mean
/-! # The three sessions as a start, the early steps and a rest -/
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {α β γ : Type} (K : Kem)

theorem late_bind (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans) (x : PostCommit G α) (g : α → PostCommit G β) :
    late K keep serve (x >>= g) = late K keep serve x >>= fun | .done a => late K keep serve (g a) | .last m => pure (Last.last m) := by
  induction x with
  | done a => show late K keep serve (g a) = _; simp [late]
  | fail => show late K keep serve .fail = _; ext s; rfl
  | ask y k ih =>
    show (do let r ← serve y; late K keep serve (k r >>= g)) = _
    simp only [late, LawfulMonad.bind_assoc, ih]
  | send m k ih =>
    show late K keep serve (PartySteps.send m fun r l => k r l >>= g) = _
    simp only [late, LawfulMonad.bind_assoc]
    congr 1; funext y
    rcases y with ⟨r, l⟩ | m'
    · simp only [Here.onward, ih]
    · simp [Here.onward]
theorem late_map (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans) (x : PostCommit G α) (f : α → β) :
    late K keep serve (f <$> x) = late K keep serve x >>= fun | .done a => pure (Last.done (f a)) | .last m => pure (Last.last m) := by
  show late K keep serve (x >>= fun a => pure (f a)) = _
  rw [late_bind]; rfl

def keyRest : Last (PrepResult G) → Run G (Last Unit)
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ 0; let H ← get
    late K keep (serve keep) (keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0)
def batchRest (d : Duty G) (key : KeyInfo) : Last (PrepResult G) → Run G (Last (OutputShares × ReadyBatch))
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ d.share; let H ← get
    late K keep (serve keep) ((keep, ·) <$> openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed)
def reshareRest (d : Duty G) (key : KeyInfo) (ρ : ℕ) : Last (PrepResult G) → Run G (Last Unit)
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ d.share; let H ← get
    late K keep (serve keep) (resharing H.l.task H.l.party key ρ 0)
theorem keyRun_eq (d : Duty G) : keyRun K d = startRun K d (keyRest K) := by
  unfold keyRun; congr 1
theorem batchRun_eq (d : Duty G) (key : KeyInfo) : batchRun K d key = startRun K d (batchRest K d key) := by
  unfold batchRun; congr 1
theorem reshareRun_eq (d : Duty G) (key : KeyInfo) (ρ : ℕ) : reshareRun K d key ρ = startRun K d (reshareRest K d key ρ) := by
  unfold reshareRun; congr 1
end Refine.Moulin
