import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import Refine.MoulinHelped.Statement.Sessions
import Shared.Games.Base.Mean
import MoulinHelped.Proof.Packed.Base
/-! # The three sessions as a start, the early steps and a rest -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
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
def batchRest (d : Duty G) (key : KeyInfo) : Last (PrepResult G) → Run G (Last (OutputShares × ReadyBatch × Bytes))
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ d.share; let H ← get
    match ← late K keep (serve keep) (openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed) with
    | .last m => pure (.last m)
    | .done p => do
      let H ← get; let t := H.l.task; let j := H.l.party
      let y ← lift (hashAt "mask" [H.l.sid, MoulinHelped.pack [(false, 2816)] (MoulinMajority.ofP fun n => slot p.maskedKey (n / 256) (n % 256))])
      let x ← lift (H.padsOn t.parties y); let x₀ ← lift (H.padsOn t.parties H.l.sid)
      let keep := Function.update keep .pad (keep .pad + (x - x₀))
      let keep := Function.update keep .part (depositShare t j p keep)
      .done <$> (keep, p, ·) <$> if j ∈ t.signers then pure [] else lift (H.message { sum := keep .part })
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
end Refine.Helped
