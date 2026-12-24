import MoulinHelped.Fallback.Statement
/-! # The fallback: short phases among honest holders are read rightly

The claim ties the coordinator's record of a four-round phase to Model/CorrectFast. It speaks of phases that ended with no finding
and whose holders, signers and helpers, are all honest. True means the value at 0 of the honest parties' shares. That an attempt is
accepted or short is not claimed. -/
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Correct
variable {G : Setup}

/-- The verdict on the attempt of v that the shares o give: the sum of the cells that the true test value admits. -/
def hiddenVerdict (v : Phase G) (p : Pick) (o : Party G → OutputShares) : Moulin.Fp :=
  let t := v.d.task; let x := secretOf t.parties t.f o; let d (k : ℕ) := (cut (2816, 0) (x .key - x .keyMask) k).1
  ∑ j ∈ range 120 with Admitted t.row (testShare t d p.c v.τ x) j, (x (.noise v.τ) (1 + j)).1
/-- Each signer has a run of the phase with the shares o, each helper holds its shares in a ready run of the batch, and the first
reply gives the image of the nonce at 0 of these shares for each attempt. -/
def TrueCommitments (v : Phase G) (z : GameState G) (A : Mat) (o : Party G → OutputShares) : Prop := let t := v.d.task
  (∀ j ∈ t.signers, ∃ r ∈ z.2.runs, r.party = j ∧ r.own = (v.no, o j) ∧ r.transcript.task = t ∧ v.d.past <:+ r.transcript.past) ∧
  (∀ j ∈ t.parties \ t.signers, ∃ r ∈ z.2.runs, r.party = j ∧ r.own = (v.no, o j) ∧ ∃ p, r.result = some (some p)) ∧
  ∀ τ ∈ v.attempts, ∀ k : Fin (6 * 256), (v.cw 0 (1536 * v.attempts.idxOf τ + k)).2 = imageOf A (fun n => (secretOf t.parties t.f o (.nonce τ) n).2) k
/-- Each signer has sent its four messages, and the replies are the true sums: FastPhase.Completed without its test on the returned
value, for which the true verdict stands here. -/
def Ran (b : FastPhase G) (z : GameState G) (o : Party G → OutputShares) : Prop := (∀ j ∈ b.d.task.signers, b.Sent z.2 o j) ∧
  b.r₁.sum = ∑ j ∈ b.d.task.signers, b.m₁ j + b.h₁ ∧ b.r₂.sum = ∑ j ∈ b.d.task.signers, b.m₂ j + b.h₂ ∧ b.r₃.sum = ∑ j ∈ b.d.task.signers, b.m₃ j + b.h₃
/-- The holders of v are honest, and v is not a phase of a ready batch with true commitments in which an attempt with a pick and a
verdict of 1 ran to its end, has the true response, and makes the count s positive if it is short. -/
def misread (z : GameState G) (s : ℕ) (v : Phase G) : Box.X Bool := do
  let A ← call (Box.Ora.a v.key.rho); let pk := v.key.pk A; let mu ← digest hash pk v.msg
  let l ← each 32 fun τ => (v.digits A τ).elim (pure none) (pickOffset v.d.task.row hash A mu)
  let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
  pure (decide (Disjoint v.d.task.parties G.corrupt ∧ ¬ ∃ no a o, let u := { v with no := no }
    u.Ready z A a ∧ TrueCommitments u z A o ∧ ∀ p ∈ pick v.τ, ∀ wt ∈ v.digits A v.τ, hiddenVerdict u p o = 1 →
      ∃ b : FastPhase G, b.phase = u ∧ Ran b z o ∧ u.Signs z A a o p (assemble pk wt p (v.z pick p)) (0 < s)))
/-- Under a reported key, no kept short phase is misread, but for the error of blame. -/
def CalmPhasesTrue : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → (watched fun y z => do
  let l ← y.2.short.mapM fun v => each 32 fun τ => misread z v.2 (v.1 τ)
  pure (decide ((∃ f ∈ l, ∃ τ, f τ = true) ∧ ∃ j, (j, y.1.1) ∈ z.2.reports))).chance (beside B n L) ≤ Tight.blameError G
end MoulinHelped.Fallback
