import LateApproval.Proof.Plan
import LateApproval.Proof.Games
import MoulinTables.Proof.Two.Plan

/-! # The steps for two rounds -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Counts GoodKey Spread kept late keyed)
open MoulinTables.Two
open MoulinCores (bits smoothFactor)

/-- The simulator, beside the signer with rules. -/
abbrev ruledSim (p : Profile) (N : Counts) : Sparing (ruled p N) :=
  { Sim := Sim p, Side := Side, start := {}, step := simulate, fix := fun s o => pure (writes s o) }
variable {p : Profile}
/-- The record of the signer holds a list on the message with a pass. -/
def excused (s : Option (Seen₂ p × Vault p)) (msg : Bytes) (_ : High) : Prop := ∃ t ∈ s, Passed t.1 msg
/-- A caller of the vault that names a win, a message and a commitment. -/
abbrev Caller (p : Profile) := Prog (Ask p) Ask.Shown (Prop × Bytes × High)

/-- The rules never refuse, bad keys and matrices are paid for, and so is a guess of a coin. -/
def StepRules : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → A.Calls h m → let N : Counts := ⟨Q, 32 * m + 1⟩
  Pr (but C C' Q Released A) ≤ bits 217 + bits 300 + 32 * m * bits 512 + Pr (strictAll (ruled p N) N.caps excused (Prod.fst <$> around C C' Q A))
/-- From the signer on fresh values to the late game. The signer is never valid under a key that is not good. -/
def StepTrack : Prop := ∀ (p : Profile) (N : Counts) ball (key : Key) (D : Caller p), p.Ok →
  let real := Run.odds (R := Ask.Shown) ⟨_, detached (ruled p N) N.caps ball key, (some ({}, {}), 0),
    fun r => r.1.1 ∧ (ruled p N).valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2⟩ D
  (GoodKey key → real ≤ smoothFactor ^ N.tries * (kept (late N ball key.pub (keyed p.form key.2)) {}).odds (unreleased (D.via Ask.prog))) ∧
  (¬ GoodKey key → real = 0)
/-- The simulator for any form is at most that of the statement. -/
def StepAlike : Prop := ∀ (p : Profile) (N : Counts) ball (k : Public) (D : Caller p), p.Ok → Spread k.1.2 →
  Run.odds ⟨_, veiled (spare (F := flagged p.form) Prod.snd N ball k), some {}, Unwritten⟩ (D.via Ask.prog) ≤
    Run.odds (R := Ask.Shown) ⟨_, spared N.caps (ruledSim p N) ball k, ({}, 0, []), fun r => r.1.1 ∧ r.1.2 ∉ r.2.2.2⟩ D
/-- The steps of the simulator are short, and its attempts fit. -/
def StepFits : Prop := ∀ (p : Profile) (N : Counts), p.Ok → (∀ k x (s : Sim p), (simulate k x s).Calls (fun _ => true) 272) ∧
  ∀ (k : Public) x (s : Sim p), Spread k.1.2 → Only N.caps.Fit (simulate k x s)

end LateApproval.Two
