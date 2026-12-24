import MoulinHelped.Model.Correct
/-! Correctness of the online phase in four rounds. All parties of the batch are honest, each helper has deposited its
term, and the coordinator returns the true sums. Then an attempt that passes the test gives the true response, and the
rounding is right. -/
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Correct
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

/-- The phase as the coordinator sees it: the replies, and the messages of each signer, and the coordinator's own values. -/
structure FastPhase (G : Setup) where
  (no : ℕ) (key : KeyInfo) (d : Transcript G) (τ : ℕ) (told : ℕ → Option (ℕ → Moulin.Fp)) (pub : Both Fq) (r₁ r₂ r₃ : Broadcast G)
  (m₁ m₂ m₃ m₄ : Party G → Vals) (h₁ h₂ h₃ h₄ : Vals)
variable (b : FastPhase G)
/-- The coordinator takes the commitment from the first reply and keeps each attempt with a pick. It reads the last sum as
an integer and reduces it modulo q. -/
def FastPhase.phase : Phase G := ⟨b.no, b.key, b.d, b.τ, b.told, 0, 0, 0, fun _ => b.r₁.sum, fun _ _ => (1, 0),
  fun _ => ofQ fun k => ((∑ j ∈ b.d.task.signers, b.m₄ j + b.h₄) k).1.val, b.pub⟩
/-- The message m left in the round y on the transcript d, under the pad among the signers and no other. -/
def Padded (s : State G) (j : Party G) (o : OutputShares) (d : Transcript G) (y : Outgoing G OutputShares × Message G) (m : Vals) : Prop :=
  ∃ v ∈ s.fast.pads.lookup d, y.2.sum = m ∧ m = y.1.shown ((y.1.body (additiveShares d.task j o)).sum + v j)
/-- What the coordinator holds: the sum of the helpers' terms. -/
def FastPhase.coordinator (o : Party G → OutputShares) : OutputShares := fun x => if x = .part then ∑ j ∈ b.d.task.parties \ b.d.task.signers, o j .part else 0
/-- An honest signer holds its shares and has sent all its messages, and the coordinator formed its values as a signer
does. The last round has no reply, so it still waits. -/
def FastPhase.Sent (s : State G) (o : Party G → OutputShares) (j : Party G) : Prop := ∃ c a k, s.runs[c]? = some a ∧ (c, k) ∈ s.fast.waits ∧ a.party = j ∧
  a.own = (b.no, o j) ∧ a.transcript = ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩ ∧ ∃ y₁ y₂ y₃ y₄, a.log = [y₄, y₃, y₂, y₁] ∧
    Padded s j (o j) b.d y₁ (b.m₁ j) ∧ Padded s j (o j) ⟨b.d.task, b.r₁ :: b.d.past⟩ y₂ (b.m₂ j) ∧
    Padded s j (o j) ⟨b.d.task, b.r₂ :: b.r₁ :: b.d.past⟩ y₃ (b.m₃ j) ∧ Padded s j (o j) a.transcript y₄ (b.m₄ j) ∧
    [b.h₁, b.h₂, b.h₃, b.h₄] = [y₁, y₂, y₃, y₄].map fun y => (y.1.body (b.coordinator o)).sum
/-- The parties of the batch are honest, the replies are the true sums, and the verdict is 1 under the returned value of
the test. -/
structure FastPhase.Completed (z : GameState G) (A : Mat) (pick : ℕ → Option Pick) (a : PrepRun G) (o : Party G → OutputShares) : Prop
    extends b.phase.Ready z A a where
  honest : Disjoint b.d.task.parties G.corrupt
  sent : ∀ j ∈ b.d.task.signers, b.Sent z.2 o j
  deposited : ∀ j ∈ b.d.task.parties \ b.d.task.signers, ∃ c ∈ z.2.runs, c.party = j ∧ c.own = (b.no, o j) ∧ ∃ p, c.result = some (some p)
  sums : b.r₁.sum = ∑ j ∈ b.d.task.signers, b.m₁ j + b.h₁ ∧ b.r₂.sum = ∑ j ∈ b.d.task.signers, b.m₂ j + b.h₂ ∧
    b.r₃.sum = ∑ j ∈ b.d.task.signers, b.m₃ j + b.h₃
  passes : ∑ j ∈ range 120 with Admitted b.d.task.row (b.r₂.sum ((b.phase.taken pick).idxOf b.τ)).1 j,
    (secretOf b.d.task.parties b.d.task.f o (.noise b.τ) (1 + j)).1 = 1
/-- For every adversary, such a phase gives the true response and a right rounding, but for the errors of the check and of
key consistency. -/
def Sums : Prop := ∀ (G : Setup) (A : Adversary G (FastPhase G)), G.Ok →
  (watched fun b => fails b.phase b.Completed b.phase.Signs).chance A ≤ 2 * checkError G + G.maxKeys / 2 ^ 146 ∧
  (watched fun b => fails b.phase b.Completed b.phase.Lifts).chance A ≤ checkError G
end MoulinHelped.Correct
