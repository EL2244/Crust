import MoulinMajority.Sealed.Identify.Checked
import MoulinMajority.Sealed.Identify.Proof.BatchPlan
/-! # The steps of the proof that a batch is checked -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V}

/-- Each honest party of the session has a run that holds h. -/
def HoldsAt (w : World G) (d : Transcript G) (h : Party G → PartyState G) : Prop :=
  ∀ j ∈ d.task.parties \ G.corrupt, ∃ a ∈ w.runs, a.party = j ∧ a.transcript.sid = d.sid ∧ w.own a = h j
def unsound (z : GameState G) : Prop := ∃ d h o, SitsAt z d h o ∧ HoldsAt z.1 d h ∧ ¬ (CheckedOn d h (secretOf d.task.signers d.task.f o) ∧ TestedOn d (toldOf d))
def CheckedBelow : Prop := ∀ (G : Setup) (α : Type) (A : Adversary G α), G.Ok → (gameOn fun _ z => pure (decide (unsound z))).chance A ≤ checkError G
/-- The run in the game of each honest helper holds what its process holds. -/
def Helps (w : Core.Both D) (t : Task G) (c : Party G → ℕ) : Prop := ∀ j ∈ (t.parties \ t.signers) \ G.corrupt, ∀ b ∈ (w.S.desk j).procs (c j), ∀ root,
  w.B.roots.lookup b.rid = some (t, root) → ∃ e ∈ b.memory.batch, ∃ a ∈ w.z.1.runs, a.party = j ∧ a.transcript.sid = some (Core.sidOf t root b.rid) ∧ w.z.1.own a = e.own
def Outcome.Aided (pub : List KeyInfo) (q : Party G → Desk G V) : Outcome G → Prop
  | .load .. => True
  | .phase t c .. => Stands pub q t c ∧ Helped q t c
def LogHelped : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M (v : Gains), G.Ok → Reads D dec → Grows v →
  v.Bounds Threshold.Move.isOracle (B.kept dec n) → Common.Sends Threshold.Move.isOracle (B.kept dec n) M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (∃ e ∈ y.1.2, ¬ e.Aided g.log.pub.1 fun i => (g.state i).2)) (B.kept dec n) ≤
    v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512)
end MoulinMajority.Sealed.Identify
