import MoulinHelped.Model.CorrectFast
/-! # A finished fast online phase, beside corrupt parties that follow the protocol

`Correct.FastPhase.Completed` asks that all parties of the batch are honest. The form below also admits corrupt parties. They send what
the protocol gives on their points, and the pads of the four rounds that they share with honest signers are 0. With no corrupt party
the two forms agree. -/
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} (b : Correct.FastPhase G)

/-- Signer i forms its four messages on the points o as an honest signer with the rounds l forms its own. It may send any value at
the places of its own verdict. -/
def Obeys (i : Party G) (o : OutputShares) (l : List (Outgoing G OutputShares × Message G)) : Prop := ∃ y₁ y₂ y₃ y₄, l = [y₄, y₃, y₂, y₁] ∧
  let t := b.d.task; let u (y : Outgoing G OutputShares × Message G) := (y.1.body (additiveShares t i o)).sum
  b.m₁ i = y₁.1.shown (u y₁) ∧ b.m₂ i = y₂.1.shown (u y₂) ∧ b.m₄ i = y₄.1.shown (u y₄) ∧
    ∀ k, (b.m₃ i k).1 = (u y₃ k).1 ∧ (k % #t.signers ≠ (t.signers.sort (· ≤ ·)).idxOf i → (b.m₃ i k).2 = (u y₃ k).2)
/-- The corrupt parties of the batch hold the values of the protocol. Their points lie on the polynomials through the honest points,
their terms of the deposit are formed on these points, and their pads of the batch cancel those that honest parties share with them. -/
def OnPoints (z : GameState G) (a : PrepRun G) (o : Party G → OutputShares) : Prop := let t := b.d.task; let C := t.parties ∩ G.corrupt
  (∀ i ∈ C, (∀ x, x ≠ .part → x ≠ .pad → o i x = through G.point (((t.parties \ G.corrupt).sort (· ≤ ·)).take (t.f + 1)).toFinset o (G.point i) x) ∧
    ∃ c ∈ z.2.runs, c.own.1 = b.no ∧ ∃ p, c.result = some (some p) ∧ o i .part = depositShare t i p (o i)) ∧
  ∑ i ∈ C, o i .pad = -∑ j ∈ t.parties \ G.corrupt, (z.1.peerRun a.transcript j).elim 0 fun e => padOver j (insert j C) (z.1.own e).streams .online
/-- Each honest signer has sent its four messages, and each honest helper has deposited its term. The corrupt parties follow the
protocol. The replies are the true sums, and the verdict is 1 under the returned value of the test. -/
structure Finished (z : GameState G) (A : Mat) (pick : ℕ → Option Pick) (a : PrepRun G) (o : Party G → OutputShares) : Prop
    extends b.phase.Ready z A a where
  sent : ∀ j ∈ b.d.task.signers \ G.corrupt, b.Sent z.2 o j
  deposited : ∀ j ∈ (b.d.task.parties \ b.d.task.signers) \ G.corrupt, ∃ c ∈ z.2.runs, c.party = j ∧ c.own = (b.no, o j) ∧ ∃ p, c.result = some (some p)
  points : OnPoints b z a o
  obeys : ∀ i ∈ b.d.task.signers ∩ G.corrupt, ∃ e ∈ z.2.runs, e.transcript = ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩ ∧ Obeys b i (o i) e.log
  sums : b.r₁.sum = ∑ j ∈ b.d.task.signers, b.m₁ j + b.h₁ ∧ b.r₂.sum = ∑ j ∈ b.d.task.signers, b.m₂ j + b.h₂ ∧
    b.r₃.sum = ∑ j ∈ b.d.task.signers, b.m₃ j + b.h₃
  passes : ∑ j ∈ range 120 with Admitted b.d.task.row (b.r₂.sum ((b.phase.taken pick).idxOf b.τ)).1 j,
    (secretOf b.d.task.parties b.d.task.f o (.noise b.τ) (1 + j)).1 = 1
/-- What party j holds in a plain batch t if all parties deal as the protocol says, on the streams T and with the dithers δ. -/
def holds (t : Task G) (T : Table G) (δ : Party G → ℕ → Pair) (j : Party G) : PartyState G :=
  ⟨fun i => (T j i, T i j), fun d i => t.plan.entry t i ⟨fun l => (T i l, T l i), 0, 0⟩ d j, δ j⟩
/-- The true public part of the nonce in a plain batch a: the sum of the messages of all rounding parties in round 3, plus the rounding of
the values that the batch opened. The honest parties hold what the protocol gives on some streams, and a corrupt rounding party sends
what the protocol gives on the same streams, with the dither 0. -/
def TruePartBeside (v : Correct.Phase G) (z : GameState G) (a : PrepRun G) : Prop :=
  let d := a.transcript; let t := d.task; let r := rounded v.d.task ((v.told v.τ).getD 0) 0
  t.slots = 0 ∧ ∃ T δ, (∀ j, ∀ e ∈ z.1.peerRun d j, z.1.own e = holds t T δ j) ∧ (∀ i ∈ G.corrupt, δ i = 0) ∧
    v.pub = both (fun k => Correct.roundedSum z.1 d v.τ k + ∑ i ∈ t.rounders ∩ G.corrupt,
      (t.plan.roundingMessage t i (holds t T δ i) (2816 * Correct.roundingPair d v.τ + k)).2) + (modq r.1, modq r.2)
end MoulinHelped.Threshold
