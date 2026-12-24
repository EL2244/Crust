import MoulinMajority.Sealed.Identify.BatchForms
/-! # Identification under the sealed layer: the checked relations of a batch hold on the values through honest points

A batch deals random values, opens relations on them untested, and tests all of them at once before the commit point. `Identify/Batch` says that the values after the commit point
have the form of some outputs of the program. This file reads them from the values through the points that honest parties held. Beside at most f cheaters in each committee, who may deal, round and sign, and within the budget:
if live processes of all honest signers stand on one hash after the commit point and, in a packed batch, processes of all honest helpers have sent the echo that commits, then the points that
these processes held fit their degree in both deals, each checked relation is true on the values through these points, and the values at 0 after the commit point are the outputs of the
program on these values, modulo P. This is `World.Sound` of `Model/Steps` on the machines. So a false product does not pass. In each batch these values are the dealt values as the
coordinator's relays or sums shift them. In a packed batch they also hold the shares that it returns, on which most relations are weighed. The reply to round 3 passes
the tests of the parties on squares and on the audited set, and the public outputs are those that the program reveals, so in a plain batch an attempt is void only where the program voids it. `EndsChecked` says the same of the batch
of each phase in the coordinator's log.

Limits. The claim is about the form of the computation and not about chances: it does not say that the dealt values are uniform or hidden from the cheaters, and it gives no chance that an
attempt is accepted. Outputs modulo q and the rounding messages are outside, so false rounding that the audit misses is not excluded. The relations are those on the replies of the least honest signer.
A false relay or sum that fits shifts a dealt value, in plain and in packed batches, and in a packed batch the other root flips a sign: both pass, so the outputs are no function of the deal alone. That the program voids an attempt only if both
mask candidates are at least P is read from `Model/Program` and is no claim here, and no chance of a void attempt is given. That a packed batch which stands has committed helpers is a premise of `BatchChecked`.
A load with no phase is not covered. One session outside the budget voids the event. At 128 machines, 2^56 steps, 2^64 runs and 2^128 calls the term 2^-329 for each run does not lead:
`BatchFigures` of `Identify/BatchForms` has the classical figures of the same terms, 2^-193 for any adversary and 2^-129 for the log.
`Witness/CheckedStatement` has a plain run that is checked, and a control on the outputs alone. No packed batch has a run under the layer, so no run has helpers. The other limits are those of `Identify/Batch`. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (Room)
variable {G : Setup} {V α : Type} {D : Form G V}

/-- On the replies d, where party j holds h j: the honest points of both deals fit their degree, each checked relation is true on the values v
through these points, and x holds the outputs of the program on v, modulo P. The key, the pads and the wide mask are not outputs of the program. The values v are dealt values as relays or
sums shift them. In a packed batch v also holds returned shares, and the last 16 kept values modulo q are outside the test of degree. -/
def CheckedOn (d : Transcript G) (h : Party G → PartyState G) (x : OutputShares) : Prop := let t := d.task
  let Gives (out : Outputs Affine) (v : Dealt) := ∀ u, u ≠ .key → u ≠ .pad → u ≠ .wideMask → ∀ k, (x u k).1 = out.shared u k v
  if t.slots = 0 then
    let p (b : Bool) (j : Party G) := t.plan.points t j (h j) b; let v : Dealt := fun b n => (through G.point (t.core b) (p b) 0 n).1
    (∀ b, ∃ c, ∀ j ∈ t.holders b, j ∉ G.corrupt → p b j = curve t.f c (G.point j)) ∧ ∃ y ∈ t.plan.trace d, MoulinMajority.Met v y.2.1 ∧ Gives y.1 v
  else let p (b : Bool) (j : Party G) := Packed.points t j (h j) b
    Packed.Sound d p ∧ Gives (Packed.outs t d.reply) (Packed.values t p)
/-- The reply to round 3 passes the tests of the parties, and told holds the outputs that the program reveals. In a packed batch the relations test the squares. -/
def TestedOn (d : Transcript G) (told : ℕ → Option (ℕ → Fp)) : Prop := let t := d.task; let r := d.reply 3
  r.audited.card = t.audits ∧ r.audited ⊆ range t.candidates ∧
  if t.slots = 0 then (∀ n < t.plan.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ ∀ y ∈ t.plan.trace d, told = y.1.revealed
  else told = (Packed.outs t d.reply).revealed
variable (q : Party G → Desk G V) (t : Task G) (c : Party G → ℕ)
/-- The processes c of the honest helpers of a packed batch have sent the echo that commits, under the identifier of the signers. -/
def Helped : Prop := ∀ j ∈ (t.parties \ t.signers) \ G.corrupt, ∃ b ∈ (q j).procs (c j), b.t = t ∧ commits b.memory ∧
  ∀ i ∈ t.signers \ G.corrupt, ∀ a ∈ (q i).procs (c i), b.rid = a.rid
/-- The same on the machines: the replies of the least honest signer, what each process held at its commit point, the values at 0 after it, and the public outputs. -/
def Checked : Prop := let d := ((honest t.signers).head?.bind (early' q c)).elim ⟨t, []⟩ (·.transcript)
  CheckedOn d (fun j => (early' q c j).elim ⟨0, 0, 0⟩ (·.own)) (whole q t c) ∧ TestedOn d (toldAt q t c)
/-- The chance that a batch stands with its helpers and is not checked, within the budget. -/
def unchecked (A : Threshold.Adversary (layered D) α) : ℝ := (model D).adv (.random (Oracle.law G)) G.corrupt (fun _ g => let q (i : Party G) := (g.state i).2
  pure ((∃ t c, Stands g.log.pub.1 q t c ∧ Helped q t c ∧ ¬ Checked q t c) ∧ Budget g.log)) A

/-- The bound for any adversary with gains v. -/
def BatchChecked : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Threshold.Adversary (layered D) α) n₀ M₀ S₀ M (v : Gains), G.Ok →
  Room D.driver n₀ M₀ S₀ M → Grows v → v.Bounds Threshold.Move.isOracle A → Common.Sends Threshold.Move.isOracle A M → let e := n₀ + own G M
  Near (unchecked A) (checkError G) (rootTerm v G e M) (addedTerm v G e M)
/-- The bound for a classical adversary with q calls. -/
def BatchCheckedClassical : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Threshold.Adversary (layered D) α) n₀ M₀ S₀ M q, G.Ok → Room D.driver n₀ M₀ S₀ M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) q) → Common.Sends Threshold.Move.isOracle A M → unchecked A ≤ checkError G + addedTerm (.counted q) G (n₀ + own G M) M
/-- The bound for q calls in superposition, in d layers, and h classical calls. -/
def BatchCheckedQuantum : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply α) n₀ M₀ S₀ M q d h,
  G.Ok → Room D.driver n₀ M₀ S₀ M → A.Caps Threshold.Move.isOracle 1 q d h → Common.Sends Threshold.Move.isOracle A.shadow M →
  let v := Gains.quantum q d h; let c := n₀ + own G M
  Near (unchecked A.shadow) (checkError G) (rootTerm v G c M) (addedTerm v G c M)
/-- The batch of a phase stands with its helpers, and is checked. -/
def Outcome.Checked (pub : List KeyInfo) : Outcome G → Prop
  | .load .. => True
  | .phase t c .. => Stands pub q t c ∧ Helped q t c ∧ Identify.Checked q t c
/-- Some phase of the log is not so, within the budget. -/
def offCheck : Goal (layered D) (Logged G) := fun y g => pure ((∃ x ∈ y.1.2, ¬ x.Checked (fun i => (g.state i).2) g.log.pub.1) ∧ Budget g.log)
/-- Beside the coordinator, each phase with no finding runs on a checked batch. -/
def EndsChecked : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n n₀ M₀ S₀ M (v : Gains), G.Ok →
  Room D.driver n₀ M₀ S₀ M → Reads D dec → Grows v → v.Bounds Threshold.Move.isOracle (B.kept dec n) →
  Common.Sends Threshold.Move.isOracle (B.kept dec n) M → let e := n₀ + own G M
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt offCheck (B.kept dec n))
    (checkError G + v.collide 1 e (1 / 2 ^ 384) + v.collide 1 e (1 / 2 ^ 512)) (rootTerm v G e M) (addedTerm v G e M)
/-- The same for cheaters that are one classical or quantum program. -/
def EndsCheckedAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) n₀ M₀ S₀ m v, let M := m + coordMoves G n
  G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Capped A m v → let c := n₀ + own G M + coordCalls G n
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt offCheck (underKept dec n A))
    (checkError G + v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
end MoulinMajority.Sealed.Identify
