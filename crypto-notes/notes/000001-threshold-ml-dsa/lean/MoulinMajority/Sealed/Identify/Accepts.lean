import MoulinMajority.Sealed.Identify.BatchForms
/-! # Identification under the sealed layer: the test of an attempt has the form of the ideal signer's test

This file joins `Identify/Ends`, `Identify/Signs` and `Identify/Batch`. In each online phase with no finding, beside at most f cheaters in each committee and within the budget, take an
attempt that has a pick. Its test value in the lists is the log ratio of its nonce modulo P, of a valid key through the stored shares and of the challenge, plus E + r for some noise E and some mask r in the cell that
the honest points give. These points fix the sum and the cell alone, and `Identify/Checked` ties them to the checked relations. The lists take the attempt exactly if the cell of r is accepted under this value. The error is that of the check, that of key consistency in the set-up, two collisions and
the terms of the layer. With one key in the caps the collision on 48 bytes leads, and with 2^23 keys the set-up, as in the figures of `Identify/Signs`.

Limits. The nonce, the noise and the mask are fixed in form, as in `Identify/Batch`, and nothing is said here of their distribution. So no chance of acceptance follows from this file: `Identify/Refusals` gives one.
Each kept key is reported on each path of the set-up. Lists 3 and 4, counted from 0, are those of the test values and the verdicts. The other limits are those of the three files. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (Room Shares answered)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {V : Type} {D : Form G V}

/-- If attempt τ has a pick, its test value is the log ratio plus E + r, and the lists take it exactly if the test accepts. -/
def Outcome.tests (st : Party G → Shares G) (q : Party G → Desk G V) (τ : ℕ) : Outcome G → X Prop
  | .load .. => pure True
  | .phase t c p _ ts m got => do
    let A ← call (Ora.a p.key.rho); let mu ← answered (.spend p.key A m)
    let pick ← answered (.offsets t.row A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (got.getD 1 0 (1536 * n + k)).2 + (p.image τ).getD 0 k)
    let live := ts.filter (pick · ≠ none); let x := whole q t c; let v := (got.getD 3 0 (live.idxOf τ)).1
    pure (τ ∈ ts → ∀ y ∈ pick τ, ∃ s, Through st A p.key s ∧ ∃ (β : Block) (i : Fin 4) (e : Coin) (r : Fp),
      both (fun k => (x (.nonce τ) k).1) = modP (Proof.slice β.nonce i) ∧ (x (.noise τ) 0).1 = e.gn + r ∧ (∀ j < 120, (x (.noise τ) (1 + j)).1 = hotOf r j) ∧
      v = (logRatio t.row (Proof.slice β.nonce i) s y.c : ℤ) + (e.gn + r) ∧ ((got.getD 4 0 (live.idxOf τ)).1 = 1 ↔ Accepts t.row v r))
/-- Some attempt of some entry fails this, within the budget. -/
def mistested : Goal (layered D) (Logged G) := fun y g => (· ∧ Budget g.log) <$>
  faulty (fun g e => (fun l => ∀ τ, l τ) <$> each 32 fun τ => e.tests (fun i => (g.state i).1.1) (fun i => (g.state i).2) τ) y g
/-- The bound for gains v. -/
def EndsAccept : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n n₀ M₀ S₀ M (v : Gains), G.Ok →
  Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → Grows v → v.Bounds Threshold.Move.isOracle (B.kept dec n) →
  Common.Sends Threshold.Move.isOracle (B.kept dec n) M → let e := n₀ + own G M
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt mistested (B.kept dec n))
    (checkError G + (blameError G + (v.collide 1 e (1 / 2 ^ 384) + v.collide 1 e (1 / 2 ^ 512)))) (rootTerm v G e M) (addedTerm v G e M)
/-- The bound for cheaters that are one classical or quantum program. -/
def EndsAcceptAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) n₀ M₀ S₀ m v, let M := m + coordMoves G n
  G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → Capped A m v → let c := n₀ + own G M + coordCalls G n
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt mistested (underKept dec n A))
    (checkError G + (blameError G + (v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)))) (rootTerm v G c M) (addedTerm v G c M)
end MoulinMajority.Sealed.Identify
