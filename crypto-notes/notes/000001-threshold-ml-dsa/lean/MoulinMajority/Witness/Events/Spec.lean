import MoulinMajority.Model.Further
import MoulinMajority.Model.KeyOnly
import MoulinMajority.Model.Bytes.Combined
/-! # What the events of the bounds say

A bound on an event also holds for each narrower event. These claims read the events from the other side, on each state. -/
open Common
noncomputable section
namespace MoulinMajority.Witness.Events
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup}

/-- The honest members S, more than f of them, have stored the shares v under the public part key. -/
def Hold (s : State G) (key : KeyInfo) (S : Finset (Party G)) (v : Party G → Vals) : Prop :=
  S ⊆ G.members key.committee \ G.corrupt ∧ G.f key.committee < #S ∧ ∀ j ∈ S, (j, key, v j) ∈ s.stored
/-- In the goal on messages, a valid signature wins if each phase on its message under this key has an honest party that has not tagged the first transcript,
whoever else has. In the stock form it needs at most 55 hints. -/
def Unsigned : Prop := ∀ (G : Setup) (g : (z : Ora) → z.Ans) (s : State G) no m σ, ∀ y ∈ s.stored[no]?,
  fixed g (verify hash (y.2.1.pk (g (.a y.2.1.rho))) m σ) = .pure True →
  (∀ x ∈ s.sessions, x.1 = y.2.1.keyNo → x.2.2.1 = m → ∃ j ∈ x.2.1.task.parties, j ∉ G.corrupt ∧ ∀ τ ∈ s.tags, τ.1 = j → τ.2.1 ≠ x.2.1) →
  fixed g (adversaryWins false (.forged no m σ) s) = .pure true ∧ (#{i | σ.h i} ≤ 55 → ∀ all, fixed g (KeyOnly.stock all false (.forged no m σ) s) = .pure true)
/-- A short preimage of a stored t wins, and so does each half of a stored share. -/
def Named : Prop := ∀ (G : Setup) (g : (z : Ora) → z.Ans) (s : State G) no b, ∀ y ∈ s.stored[no]?,
  (∀ k : Pair, InRange k → Common.image (g (.a y.2.1.rho)) k = y.2.1.t → fixed g (adversaryWins b (.key no k) s) = .pure true) ∧
  fixed g (adversaryWins b (.shareModP no (both fun k => (y.2.2 k).1)) s) = .pure true ∧ fixed g (adversaryWins b (.shareModQ no fun k => (y.2.2 k).2) s) = .pure true
/-- Outside the event of `KeyConsistent`, each key number has one secret. It is short, passes the key test and has the image t of each report under this
number, and each set of more than f honest members of the reported committee holds shares that give it, with its autocorrelation. -/
def Reported : Prop := ∀ (G : Setup) (g : (z : Ora) → z.Ans) (s : State G), G.Ok → fixed g (inconsistent () s) = .pure false → ∀ of, ∃ k : Pair,
  ∀ x ∈ s.reports, let key := x.2; key.keyNo = of → Finds (g (.a key.rho)) key.t k ∧ Passes (G.params key.committee).row k ∧
    ∃ v, ∀ S ⊆ G.members key.committee \ G.corrupt, G.f key.committee < #S → Hold s key S v ∧
      through G.point S v 0 = keyAndGram (G.params key.committee).row k
/-- Outside the event of `Further.Stored`, any two sets of more than f stored shares under one key number, of one sharing or of two, give one value. -/
def Stored : Prop := ∀ (G : Setup) (s : State G), G.Ok → ¬ Further.Apart s → ∀ key key' S S' v v', key.keyNo = key'.keyNo → Hold s key S v → Hold s key' S' v' →
  through G.point S v 0 = through G.point S' v' 0
/-- A valid signature wins against approvals if each phase on its message under this key has an honest signer that has opened no approved request on it, whoever else has. -/
def Unapproved : Prop := ∀ (G : Setup) (g : (z : Ora) → z.Ans) (s : State G) (d : Approvals.Hosts G) u no m σ, ∀ y ∈ s.stored[no]?,
  fixed g (verify hash (y.2.1.pk (g (.a y.2.1.rho))) m σ) = .pure True →
  (∀ x ∈ s.sessions, x.1 = y.2.1.keyNo → x.2.2.1 = m → ∃ j ∈ x.2.1.task.parties, j ∉ G.corrupt ∧ (j, m) ∉ d.opened) →
  fixed g (Approvals.unapproved ((no, m, σ), u, d) s) = .pure true ∧ fixed g (OnBytes.outputWins u d s (.inl (.forged no m σ))) = .pure true
def All : Prop := Unsigned ∧ Named ∧ Reported ∧ Stored ∧ Unapproved
end MoulinMajority.Witness.Events
