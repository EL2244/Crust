import MoulinHelped.Model.Tight
import MoulinHelped.Model.Bytes.Combined
import MoulinHelped.Strong.Statement
/-! # What the events of the bounds say

A bound on an event also holds for each narrower event. These claims read four events from the other side. -/
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Events
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup}

/-- The honest members S, more than f of them, have stored the shares v under the public part key. -/
def Hold (s : State G) (key : KeyInfo) (S : Finset (Party G)) (v : Party G → Vals) : Prop :=
  S ⊆ G.members key.committee \ G.corrupt ∧ G.f key.committee < #S ∧ ∀ j ∈ S, (j, key, v j) ∈ s.stored
/-- Each tag is the tag key times its block. -/
def Tagged (x : Vals) : Prop := byCoef (369, 81) (fun b => shareBlock x b * tagKey x - tagAt x b) = 0
/-- Outside the event of `KeyConsistent`, each key number has one secret. It is short, passes the key test and has the image t of each report under this
number, and the honest members of the reported committee hold shares that give it, with its autocorrelation and true tags. -/
def Reported : Prop := ∀ (G : Setup) (g : (z : Ora) → z.Ans) (s : State G), G.Ok → fixed g (inconsistent () s) = .pure false → ∀ of, ∃ k : Pair,
  ∀ x ∈ s.reports, let key := x.2; key.keyNo = of → Finds (g (.a key.rho)) key.t k ∧ Passes (G.params key.committee).row k ∧
    ∃ v, ∀ S ⊆ G.members key.committee \ G.corrupt, G.f key.committee < #S → Hold s key S v ∧ Tagged (through G.point S v 0) ∧
      cut (2944, 1280) (through G.point S v 0) = keyAndGram (G.params key.committee).row k
/-- Outside the event of `Tight.Stored`, any two sets of more than f stored shares under one key number, of one sharing or of two, give one value, with true tags. -/
def Stored : Prop := ∀ (G : Setup) (s : State G), G.Ok → ¬ Tight.Apart s → ∀ key key' S S' v v', key.keyNo = key'.keyNo → Hold s key S v → Hold s key' S' v' →
  through G.point S v 0 = through G.point S' v' 0 ∧ Tagged (through G.point S v 0)
/-- A valid signature wins against approvals if an honest party that is a signer in each session, under each key, has not approved its message,
whoever else has, helpers and other signers included. -/
def Unapproved : Prop := ∀ (G : Setup) (g : (z : Ora) → z.Ans) (s : State G) (d : Approvals.Hosts G) u no m σ, ∀ y ∈ s.stored[no]?, ∀ j ∉ G.corrupt,
  fixed g (verify hash (y.2.1.pk (g (.a y.2.1.rho))) m σ) = .pure True → (∀ x ∈ s.sessions, j ∈ x.2.1.task.signers) → (j, m) ∉ d.opened →
  fixed g (Approvals.unapproved ((no, m, σ), u, d) s) = .pure true ∧ fixed g (OnBytes.outputWins u d s (.inl (.forged no m σ))) = .pure true
/-- In six rounds as in four, where all shares of the cells are 0 the test rejects and the count of releases is 0, whatever was sent. No other rejected attempt is read.
On a state built by hand, a party of a signed phase in six rounds has sent its share of the accept bit on such cells. -/
def Rejected : Prop := (∀ (G : Setup) (s : State G), (∀ a ∈ s.runs, ∀ τ j, (a.own.2 (.noise τ) (1 + j)).1 = 0) → ∀ onMu of m mu, Strong.releases onMu s of m mu = 0) ∧
  ∃ (G : Setup) (s : State G), G.Ok ∧ (∀ a ∈ s.runs, ∀ τ j, (a.own.2 (.noise τ) (1 + j)).1 = 0) ∧ ∃ y ∈ s.sessions, let d := y.2.1
    d.task matches .batch .. ∧ ¬ (d.past.headD {}).fast ∧ s.Signed d ∧ (∀ j ∈ d.task.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own = (0, 0)) ∧
    Strong.SentIn s d 0 fun x => ∃ tv, x = .accept tv ∧ tv 0 = some 0
def All : Prop := Reported ∧ Stored ∧ Unapproved ∧ Rejected
end MoulinHelped.Witness.Events
