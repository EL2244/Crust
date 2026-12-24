import MoulinHelped.Sealed.OnBytes.Proof.CoreFrame
import MoulinHelped.Sealed.OnBytes.Proof.CoreFine
/-! # The relation bears a process that drops its batch on both sides -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {p : ℕ}
theorem Both.Inv.erase (h : w.Inv m) (hi : i ∉ G.corrupt) : Both.Inv { w with
    S := { w.S with desk := update w.S.desk i ((w.S.desk i).erase p) }, B := { w.B with desk := update w.B.desk i ((w.B.desk i).erase p) } } m := by
  rcases h.procs i hi p with ⟨u, u'⟩ | ⟨a, a', u, u', ok⟩
  · have e (d : Desk G V) (v : d.procs p = none) : d.erase p = d := by
      rw [Desk.erase, v, Option.map_none, ← v, update_eq_self]
    rw [e _ u, e _ u', update_eq_self, update_eq_self]; exact h
  · have := h.seat (p := p) hi (a := { a with live := false }) (a' := { a' with live := false })
      ⟨⟨by rw [ok.1.1], ok.1.2⟩, ok.2.1, ok.2.2.1, nofun⟩ (fun _ _ _ _ _ _ _ _ _ _ _ _ u => by cases u) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ u => by cases u
    simp only [Desk.erase, u, u', Option.map_some]
    exact this
theorem Tasked.erase {S : Seats D} (n : Tasked S) : Tasked { S with desk := update S.desk i ((S.desk i).erase p) } := fun j q b u => by
  by_cases c : j = i
  swap; · simp only [update_of_ne c] at u; exact n j q b u
  subst c
  simp only [update_self, Desk.erase] at u
  by_cases c : q = p
  swap; · rw [update_of_ne c] at u; exact n j q b u
  subst c
  rw [update_self] at u
  obtain ⟨a, v, rfl⟩ := Option.map_eq_some_iff.1 u
  exact n j q a v
end MoulinHelped.Sealed.OnBytes.Core
