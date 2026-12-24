import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFrame
/-! # The relation bears a process that drops its run on both sides -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {p : ℕ}
theorem erase_dead {d : Desk G} (h : ∀ c ∈ d.procs p, c.proc.live = false) : d.erase p = d := by
  have : (d.procs p).map ({ · with proc.live := false }) = d.procs p := by
    rcases e : d.procs p with _ | ⟨c, _⟩
    · rfl
    · have := h _ e; cases c; cases this; rfl
  rw [Desk.erase, this, update_eq_self]
theorem Both.Inv.erase (h : w.Inv m) (A : w.s.seen.Apart) (hi : i ∉ G.corrupt) : Both.Inv { w with
    S := { w.S with desk := update w.S.desk i ((w.S.desk i).erase p) }, B := { w.B with desk := update w.B.desk i ((w.B.desk i).erase p) } } m := by
  rcases h.procs i hi p with ⟨u, u'⟩ | ⟨a, a', u, u', ok⟩
  · rw [erase_dead (by simp [u]), erase_dead (by simp [u']), update_eq_self, update_eq_self]; exact h
  · have := h.seat (p := p) A hi (a := { a with proc.live := false }) (a' := { a' with proc.live := false })
      ⟨⟨ok.1.1, ok.1.2.1, by rw [ok.1.2.2.1], ok.1.2.2.2⟩, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, nofun⟩ (.dead fun u => by cases u.1)
    simp only [Desk.erase, u, u', Option.map_some]
    exact this
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
