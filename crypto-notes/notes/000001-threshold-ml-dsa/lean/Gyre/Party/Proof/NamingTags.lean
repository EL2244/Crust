import Gyre.Party.Proof.NamingAnswer
import Gyre.Party.Proof.NamingRelay
/-! # Naming: echoes -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

theorem echo_moves (hw : w.Fine) {k} (h : w.Takes d (.echo k) a) (hm : d.mode = .running) : w.Moves d (.echo k)
    (let c := d.object w.O a
     if c.Objected then c.askAnswers else if ¬ c.locked ∧ ∃ x ∈ a, x.2 = [3] then c.vote
     else c.relay w.O a 5 (fun d => { d with view := w.O.view d.view 5 [] }.enter w.H w.E (k.map Prod.snd)) .running).2 := by
  obtain ⟨f, b, -, -, t⟩ := object_takes hw h hm (by simp [tagOf])
  have hm' : (d.object w.O a).mode = .running := by rw [f.rest]; exact hm
  dsimp only
  split
  · exact (ask_moves hw h hm (by simp [tagOf]) ‹_›).filed f hm
  split
  · rename_i q
    exact vote_moves hw b hm (b.locked ▸ by simpa using q.1)
  rename_i no q
  refine (relay_moves (t no) (fun y hy hC => ?_) fun _ t => pass_echo hw t hm').filed f hm
  have good (y) (hy : y ∈ a) (hC : y.1 ∉ w.C) : d.Tags y.2 ∨ (d.locked = false ∧ y.2 = [3]) ∨ w.Objects d y.1 y.2 := by
    have := (h.good y hy hC).2; rwa [hm] at this
  rcases good y hy hC with g | g | g
  · rw [f.rest]; exact g
  · exact absurd ⟨by rw [b.locked, g.1]; nofun, y, hy, g.2⟩ q
  · refine absurd (objected_honest hw h hy hC g fun z hz hC e => ?_) no
    rcases good z hz hC with g | g | g
    · rw [g.1] at e; cases e
    · rw [g.2] at e; cases e
    · exact g
end Gyre.Party.Naming
