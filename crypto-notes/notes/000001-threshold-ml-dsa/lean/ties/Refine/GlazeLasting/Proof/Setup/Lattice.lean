import Refine.GlazeLasting.Statement.SetupLattice
import Refine.GlazeLasting.Proof.Setup.Engine
import Refine.GlazeLasting.Proof.Setup.Staged
import Refine.GlazeLasting.Proof.Setup.Desk
/-! # The set-up on the lattice engine -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting

theorem past {ε α β} {x : Except ε α} {f : α → Except ε β} {b} (h : x >>= f = .ok b) : ∃ a, f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, h⟩
theorem take_ask {d d' : Desk} {i y} (h : d.take i y = .ok d') : d'.ask = d.ask := by
  unfold Desk.take at h
  cases e : d.gather <;> simp only [e] at h
  · cases h
  obtain ⟨_, h⟩ := past h; obtain ⟨_, h⟩ := past h; obtain ⟨_, h⟩ := past h; obtain ⟨_, h⟩ := past h; obtain ⟨_, h⟩ := past h; obtain ⟨_, h⟩ := past h
  cases h; rfl
theorem close_ask {ε ω O} {E : MoulinUnaided.Wire.Engine ε ω} {d d' : Desk} {x} (h : d.close O E = .ok (x, d')) : d'.ask = d.ask := by
  unfold Desk.close at h
  cases e : d.gather <;> simp only [e] at h
  · cases h
  obtain ⟨_, h⟩ := past h
  have := Except.ok.inj h
  split at this <;> cases this <;> rfl
theorem OnLattice.claim : OnLattice.Claim := fun party desk _ w q a hq place hp => by
  obtain ⟨L, e, -⟩ := spec_imp_exists (layout_spec hq.1)
  obtain ⟨G, D, j, S⟩ := Engine.claim.1 a ⟨a.indices, place, some a.seed⟩ hq.1.2.2.2 rfl hp
  obtain ⟨B, -, -, ready, weighs⟩ := boxed (wide_of w) _ a L hq.1 e G D j _ S
  have p c := party w _ _ _ lattice _ _ q a L B _ c hq e rfl rfl (Prg.staged (wide_of w) _ a L hq.1 e _ _ _ _ _ _ _ B weighs)
  obtain ⟨new, rounds⟩ := desk w _ _ _ _ _ _ q a L B hq e rfl
  refine ⟨L, e, G, D, j, S, ⟨fun s r => RunIs' B s r ∧ s.request = q, fun c m μ task count fresh hm seat => ?_, fun c => (p c).2.1,
    fun c s r y ex h => Glaze.Runs.mono ((p c).2.2 (ready c ex) s r y h.1 h.2) fun _ z _ g => by cases z <;> exact g⟩, fun c d => DeskIs _ L c d ∧ d.ask = a, spec_mono new fun r h => ⟨⟨h.1, rfl⟩, h.2⟩,
    fun c d h => ⟨fun i y => spec_mono ((rounds c d h.1 h.2).1 i y) fun r g => ?_, spec_mono (rounds c d h.1 h.2).2 fun r g => ?_⟩⟩
  · exact (p c).1 m μ task count fresh hm seat.symm
  · cases e : d.take i.val (bytes y.val) <;> rw [e] at g
    exacts [g, ⟨g.1, g.2, (take_ask e).trans h.2⟩]
  · rcases e : d.close _ _ with _ | ⟨x, d'⟩ <;> rw [e] at g
    exacts [g, ⟨g.1, g.2, (close_ask e).trans h.2⟩]
end Refine.GlazeLasting.Setup
