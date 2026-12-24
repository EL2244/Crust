import Rime.BoundSessions.Statement
import Rime.BoundSessions.Witness.Capped
/-! # Rime with bound sessions: the premises of the statement can be met

At each of the 30 rows, with its own K or fewer attempts, and for each corrupt set of fewer than T parties, a world with
toy primitives meets Premises, Capped and GivesUp at δ = 0, with an adversary that wins with a probability above 0. It
wins by luck on the oracles. The witness shows no rate and nothing on the real primitives. -/
noncomputable section
namespace Rime.BoundSessions.Witness
open Finset Common
/-- Premises, Capped and GivesUp hold together with a win of positive probability. -/
def PremisesMet : Prop := ∀ ρ ∈ liveRows, ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C →
  ∃ (W : World ρ.n) (U : _) (i : _) (w : _) (k : _), W.C = C ∧ Premises (W := W) U i w k ∧ Capped W ∧ GivesUp W 0 ∧
    ∀ fewest weak, ∃ (A : Adversary w) (qM : ℕ), Calls A 0 ∧ Moves A qM ∧ 0 < forgeChance w k fewest weak A
theorem premisesMet : PremisesMet := fun ρ hρ C h few hh => by
  obtain ⟨W, e, -, -, -, ⟨U, i, f⟩, u, ⟨w, hw⟩, -, faces⟩ := Model.Wit.cappedWins ρ hρ C h few hh
  obtain ⟨⟨c, g⟩, wins⟩ := (faces w hw).2 checks
  exact ⟨W, U, i, w, _, e, ⟨f.honest, f.sub, f.3, f.sound, ⟨⟨hw.1.vk, hw.1.ek, hw.1.ct⟩, hw.1.vkLen, hw.1.ekLen, hw.2.1⟩,
    hw.2.2, u, f.small⟩, { runs := c.1, offers := c.2.1, commits := c.2.2.1, sessions := c.2.2.2 }, g, wins⟩
end Rime.BoundSessions.Witness
