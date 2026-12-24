import Graupel.Keygen.Links.Statement.Joined
/-! # The digest of the later rounds goes on from the digest of the engine -/
noncomputable section
namespace Graupel.Keygen.Links
open Common Channels MoulinUnaided.EngineWire

theorem digest_closing (G : Moulin.Engine.Setup) (J : Joint G) (s : J.late.Name) (l : List J.late.Past) :
    J.late.digest (s, (closingReply :: l).map .inl) =
      J.bytes (J.engine.hash (.inl (.inr (chain (J.engine.hash ∘ .inl) s l, closingReply)))) := by
  have e : chain J.late.hash s (l.map .inl) = J.bytes (chain (J.engine.hash ∘ .inl) s l) := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      show J.bytes (J.hash (.inl (.inr (J.bytes.symm (chain J.late.hash s (l.map .inl)), .inl c)))) = _
      rw [ih, Equiv.symm_apply_apply]; rfl
  show J.bytes (J.hash (.inl (.inr (J.bytes.symm (chain J.late.hash s (l.map .inl)), .inl closingReply)))) = _
  rw [e, Equiv.symm_apply_apply]; rfl
theorem runsOn : RunsOn := fun G J P home no K l i j hi hj hl => by
  intro d
  have hb : between i j d = d := by simp [between, d, Moulin.Engine.Task.old, hi, hj, hl]
  have hm : (J.engine.marked i j d).2 = l := by
    simp only [MoulinUnaided.EngineWire.Suite.marked, d, Moulin.Engine.Task.old, hi, hj, and_self, if_true, Moulin.Engine.Digest.near]
    exact (List.map_congr_left fun r _ => rfl).trans (List.map_id _)
  refine ⟨rfl, chain (J.engine.hash ∘ .inl) (nameOf d) l, ?_, digest_closing G J (nameOf d) l⟩
  rw [hb]; simp only [MoulinUnaided.EngineWire.Suite.hashed, hm]
end Graupel.Keygen.Links
