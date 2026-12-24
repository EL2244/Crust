import NistP.Small.RoutineA64.Sound
import NistP.Small.Routine.Linked
import Isa.A64.LayerSound
/-! # From the theorem on a routine to the premise of its handler -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym
open NistP.Small.X86 (Routine Limbs)

theorem Routed.provided {C : Curve} {L : Limbs C} {r : Routine} {q p name g Q top at' env} (h : Isa.A64.Layer q name g false Q) (k : Routed.linked q p g top at' (Routed.use r p)) (hl : Loaded env p)
    (m : ∀ f, Q f → r.Multiplies L f) : Routed.Provided r L env p := by
  simp only [Routed.linked, Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, z⟩, d⟩, e⟩ := k
  obtain ⟨f, hf, v⟩ := h.use (top := top) (c := at'.contract (Isa.A64.contract g q.data.length false top)) (k := (Routed.use r p).nArg) a (by simp [b, c])
  refine ⟨f, m f hf, fun F t => ?_⟩
  have := (v env hl F 0 (Routed.use r p).nOut t).weaken d
  rw [e] at this
  unfold Use.Valid; rw [z]; exact this

end NistP.Small.A64
