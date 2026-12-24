import Moulin.Proof.Majority.End.StayMove
noncomputable section
namespace Moulin.Engine.Maj.End
open Classical Finset
variable {G : Setup} {w w' : World G} {a b : Run G} {d d' : Digest G} {j : Party G}

theorem rid_isSome (h : d.past ≠ []) : d.rid.isSome := by simpa [Digest.rid] using h
theorem task_of_rid (h : d.rid = d'.rid) (hs : d.rid.isSome) : d.t = d'.t := by
  unfold Digest.rid at h hs
  cases h1 : d.past.getLast? <;> cases h2 : d'.past.getLast? <;> simp_all
theorem mate_congr (w : World G) (h : d.rid = d'.rid) (j : Party G) : w.mate d j = w.mate d' j := by
  unfold World.mate
  rw [h]
theorem Grows.last (g : Grows a b) (h : a.dg.past ≠ []) : b.dg.past.getLast? = a.dg.past.getLast? := by
  obtain ⟨l, hl⟩ := g.past
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 h)
  rw [← hl, List.getLast?_append, hx, Option.some_or]
theorem Grows.rid (g : Grows a b) (h : a.dg.past ≠ []) : b.dg.rid = a.dg.rid := rid_eq g.task (by rw [g.last h])
end Moulin.Engine.Maj.End
