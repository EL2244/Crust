import Refine.Yedoma.Statement.Sealing
/-! # The seal on Low -/
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Rust yedoma Refine.SeedEngine Refine.SeedEngine.Batch

theorem sealsLow : SealsLow := by
  intro X aes h f g pr P
  obtain ⟨x, hr, ⟨n, -, snd, -, -, -, run, -, eq⟩, -⟩ := g.run
  have ep := g.script.1
  obtain ⟨e1, e2⟩ := Prod.mk.inj eq
  obtain ⟨y, -, d, pl, -⟩ : ∃ y, Online.Reached aes y ∧ Drives f.run y ∧ At y.toParty x := (if_pos run).mp hr
  have hP : P = y.plan := d.fixed.1
  obtain ⟨s1, -, s3⟩ := snd.seals
  have gs := pl.plan.1.guards
  rw [e1, s1, ep, if_pos pr] at gs
  rw [hP]
  refine ⟨?_, fun low z => ⟨fun e => ?_, fun u hu => ?_⟩⟩
  · unfold guards
    cases e : y.plan.seals <;> simp [e] at gs
    simp [gs.1]
  · have := snd.stage
    rw [low] at this
    obtain ⟨-, l, hl, sum⟩ := this
    rw [e] at hl
    cases hl
    simp at sum
  · obtain ⟨S, hS, i, hi, lt, pu, ro⟩ := pl.forces run _ (e2 ▸ s3 low (ep ▸ ⟨pr, z⟩) u hu)
    exact ⟨i.val, lt, pu, ro, S, hS, .inl (List.mem_map.2 ⟨i, hi, rfl⟩)⟩

end Refine.Yedoma.Joined
