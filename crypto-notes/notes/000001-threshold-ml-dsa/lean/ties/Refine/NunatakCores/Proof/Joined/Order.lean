import Refine.NunatakCores.Proof.Batch.Steps
/-! # A step keeps the order -/
noncomputable section
namespace Refine.NunatakCores.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Batch (Halts)
open Refine.NunatakCores.Prep Refine.NunatakCores.Prep.Terms

variable {sh : key.Share} {p : profile.Profile} {A : Mat} {b b' : State}

theorem newItems_order {side a} (e : newItems p b side = .ok a) : a.1.order = b.order := by
  refine each_keeps (fun a : State × List Fq => a.1.order = b.order) e rfl fun a s a' _ h e => ?_
  dsimp only at e
  split at e <;> simp only [Prep.bind_ok, Prep.pure_ok] at e
  · obtain ⟨_, _, _, _, rfl⟩ := e
    exact h
  · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := e
    exact h
theorem dithers_order {j} (e : dithers p b j = .ok b') : b'.order = b.order := by
  simp only [dithers, Prep.bind_ok, Prep.pure_ok] at e
  obtain ⟨_, _, _, _, _, _, rfl⟩ := e
  rfl
theorem residueTags_order (e : residueTags sh p b = .ok b') : b'.order = b.order := by
  simp only [residueTags, Prep.bind_ok, Prep.pure_ok] at e
  obtain ⟨_, _, rfl⟩ := e
  rfl
theorem joined_order (e : Prep.joined sh p b = .ok b') : b'.order = b.order := by
  simp only [Prep.joined, Prep.bind_ok] at e
  obtain ⟨a, e1, a', e2, c, e3, e⟩ := e
  have h1 : a'.1.order = b.order := (newItems_order e2).trans (newItems_order e1)
  have h2 : c.order = b.order := by
    rcases r : a'.1.rank with _ | j <;> rw [r] at e3
    · exact Prep.pure_ok.1 e3 ▸ h1
    · exact (dithers_order e3).trans h1
  split at e
  · simp only [Prep.bind_ok, Prep.pure_ok] at e
    obtain ⟨_, _, _, _, _, _, _, rfl, e⟩ := e
    exact (residueTags_order e).trans h2
  · simp only [Prep.bind_ok, Prep.pure_ok] at e
    obtain ⟨_, rfl, e⟩ := e
    exact (residueTags_order e).trans h2
theorem handTerms_order {v} (e : handTerms b v = .ok b') : b'.order = b.order := by
  simp only [handTerms, Prep.bind_ok, Prep.pure_ok] at e
  obtain ⟨_, _, rfl⟩ := e
  rfl
theorem round_order (e : Prep.round p b = .ok b') : b'.order = b.order := by
  simp only [Prep.round, Prep.bind_ok, Prep.pure_ok] at e
  obtain ⟨_, _, rfl⟩ := e
  rfl
theorem coarseTerms_order (e : coarseTerms sh p A b = .ok b') : b'.order = b.order := by
  unfold coarseTerms at e
  split at e
  · exact Prep.pure_ok.1 e ▸ rfl
  · simp only [Prep.bind_ok] at e
    obtain ⟨_, _, _, _, e⟩ := e
    exact (handTerms_order e).trans rfl
theorem exactTerms_order (e : exactTerms sh p A b = .ok (.ok b')) : b'.order = b.order := by
  unfold exactTerms at e
  obtain ⟨_, _, e⟩ := lift_bind.1 e
  obtain ⟨a, _, e⟩ | ⟨_, _, e⟩ := work_bind.1 e
  swap
  · cases e
  dsimp only at e
  split at e
  · cases work_pure.1 e; rfl
  · obtain ⟨_, _, e⟩ := lift_bind.1 e
    obtain ⟨_, e, c⟩ := work_lift.1 e
    cases c
    exact (handTerms_order e).trans rfl
theorem beforeSum_order (e : beforeSum sh p A b = .ok (.ok b')) : b'.order = b.order := by
  unfold beforeSum at e
  split at e
  · cases work_pure.1 e; rfl
  split at e
  · obtain ⟨_, e1, e⟩ := lift_bind.1 e
    obtain ⟨_, e, c⟩ := work_lift.1 e
    cases c
    exact (coarseTerms_order e).trans (round_order e1)
  · exact exactTerms_order e
theorem sides_order (e : sides p b = .ok b') : b'.order = b.order := by
  simp only [sides, Prep.bind_ok, Prep.pure_ok] at e
  obtain ⟨_, _, _, _, _, _, rfl⟩ := e
  rfl
theorem factors_order (e : factors p A b = .ok b') : b'.order = b.order := by
  simp only [factors, Prep.bind_ok, Prep.pure_ok] at e
  obtain ⟨_, _, _, _, rfl⟩ := e
  rfl
theorem cells_order (e : cells p A b = .ok b') : b'.order = b.order := by
  simp only [cells, Prep.bind_ok, Prep.pure_ok] at e
  obtain ⟨_, _, _, _, rfl⟩ := e
  rfl
theorem afterSum_order (e : afterSum p A b = .ok b') : b'.order = b.order := by
  simp only [afterSum, Prep.bind_ok] at e
  obtain ⟨a, e1, c, e2, e⟩ := e
  have h1 : a.order = b.order := by
    split at e1
    · exact sides_order e1
    · exact Prep.pure_ok.1 e1 ▸ rfl
  have h2 : c.order = b.order := by
    split at e2
    · exact (factors_order e2).trans h1
    · exact Prep.pure_ok.1 e2 ▸ h1
  split at e
  · obtain ⟨_, e3, e⟩ := Prep.bind_ok.1 e
    exact ((cells_order e).trans (round_order e3)).trans h2
  · exact Prep.pure_ok.1 e ▸ h2
theorem lastly_order (e : lastly sh p b = .ok b') : b'.order = b.order := by
  unfold lastly at e
  split at e
  · exact Prep.pure_ok.1 e ▸ rfl
  · simp only [bitTags, Prep.bind_ok, Prep.pure_ok] at e
    obtain ⟨_, _, _, _, _, _, rfl⟩ := e
    rfl
theorem work_order (e : work sh p A b = .ok (.ok b')) : b'.order = b.order := by
  unfold work at e
  obtain ⟨a, e1, e⟩ := lift_bind.1 e
  have h1 : a.order = b.order := by
    split at e1
    · exact joined_order e1
    · exact Prep.pure_ok.1 e1 ▸ rfl
  obtain ⟨c, e2, e⟩ | ⟨_, _, e⟩ := work_bind.1 e
  swap
  · cases e
  obtain ⟨d, e3, e⟩ := lift_bind.1 e
  obtain ⟨_, e, k⟩ := work_lift.1 e
  cases k
  exact (((lastly_order e).trans (afterSum_order e3)).trans (beforeSum_order e2)).trans h1
theorem step_order {aes k reply out} (e : Prep.step sh p A b aes k reply = .ok (.ok (out, b'))) : b'.order = b.order := by
  obtain ⟨c, x, -, e⟩ := turn_bind e
  obtain c | c := c
  · cases e
  obtain ⟨d, e2, e⟩ | ⟨_, _, e⟩ := work_bind.1 e
  swap
  · cases e
  obtain ⟨c, z, -, e⟩ := turn_bind e
  obtain c | c := c
  · cases e
  cases work_pure.1 e
  exact (work_order e2 : d.order = _)

theorem start_order {k salt request o held fresh l out} (e : Prep.start sh k salt request o held fresh l = .ok (b, out)) : b.order = o := by
  unfold Prep.start at e
  split at e
  · cases e
  dsimp only at e
  split at e
  · cases e
  split at e
  · cases e
  rcases e1 : Batch.start k salt request _ _ with _ | a <;> rw [e1] at e
  · cases e
  change (orElse Abort.Test _ >>= _) = _ at e
  rcases e2 : orElse Abort.Test _ with _ | m <;> rw [e2] at e
  · cases e
  cases e
  rfl

end Refine.NunatakCores.Proof.Joined
