import Refine.SeedEngine.Proof.Full.Running
import Refine.SeedEngine.Witness.Keys
import Refine.SeedEngine.Witness.Runs
/-! # A party opens a run that grow has given -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Witness
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec need bare vec_val word_val)

theorem fields4 {P : Plan} (h : (grow c4).1 = some P) : P.terms = terms ∧ preparers P = 15 ∧ P.checks = c4.plan.checks ∧ P.steps = c4.plan.steps ∧
    P.seals = none ∧ ∀ G ∈ P.regions.val, G.«name».1.val = 0 := by
  simp only [grow] at h
  split at h
  · cases h
  · cases h
    simp [tested, place, settle, later, turned, preparers, e4, e3, e2, e1, e0, need, vec_val]
/-- The premises of the claims on a party in a run can be met. -/
theorem started (aes : Cipher) : ∃ x, Online.Reached aes x ∧ x.stage = .Ready ∧ x.plan.checks.val ≠ [] ∧ ∃ s ∈ x.plan.steps.val, s.dot.isSome := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 accepted
  obtain ⟨R, F⟩ := grown_holds.1 c4 may4 P hP
  obtain ⟨k, f, e, m⟩ := SeedEngine.Witness.fits terms valid 0#usize (by simp [terms])
  obtain ⟨a, b, c, d, p, g⟩ := fields4 hP
  let z : Array U8 64#usize := Array.repeat 64#usize 0#u8
  let names : Slice (Array U8 64#usize) := (Array.repeat 1#usize z).to_slice
  have n : (names.val.map (bytes ·.val)).length = 1 := by simp [names]
  have s : ∃ x, Online.start aes k (bytes z.val) (names.val.map (bytes ·.val)) P = .ok x ∧ x.stage = .Ready ∧ x.plan = P := by
    generalize names.val.map (bytes ·.val) = l at n
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 n
    rw [Online.start, if_pos ⟨by simp, R.plain.2, a.trans e.symm, by rw [b, m]; decide, by simp [GuardedAs, p, f.plain]⟩]
    simp only [Online.masks, Online.room]
    rw [if_neg]
    · exact ⟨_, rfl, rfl, rfl⟩
    · rintro ⟨r, -, h1, h2⟩
      have := g (region P r) (by rw [region, getElem!_pos _ r h1]; exact List.getElem_mem h1)
      simp [this] at h2
  obtain ⟨x, hx, st, rfl⟩ := s
  exact ⟨x, .start k z names _ x f.either R F hx, st, by rw [c]; simp [e4, vec_val], by rw [d]; simp [e4, e3, e2, e1, e0, kept, vec_val, bare]⟩

end Refine.SeedEngine.Batch.Full.Witness
