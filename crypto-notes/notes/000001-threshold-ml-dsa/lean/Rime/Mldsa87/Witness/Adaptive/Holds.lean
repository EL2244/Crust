import Rime.Mldsa87.Proof.Adaptive.GuessRel
import Rime.Mldsa87.Witness.Adaptive.Spec
open Rime.Mldsa87.MaskedForm.Model.Adaptive
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common

theorem mem_numbered {α : Type} {l : List α} {m : ℕ} {a : α} : (m, a) ∈ (List.range l.length).zip l ↔ l[m]? = some a := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨e, f⟩ := List.getElem?_zip_eq_some.1 h
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 e
    simpa using f
  · intro h
    exact ⟨m, List.getElem?_zip_eq_some.2 ⟨List.getElem?_range (List.getElem?_eq_some_iff.1 h).1, h⟩⟩
theorem holds : Holds := fun ρ W x ⟨s, B⟩ i => by
  refine ⟨secret s (B.past i) i, rfl, rfl, rfl, fun m a => ?_, fun m g a k => ?_⟩
  · simp only [secret, List.mem_filterMap]
    constructor
    · rintro ⟨⟨m', j, a'⟩, h, e⟩
      split at e
      · rename_i c; cases e; cases c; exact mem_numbered.1 h
      · cases e
    · exact fun h => ⟨(m, i, a), mem_numbered.2 h, if_pos rfl⟩
  · simp only [secret, List.mem_filterMap]
    constructor
    · rintro ⟨⟨m', g', a'⟩, h, e⟩
      split at e
      · rename_i c; cases e; exact ⟨mem_numbered.1 h, c, rfl⟩
      · cases e
    · rintro ⟨h, c, rfl⟩; exact ⟨(m, g, a), mem_numbered.2 h, if_pos c⟩
theorem noted : Noted := fun ρ W x ⟨s, B⟩ => by
  refine ⟨fun j hj => ⟨fun gid => ?_, fun m y g a hm e => ?_, fun p hp => ⟨?_, fun r => ?_, fun m r a hm => ?_⟩⟩, fun p => ?_,
    fun hp => ⟨fun j => ?_, fun m r => ?_, fun j r => ?_⟩, fun m r hm => ?_, fun m y hm => ?_,
    fun j hj => ⟨?_, fun r => ?_, fun gid => ?_, fun m r a hm => ?_, fun m y g a hm e => ?_⟩⟩ <;> try dsimp only at *
  · simp only [Adds, Model.Adaptive.answer, if_pos hj, map_map']; rfl
  · subst e; simp only [Adds, Model.Adaptive.answer, hm, if_pos hj, map_map']; rfl
  · simp only [Adds, Model.Adaptive.answer, hp, if_pos hj, map_map']; rfl
  · simp only [Adds, Model.Adaptive.answer, hp, if_pos hj, map_map']; rfl
  · simp only [Adds, Model.Adaptive.answer, hp, hm, if_pos hj, map_map']; rfl
  · simp only [Idle, Model.Adaptive.answer]; split <;> rfl
  · simp only [Idle, Model.Adaptive.answer, hp]; rfl
  · simp only [Idle, Model.Adaptive.answer, hp]; rfl
  · simp only [Idle, Model.Adaptive.answer, hp]; rfl
  · simp only [Idle, Model.Adaptive.answer]
    split
    · rename_i e; exact absurd e (hm _ _)
    · rfl
  · simp only [Idle, Model.Adaptive.answer, hm]; rfl
  · simp only [Idle, Model.Adaptive.answer, if_neg (not_not.2 hj)]; split <;> rfl
  · simp only [Idle, Model.Adaptive.answer, if_neg (not_not.2 hj)]; split <;> rfl
  · simp only [Idle, Model.Adaptive.answer, if_neg (not_not.2 hj)]; rfl
  · simp only [Idle, Model.Adaptive.answer, hm]
    cases s.description <;> cases a <;> simp only [if_neg (not_not.2 hj)] <;> rfl
  · subst e; simp only [Idle, Model.Adaptive.answer, hm, if_neg (not_not.2 hj)]; rfl
theorem played : Played := fun ρ W x ⟨s, B⟩ j gid hj => by
  dsimp only at hj
  simp only [Model.Adaptive.answer, if_pos hj, map_map']
  exact fst_drawn _
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
