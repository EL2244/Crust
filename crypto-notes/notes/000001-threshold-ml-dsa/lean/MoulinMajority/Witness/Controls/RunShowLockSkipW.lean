import MoulinMajority.Witness.Controls.RunShowLockPlan
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem skipW_get (w : World G3) (c : ℕ) : (skipW w).runs[c]? = (w.runs[c]?).map skipRun := by
  simp [skipW]
theorem skipW_set (w : World G3) (c : ℕ) (b : PrepRun G3) :
    (w.runs.set c b).map skipRun = (w.runs.map skipRun).set c (skipRun b) := List.map_set ..
theorem skipRun_none (a : PrepRun G3) : skipRun { a with wait := none } = { a with wait := none } := rfl
theorem skipW_mate (w : World G3) (d : Transcript G3) (j : Party G3) : (skipW w).peerRun d j = (w.peerRun d j).map skipRun := by
  simp only [World.peerRun, skipW, List.find?_map]; rfl
theorem skipW_apart (w : World G3) (a : PrepRun G3) (j : Party G3) : (skipW w).KeysDiffer (skipRun a) j ↔ w.KeysDiffer a j := by
  simp only [World.KeysDiffer, skipW_mate, Option.mem_def, Option.map_eq_some_iff]
  constructor
  · rintro (h | ⟨b, ⟨b', hb', rfl⟩, hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b', hb', hn⟩
  · rintro (h | ⟨b, hb, hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨skipRun b, ⟨b, hb, rfl⟩, hn⟩

theorem elim_skip (M : Option (Party G3)) (x : PreCommit G3 (PrepResult G3)) :
    Option.elim M (Sum.inr (skipLock x)) (fun j => (Sum.inl (Response.complaint j) : Response G3 ⊕ PreCommit G3 (PrepResult G3))) =
      Sum.map id skipLock (Option.elim M (Sum.inr x) (fun j => (Sum.inl (Response.complaint j) : Response G3 ⊕ PreCommit G3 (PrepResult G3)))) := by
  cases M <;> rfl

theorem take_skip (a : PrepRun G3) (tags : List (Tag G3)) (apart : Party G3 → Prop) (r : Broadcast G3) (p : Private G3) :
    (skipRun a).take tags apart r p = (a.take tags apart r p).map (Sum.map id skipLock) := by
  simp only [Run.take, skipRun]
  cases a.wait with
  | none => rfl
  | some k =>
    cases a.log.head? with
    | none => rfl
    | some y =>
      simp only [bind, Option.bind, pure, Option.map]
      congr 1
      split_ifs <;> first | rfl | exact elim_skip _ _
end MoulinMajority.Ablation.Game
