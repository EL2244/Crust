import Ogive.Witness.Adaptive.Base
/-! # A late corruption shows all that the party needs -/
noncomputable section
namespace Ogive.Witness.Adaptive
open Classical Function Common Common.Hop Ogive.Adaptive
theorem after_eq {f : Form} {Γ : Setting} (g : Table f Γ) (i : Γ.Party) : after g i = view (pull (Γ := Γ.beside i) Γ.u g) := by
  funext z
  rcases z with y | x | x
  · rfl
  · cases x <;> (try cases ‹Use _›) <;> rfl
  · have e : (Keyed.recast i (Keyed.recast (Γ := Γ.beside i) Γ.u x)).Known ↔ x.Known := by cases x <;> rfl
    simp only [after, view, Ora.recast, Sum.map_inr, Adaptive.shown, Ora.answer, shown_some (Γ := Γ) i, e]
    split_ifs <;> cases x <;> rfl
theorem late : Late := fun Γ => by
  refine ⟨fun g a x σ i b => ⟨⟨σ.key.map (Three.Adaptive.held a.2 i), σ.keepers i, Three.Adaptive.kitsOf i σ.making⟩, ?_, fun m hm hi => ?_, ?_⟩,
    fun slots g a x σ i b => ⟨⟨σ.key.map (Pairs.Adaptive.held a.2 i), σ.keepers i, Pairs.Adaptive.runsOf i σ.runs⟩, ?_, fun m hm hi => ?_⟩⟩
  · simp only [Three.Adaptive.answer, b, eval_pure]; rfl
  · rw [Three.Adaptive.answer_asks a x hm hi, eval_map, eval_byParty, after_eq]; exact ⟨rfl, update_self i _ σ.keepers⟩
  · intro pid S J J' toss z e
    exact ⟨Three.Adaptive.mine i S z, by simp only [Three.Adaptive.kitsOf, e]; rfl, fun k => by
      rw [e]; exact Three.Adaptive.keep_part pid k (some ⟨S, J, J', some (toss, z)⟩)⟩
  · simp only [Pairs.Adaptive.answer, b, eval_pure]; rfl
  · rw [Pairs.Adaptive.answer_asks a x hm hi, eval_map, eval_byParty, after_eq]; exact ⟨rfl, update_self i _ σ.keepers⟩
theorem lateNeeds : LateNeeds := fun Γ i => by
  refine ⟨fun g a x => ⟨{ (Three.Adaptive.State.start : Three.Adaptive.State Γ) with
      keepers := fun _ => { (Keeper.empty : Three.Keeper _) with lists := fun _ => some ⟨0, [], [], 0, .released 0 0⟩ } }, rfl, fun key kits h => ?_⟩,
    fun slots g a x => ⟨{ (Pairs.Adaptive.State.start : Pairs.Adaptive.State slots Γ) with
      keepers := fun _ => { (Keeper.empty : Pairs.Keeper slots _) with seen := [0] } }, rfl, fun key runs h => ?_⟩⟩
  · have := (h.1 (.reclaim i 0 0) trivial rfl).1
    rw [Three.Adaptive.answer_asks a x (m := .reclaim i 0 0) trivial (i := i) rfl, eval_map, eval_byParty] at this
    simp [Three.Adaptive.alone, Three.Move.recast, Three.answer, Three.State.at, Three.reclaim, Keeper.empty, Three.Move.back] at this
    exact nomatch (this : some () = none)
  · have := congrArg Keeper.seen (h (.take i 0 0 0 0) trivial rfl).2
    rw [Pairs.Adaptive.answer_asks a x (m := .take i 0 0 0 0) trivial (i := i) rfl, eval_map, eval_byParty] at this
    simp only [Pairs.Adaptive.alone, Pairs.Move.recast, Pairs.answer, Pairs.State.at, eval_map, update_self] at this
    rw [eval_takeBlock_none _ _ _ _ (.inl rfl), eval_takeBlock_none _ _ _ _ (.inl rfl)] at this
    cases this
end Ogive.Witness.Adaptive
