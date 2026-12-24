import Moulin.Proof.Engine.TossPlan
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {w : World G} {e e' : Echo} {d d' : Digest G} {v : Val G} {j : Party G}

@[simp] theorem World.bare_bare : w.bare.bare = w.bare := by
  simp [World.bare, List.map_map, Function.comp_def]
@[simp] theorem World.bare_fix : (w.fix e d v).bare = w.bare := by
  simp only [World.bare, World.fix, List.map_map, World.mk.injEq, true_and, and_true]
  exact List.map_congr_left fun τ _ => by simp only [Function.comp]; split <;> rfl
@[simp] theorem World.bare_empty : (World.empty : World G).bare = .empty := rfl
@[simp] theorem World.runs_bare : w.bare.runs = w.runs := rfl
@[simp] theorem World.runs_fix : (w.fix e d v).runs = w.runs := rfl
theorem World.tag_map {w' : World G} {f : Tag G → Tag G} (hw : w'.tags = w.tags.map f)
    (hf : ∀ τ, (f τ).party = τ.party ∧ (f τ).echo = τ.echo ∧ (f τ).dg = τ.dg) : w'.tag e d j = (w.tag e d j).map f := by
  rw [World.tag, World.tag, hw, List.find?_map]
  congr 2; funext τ
  simp only [Function.comp, (hf τ).1, (hf τ).2.1, (hf τ).2.2]
theorem World.nearTag_map {w' : World G} {f : Tag G → Tag G} (hw : w'.tags = w.tags.map f)
    (hf : ∀ τ, (f τ).party = τ.party ∧ (f τ).echo = τ.echo ∧ (f τ).dg = τ.dg) : w'.nearTag e d j = (w.nearTag e d j).map f := by
  rw [World.nearTag, World.nearTag, hw, List.find?_map]
  congr 2; funext τ
  simp only [Function.comp, (hf τ).1, (hf τ).2.1, (hf τ).2.2]
theorem World.tag_bare : w.bare.tag e d j = (w.tag e d j).map fun τ => { τ with coin := none } :=
  World.tag_map rfl fun _ => ⟨rfl, rfl, rfl⟩
theorem World.nearTag_bare : w.bare.nearTag e d j = (w.nearTag e d j).map fun τ => { τ with coin := none } :=
  World.nearTag_map rfl fun _ => ⟨rfl, rfl, rfl⟩
theorem World.tag_fix' : (w.fix e d v).tag e' d' j =
    (w.tag e' d' j).map fun τ => if τ.echo = e ∧ τ.dg = d then { τ with coin := v.1 } else τ :=
  World.tag_map (w := w) (w' := w.fix e d v) rfl fun τ => by split <;> exact ⟨rfl, rfl, rfl⟩
theorem World.nearTag_fix : (w.fix e d v).nearTag e' d' j =
    (w.nearTag e' d' j).map fun τ => if τ.echo = e ∧ τ.dg = d then { τ with coin := v.1 } else τ :=
  World.nearTag_map (w := w) (w' := w.fix e d v) rfl fun τ => by split <;> exact ⟨rfl, rfl, rfl⟩
theorem World.tag_fix (hj : j ∈ d'.1.old) : (w.fix e d v).tag e' d' j =
    (w.tag e' d' j).map fun τ => if e' = e ∧ d' = d then { τ with coin := v.1 } else τ := by
  rw [World.tag_fix']
  cases h : w.tag e' d' j with
  | none => rfl
  | some τ => obtain ⟨-, -, rfl, rfl⟩ := World.tag_some_old hj h; rfl
@[simp] theorem World.isSome_tag_bare : (w.bare.tag e d j).isSome = (w.tag e d j).isSome := by
  rw [World.tag_bare, Option.isSome_map]
@[simp] theorem World.isSome_tag_fix : ((w.fix e d v).tag e' d' j).isSome = (w.tag e' d' j).isSome := by
  rw [World.tag_fix', Option.isSome_map]
@[simp] theorem World.isSome_nearTag_bare : (w.bare.nearTag e d j).isSome = (w.nearTag e d j).isSome := by
  rw [World.nearTag_bare, Option.isSome_map]
@[simp] theorem World.isSome_nearTag_fix : ((w.fix e d v).nearTag e' d' j).isSome = (w.nearTag e' d' j).isSome := by
  rw [World.nearTag_fix, Option.isSome_map]
theorem World.isSome_tag : (w.tag e d j).isSome ↔ ∃ τ ∈ w.tags, τ.party = j ∧ τ.echo = e ∧ τ.dg.held j = d.held j :=
  World.tag_isSome
@[simp] theorem World.tagged_bare : w.bare.Tagged e d ↔ w.Tagged e d := by simp [World.Tagged]
@[simp] theorem World.nearTagged_bare : w.bare.NearTagged e d ↔ w.NearTagged e d := by simp [World.NearTagged]
@[simp] theorem World.nearTagged_fix : (w.fix e d v).NearTagged e' d' ↔ w.NearTagged e' d' := by simp [World.NearTagged]
@[simp] theorem World.tests_bare : w.bare.Tests j e d ↔ w.Tests j e d := by simp [World.Tests]
@[simp] theorem World.held_bare : w.bare.Held e d ↔ w.Held e d := by simp [World.Held]
@[simp] theorem World.shows_bare : w.bare.Shows e d ↔ w.Shows e d := by simp [World.Shows]
@[simp] theorem World.shows_fix : (w.fix e d v).Shows e' d' ↔ w.Shows e' d' := by simp [World.Shows]
@[simp] theorem World.aim_bare (x : Move F) : w.bare.aim x = w.aim x := by cases x <;> rfl
@[simp] theorem World.aim_fix (x : Move F) : (w.fix e d v).aim x = w.aim x := by cases x <;> rfl
theorem mem_of_head_honest {P : Finset (Party G)} (h : (honest P).head? = some j) : j ∈ P \ G.C :=
  (Finset.mem_sort _).1 (List.mem_of_mem_head? h)
theorem exists_head_honest {P : Finset (Party G)} (h : (P \ G.C).Nonempty) : ∃ j, (honest P).head? = some j := by
  obtain ⟨i, hi⟩ := h
  cases hh : (honest P).head? with
  | some j => exact ⟨j, rfl⟩
  | none =>
    have : i ∈ honest P := (Finset.mem_sort _).2 hi
    rw [List.head?_eq_none_iff.1 hh] at this; cases this
theorem Echo.Tossed.pieces (he : e.Tossed) (t : Task G) : e.pieces t = t.old := by
  rcases he with rfl | rfl | rfl <;> rfl
theorem World.Held.coin_fix (h : w.Held e d) (he : e.Tossed) : (w.fix e d v).coin e d = v.1 := by
  obtain ⟨-, hne, ht⟩ := h
  rw [he.pieces] at hne ht
  obtain ⟨i, hi⟩ := exists_head_honest hne
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (ht i (mem_of_head_honest hi))
  simp [World.coin, hi, World.tag_fix (mem_sdiff.1 (mem_of_head_honest hi)).1, hτ]
theorem World.lookup_fix : (w.fix .four d v).fours.lookup d.near = some v.2 := by simp [World.fix]
theorem World.Grows.isSome_tag {w' : World G} (h : w.Grows w') (ht : (w.tag e d j).isSome) : (w'.tag e d j).isSome := by
  obtain ⟨τ, hτ, h'⟩ := World.isSome_tag.1 ht
  exact World.isSome_tag.2 ⟨τ, h.tags.subset hτ, h'⟩
theorem lot_snd (ρ : Rules G) : (lot ρ e d).2 = e := rfl
end Moulin.Engine
