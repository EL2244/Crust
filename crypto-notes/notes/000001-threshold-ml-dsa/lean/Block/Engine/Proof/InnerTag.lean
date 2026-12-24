import Block.Engine.Proof.Inner
import Block.Engine.Proof.Simulator
noncomputable section
namespace MoulinBlock.Engine
open Classical Finset
variable {G : Setup} {d d' : Digest G} {i j : Party G} {w w' : World G} {e : Echo} {τ : Tag G}

theorem World.tag_some (h : w.tag e d j = some τ) : τ ∈ w.tags ∧ τ.party = j ∧ τ.echo = e ∧ τ.dg.held j = d.held j :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem World.nearTag_some (h : w.nearTag e d j = some τ) : τ ∈ w.tags ∧ τ.party = j ∧ τ.echo = e ∧ τ.dg.near = d.near :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem World.tag_isSome : (w.tag e d j).isSome ↔ ∃ τ ∈ w.tags, τ.party = j ∧ τ.echo = e ∧ τ.dg.held j = d.held j := by
  simp [World.tag]
theorem World.nearTag_isSome : (w.nearTag e d j).isSome ↔ ∃ τ ∈ w.tags, τ.party = j ∧ τ.echo = e ∧ τ.dg.near = d.near := by
  simp [World.nearTag]
theorem World.tag_isSome_old (h : j ∈ d.1.old) : (w.tag e d j).isSome ↔ ∃ τ ∈ w.tags, τ.party = j ∧ τ.echo = e ∧ τ.dg = d := by
  simp only [World.tag_isSome, Digest.held_eq_old h]
theorem World.tag_old (h : j ∈ d.1.old) : w.tag e d j = w.tags.find? fun τ => τ.party = j ∧ τ.echo = e ∧ τ.dg = d := by
  simp only [World.tag, Digest.held_eq_old h]
theorem World.tag_some_old (h : j ∈ d.1.old) (h' : w.tag e d j = some τ) : τ ∈ w.tags ∧ τ.party = j ∧ τ.echo = e ∧ τ.dg = d :=
  have := World.tag_some h'; ⟨this.1, this.2.1, this.2.2.1, (Digest.held_eq_old h).1 this.2.2.2⟩
theorem World.tag_new (h : j ∉ d.1.old) : w.tag e d j = w.nearTag e d j := by
  simp only [World.tag, World.nearTag, Digest.held_eq_new h]
theorem World.tag_of_not (h : ¬ d.1.Hands) : w.tag e d j = w.tags.find? fun τ => τ.party = j ∧ τ.echo = e ∧ τ.dg = d := by
  simp only [World.tag, Digest.held_eq_of_not h]
theorem World.nearTag_of_not (h : ¬ d.1.Hands) : w.nearTag e d j = w.tag e d j := by
  have (x : Digest G) : x.near = d.near ↔ x = d := ⟨fun e => (Digest.eq_of_near e.symm h).symm, fun e => e ▸ rfl⟩
  simp only [World.tag_of_not h, World.nearTag, this]
theorem World.nearTag_congr (h : d.near = d'.near) : w.nearTag e d = w.nearTag e d' := by
  funext j; simp only [World.nearTag, h]
@[simp] theorem World.nearTag_near : w.nearTag e d.near = w.nearTag e d := World.nearTag_congr d.near_near
theorem World.tag_congr (h : d.held j = d'.held j) : w.tag e d j = w.tag e d' j := by simp only [World.tag, h]
theorem World.nearTag_of_tag (h : (w.tag e d j).isSome) : (w.nearTag e d j).isSome := by
  obtain ⟨τ, hτ, h1, h2, h3⟩ := World.tag_isSome.1 h
  exact World.nearTag_isSome.2 ⟨τ, hτ, h1, h2, Digest.near_of_held h3⟩
theorem World.tag_mono (h : w.tags ⊆ w'.tags) (ht : (w.tag e d j).isSome) : (w'.tag e d j).isSome := by
  obtain ⟨τ, hτ, h'⟩ := World.tag_isSome.1 ht; exact World.tag_isSome.2 ⟨τ, h hτ, h'⟩
theorem World.nearTag_mono (h : w.tags ⊆ w'.tags) (ht : (w.nearTag e d j).isSome) : (w'.nearTag e d j).isSome := by
  obtain ⟨τ, hτ, h'⟩ := World.nearTag_isSome.1 ht; exact World.nearTag_isSome.2 ⟨τ, h hτ, h'⟩

theorem World.Tagged.near (h : w.Tagged e d) : w.NearTagged e d := fun j hj => World.nearTag_of_tag (h j hj)
theorem World.nearTagged_congr (h : d.near = d'.near) : w.NearTagged e d ↔ w.NearTagged e d' := by
  simp only [World.NearTagged, World.nearTag_congr h, Digest.fst_of_near h]
theorem World.NearTagged.of_near (h : w.NearTagged e d) (h' : d.near = d'.near) : w.NearTagged e d' :=
  (World.nearTagged_congr h').1 h
@[simp] theorem World.nearTagged_near : w.NearTagged e d.near ↔ w.NearTagged e d := World.nearTagged_congr d.near_near
theorem World.nearTagged_of_not (h : ¬ d.1.Hands) : w.NearTagged e d ↔ w.Tagged e d := by
  simp only [World.NearTagged, World.Tagged, World.nearTag_of_not h]
theorem World.tagged_four (h : d.1.Ok) : w.Tagged .four d ↔ w.NearTagged .four d := by
  by_cases m : d.1.Hands
  · exact forall₂_congr fun j hj => by rw [World.tag_new (disjoint_right.1 (h.disjoint m) (mem_sdiff.1 hj).1)]
  · exact (World.nearTagged_of_not m).symm
theorem World.tests_old (h : i ∈ d.1.old) : w.Tests i e d ↔ w.Tagged e d := by rw [World.Tests, if_pos h]
theorem World.Tests.old (h : w.Tests i e d) (hi : i ∈ d.1.old) : w.Tagged e d := (World.tests_old hi).1 h
theorem World.Tests.near (h : w.Tests i e d) : w.NearTagged e d := by
  unfold World.Tests at h; split at h
  · exact h.near
  · exact h
theorem World.Tagged.tests (h : w.Tagged e d) (i : Party G) : w.Tests i e d := by
  unfold World.Tests; split
  · exact h
  · exact h.near
theorem World.tests_four (h : d.1.Ok) : w.Tests i .four d ↔ w.Tagged .four d :=
  ⟨fun h' => (World.tagged_four h).2 h'.near, fun h' => h'.tests i⟩
theorem World.Tagged.mono (h : w.Tagged e d) (h' : w.tags ⊆ w'.tags) : w'.Tagged e d := fun j hj => World.tag_mono h' (h j hj)
theorem World.NearTagged.mono (h : w.NearTagged e d) (h' : w.tags ⊆ w'.tags) : w'.NearTagged e d :=
  fun j hj => World.nearTag_mono h' (h j hj)
theorem World.Tests.mono (h : w.Tests i e d) (h' : w.tags ⊆ w'.tags) : w'.Tests i e d := by
  unfold World.Tests at h ⊢; split_ifs at h ⊢
  · exact h.mono h'
  · exact h.mono h'
theorem World.tests_of_tags (h : w'.tags = w.tags) : w'.Tests i e d ↔ w.Tests i e d :=
  ⟨fun h' => h'.mono (h ▸ List.Subset.refl _), fun h' => h'.mono (h ▸ List.Subset.refl _)⟩

theorem World.holds_of_near (h : d.rid.near = d'.rid.near) : w.holds d = w.holds d' := by
  have h1 : d.1 = d'.1 := Digest.fst_of_near (d := d.rid) (d' := d'.rid) h
  funext j; simp only [World.holds, h, h1, World.nearTag_congr h]
variable {ρ : Rules G} {s : Crs G}
theorem World.point_of_near (h : d.rid.near = d'.rid.near) : w.point ρ s d = w.point ρ s d' := by
  have h1 : d.1 = d'.1 := Digest.fst_of_near (d := d.rid) (d' := d'.rid) h
  funext o o'; unfold World.point; rw [h, h1, World.nearTag_congr h]
theorem World.points_of_near (h : d.rid.near = d'.rid.near) : w.points ρ s d = w.points ρ s d' := by
  have h1 : d.1 = d'.1 := Digest.fst_of_near (d := d.rid) (d' := d'.rid) h
  funext o; unfold World.points World.dealt; rw [World.holds_of_near h, World.point_of_near h, h1]
@[simp] theorem World.points_near : w.points ρ s d.near = w.points ρ s d := World.points_of_near d.near_rid_near
end MoulinBlock.Engine
