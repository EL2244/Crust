import Block.Engine.Proof.RedrawPairBase
import Moulin.Proof.First.Alg.Poly
open Common
noncomputable section
namespace MoulinBlock.Engine
export Moulin (Base.head_honest)
export Moulin.Engine (Redraw.val)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {ρ : Rules G} {s : Crs G} {i : ℕ} {u u' : Secrets} {w w' : World G}

theorem under_rid_iff (d : Digest G) : Under i d.rid ↔ Under i d := by
  obtain ⟨t, l⟩ := d
  cases h : l.getLast? <;> simp [Under, Digest.rid, h]
theorem moved_under (hw : w.Sane ρ) {n : ℕ} {b : Run G} (hb : w.runs[n]? = some b) {d : Digest G}
    (hr : b.dg.rid.near = d.rid.near) (hd : d.2 ≠ []) (hm : Moved i n b) : Under i d := by
  have hb2 : b.dg.2 ≠ [] := fun e => by
    have := Digest.length_of_near hr
    simp only [Digest.rid, e, List.getLast?_nil, Option.toList_none] at this
    rw [List.getLast?_eq_some_getLast hd] at this; simp at this
  rw [← under_rid_iff, ← under_of_near hr, under_rid_iff]
  rcases hm with ⟨rfl, hl⟩ | ⟨hu, -⟩
  · obtain ⟨r, hr'⟩ : ∃ r, b.dg.2.getLast? = some r := ⟨_, List.getLast?_eq_some_getLast hb2⟩
    exact ⟨r, hr', b.party, hl, (hw.nonce n b hb r hr').1⟩
  · exact hu

variable (hl : Linked ρ i u u' w w')
include hl
theorem linked_find_eq {p : Run G → Bool} (hp : ∀ c a a', Rel ρ i u u' c a a' → p a' = p a) :
    ∃ n : ℕ, w.runs.find? p = w.runs[n]? ∧ w'.runs.find? p = w'.runs[n]? := by
  refine ⟨w.runs.findIdx p, List.find?_eq_getElem?_findIdx, ?_⟩
  rw [List.find?_eq_getElem?_findIdx]
  congr 1
  have e1 := List.findIdx_map w'.runs p id
  have e2 := List.findIdx_map w.runs p id
  rw [hl.map p hp] at e1
  exact e1.symm.trans e2
theorem linked_find_rel {p : Run G → Bool} (hp : ∀ c a a', Rel ρ i u u' c a a' → p a' = p a) :
    (w.runs.find? p = none ∧ w'.runs.find? p = none) ∨ ∃ (n : ℕ) (b b' : Run G), w.runs.find? p = some b ∧ w'.runs.find? p = some b' ∧
      w.runs[n]? = some b ∧ w'.runs[n]? = some b' ∧ Rel ρ i u u' n b b' := by
  obtain ⟨n, e, e'⟩ := linked_find_eq hl hp
  cases hb : w.runs[n]? with
  | none => exact .inl ⟨e.trans hb, e'.trans (hl.none hb)⟩
  | some b =>
    obtain ⟨b', hb', t⟩ := hl.runs n b hb
    exact .inr ⟨n, b, b', e.trans hb, e'.trans hb', hb, hb', t⟩
theorem linked_tag_one (d : Digest G) (j : Party G) : w'.nearTag .one d.rid j = (w.nearTag .one d.rid j).map fun τ =>
    if (honest d.1.old).head? = some j ∧ Under i d then { τ with dealing := τ.dealing + shift ρ u u' d.1 } else τ := by
  rw [hl.nearTag]
  rcases ht : w.nearTag .one d.rid j with _ | τ
  · rw [Option.map_none, Option.map_none]
  · obtain ⟨-, e1, e2, e3⟩ := World.nearTag_some ht
    have e4 : τ.dg.1 = d.1 := Digest.fst_of_near (d' := d.rid) e3
    have key : ((honest τ.dg.1.old).head? = some τ.party ∧ τ.echo = .one ∧ Under i τ.dg) ↔
        ((honest d.1.old).head? = some j ∧ Under i d) := by
      rw [e1, e2, e4, under_of_near e3, under_rid_iff]; exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, rfl, k.2⟩⟩
    rw [Option.map_some, Option.map_some, retag]
    by_cases c : (honest d.1.old).head? = some j ∧ Under i d
    · rw [if_pos (key.2 c), if_pos c, e4]
    · rw [if_neg (mt key.1 c), if_neg c]
theorem linked_far (hw : w.Sane ρ) {d : Digest G} (hd : d.2 ≠ []) (hu : ¬ Under i d) :
    (∀ j, w'.run d j = w.run d j) ∧ (∀ j, w'.nearTag .one d.rid j = w.nearTag .one d.rid j) ∧
    w'.point ρ s d = w.point ρ s d ∧ w'.points ρ s d = w.points ρ s d := by
  have same {p : Run G → Bool} (hp : ∀ c a a', Rel ρ i u u' c a a' → p a' = p a)
      (hr : ∀ b, p b = true → b.dg.rid.near = d.rid.near) : w'.runs.find? p = w.runs.find? p := by
    rcases linked_find_rel hl hp with ⟨e, e'⟩ | ⟨n, b, b', e, e', hb, -, t⟩
    · rw [e, e']
    · rw [e, e', t.1 fun m => hu (moved_under hw hb (hr b (List.find?_some e)) hd m)]
  have tg (j : Party G) : w'.nearTag .one d.rid j = w.nearTag .one d.rid j := by
    rw [linked_tag_one hl]; simp [hu]
  have hrun (j : Party G) : w'.run d j = w.run d j :=
    same (fun c a a' t => by rw [t.same]) fun b hb => by simp only [decide_eq_true_eq] at hb; rw [hb.2]
  have hpt : w'.point ρ s d = w.point ρ s d := by
    funext o p
    simp only [World.point, tg]
    rw [same (p := fun a => decide (a.Leads ∧ a.dg.rid.near = d.rid.near)) (fun c a a' t => by rw [t.same]; rfl)
      fun b hb => by simp only [decide_eq_true_eq] at hb; exact hb.2]
  refine ⟨hrun, tg, hpt, ?_⟩
  funext o
  cases o with
  | none => simp only [World.points, World.dealt, hpt]
  | some j =>
    simp only [World.points, World.holds, tg]
    rw [same (p := fun a => decide (a.party = j ∧ a.dg.rid.near = d.rid.near)) (fun c a a' t => by rw [t.same])
      fun b hb => by simp only [decide_eq_true_eq] at hb; exact hb.2]
theorem linked_parts (d : Digest G) :
    (w'.runs.find? fun a => decide (a.Leads ∧ a.dg.rid.near = d.rid.near)).elim 0 (·.parts ρ s) =
    (w.runs.find? fun a => decide (a.Leads ∧ a.dg.rid.near = d.rid.near)).elim 0 (·.parts ρ s) := by
  rcases linked_find_rel hl (p := fun a => decide (a.Leads ∧ a.dg.rid.near = d.rid.near)) (fun c a a' t => by rw [t.same]; rfl)
    with ⟨e, e'⟩ | ⟨n, b, b', e, e', -, -, t⟩
  · rw [e, e']
  · rw [e, e', Option.elim_some, Option.elim_some, t.same]; rfl
theorem linked_point_near {d : Digest G} (hu : Under i d) {h : Party G} (hh : (honest d.1.old).head? = some h)
    (ht : (w.nearTag .one d.rid h).isSome) (o : Option (Party G)) :
    w'.dealt ρ s d o = w.dealt ρ s d o + shift ρ u u' d.1 o := by
  have hm := (Base.head_honest hh).1
  have sl (j : Party G) : (if j ∈ d.1.old \ G.C then (w'.nearTag .one d.rid j).elim 0 (·.dealing) else 0) =
      (if j ∈ d.1.old \ G.C then (w.nearTag .one d.rid j).elim 0 (·.dealing) else 0) + if j = h then shift ρ u u' d.1 else 0 := by
    rw [linked_tag_one hl]
    by_cases e : j = h
    · subst e
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 ht
      rw [if_pos hm, if_pos hm, if_pos rfl, hτ, Option.map_some, if_pos ⟨hh, hu⟩, Option.elim_some, Option.elim_some]
    · rw [if_neg e, add_zero]
      have hn : ¬ ((honest d.1.old).head? = some j ∧ Under i d) := fun c => e (Option.some.inj (c.1.symm.trans hh))
      rcases w.nearTag .one d.rid j with _ | τ
      · rw [Option.map_none]
      · rw [Option.map_some, if_neg hn]
  have val (w : World G) : w.dealt ρ s d o = w.point ρ s d o none + ∑ j ∈ d.1.old, w.point ρ s d o (some j) := by
    rw [World.dealt, sum_insert (by simp), sum_image fun _ _ _ _ => Option.some.inj]
  have hub : w'.point ρ s d o none = w.point ρ s d o none := by
    simp only [World.point, linked_parts hl d]
    refine congrArg (·, (0 : Low → Common.Fq)) (funext fun p => congrArg _ (sum_congr rfl fun j hj => ?_))
    rw [sl j, if_neg (show j ≠ h from fun e => (mem_filter.1 hj).2 (by rw [e, hh])), add_zero]
  have seat (k : Party G) : w'.point ρ s d o (some k) =
      w.point ρ s d o (some k) + if k = h then shift ρ u u' d.1 o else 0 := by
    simp only [World.point, sl k, Pi.add_apply]
    split_ifs <;> rfl
  rw [val, val, hub, sum_congr rfl fun k _ => seat k, sum_add_distrib, sum_ite_eq', if_pos (mem_sdiff.1 hm).1, add_assoc]
end MoulinBlock.Engine.Redraw
