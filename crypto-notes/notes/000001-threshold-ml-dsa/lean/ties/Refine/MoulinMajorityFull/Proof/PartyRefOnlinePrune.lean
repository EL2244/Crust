import Refine.MoulinMajorityFull.Proof.PartyRefMaps
import Refine.MoulinMajorityFull.Proof.PartyRefOnline
open moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull.RefOnline
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical alloc.collections.btree.map

local instance : LinearOrder participant.Run := Rel.runOrder
abbrev Waiting := BTreeMap participant.Run (participant.Run × Usize × host.Chain participant.runs.Done) Global

theorem forget_phases_spec (p : Participant) (runs : Slice participant.Run) (hr : Map.Rises p.signings.items) :
    Participant.forget_signings p runs ⦃ p' => (∃ w, p' = { p with signings := w }) ∧ Map.Rises p'.signings.items ∧
      ∀ j, Map.look p'.signings.items j = if j ∈ runs.val then none else Map.look p.signings.items j ⦄ := by
  unfold Participant.forget_signings Participant.forget_signings_loop
  refine Turns.span_loop _ (fun k s => (∃ w, s = { p with signings := w }) ∧ Map.Rises s.signings.items ∧
      ∀ j, Map.look s.signings.items j = if j ∈ runs.val.take k then none else Map.look p.signings.items j) _ _ _ _
    (by simp) ⟨⟨_, rfl⟩, hr, fun j => by simp⟩ ?_ ?_
  · intro i it it' s hi e ⟨⟨w, hw⟩, hs, hl⟩
    subst hw
    simp only [Participant.forget_signings_loop.body, e, bind_tc_ok]
    have hi' : i.val < runs.length := by simpa using hi
    refine spec_bind (Slice.index_usize_spec runs i hi') fun r hr' => ?_
    obtain ⟨m', em, hm, hlm⟩ := @Map.remove_eq participant.Run _ Global Rel.runOrder core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket participant.Run) (fun _ => rfl) Run.Insts.CoreCmpOrd Run.Insts.CoreCmpOrd
      Rel.run_cmp _ hs r
    rw [em, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨⟨m', rfl⟩, hm, fun j => ?_⟩⟩
    rw [hlm j, hl j, List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some]
    by_cases c : j = r
    · subst c
      rw [if_pos rfl, if_pos (List.mem_append_right _ (List.mem_singleton.2 hr'))]
    · have m : j ∈ List.take i.val runs.val ++ [runs.val[i.val]] ↔ j ∈ List.take i.val runs.val := by
        rw [List.mem_append, List.mem_singleton]; exact ⟨fun h => h.resolve_right (hr' ▸ c), Or.inl⟩
      rw [if_neg c]
      by_cases d : j ∈ List.take i.val runs.val
      · rw [if_pos d, if_pos (m.2 d)]
      · rw [if_neg d, if_neg (mt m.1 d)]
  · intro it it' s e ⟨⟨w, hw⟩, hs, hl⟩
    simp only [Participant.forget_signings_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨w, hw⟩, hs, fun j => by rw [hl j, List.take_of_length_le (by simp)]⟩

def lacking (bm : Waiting) (items : List (participant.Run × Std.Array U8 64#usize)) : List participant.Run :=
  (items.filter fun x => !(Map.look bm.items x.1).isSome).map Prod.fst

theorem prune_loop_spec (bm : Waiting) (hb : Map.Rises bm.items) (items : List (participant.Run × Std.Array U8 64#usize))
    (gone : alloc.vec.Vec participant.Run) (hsz : gone.val.length + items.length ≤ Usize.max) :
    Participant.prune_signings_loop ⟨items⟩ bm gone ⦃ g => g.val = gone.val ++ lacking bm items ⦄ := by
  unfold Participant.prune_signings_loop
  refine loop.spec_decr_nat (fun x => x.1.items.length)
    (fun x => ∃ pre, items = pre ++ x.1.items ∧ x.2.val = gone.val ++ lacking bm pre ∧
      x.2.val.length + x.1.items.length ≤ Usize.max) _ _ _ ?_ ⟨[], by simp, by simp [lacking], hsz⟩
  rintro ⟨⟨it⟩, g⟩ ⟨pre, e1, e2, e3⟩
  dsimp only at e1 e2 e3
  cases it with
  | nil =>
    simp only [Participant.prune_signings_loop.body,
      Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    refine (spec_ok _).2 ?_
    show (g : alloc.vec.Vec participant.Run).val = _
    rw [e2, e1, List.append_nil]
  | cons y rest =>
    simp only [Participant.prune_signings_loop.body,
      Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    obtain ⟨r0, v0⟩ := y
    show (do
      let b ← BTreeMap.contains_key core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket participant.Run)
        Run.Insts.CoreCmpOrd Run.Insts.CoreCmpOrd bm r0
      if b = true then ok (ControlFlow.cont ((⟨rest⟩ : Iter participant.Run (Std.Array U8 64#usize)), g))
      else do
        let gone1 ← g.push r0
        ok (ControlFlow.cont ((⟨rest⟩ : Iter participant.Run (Std.Array U8 64#usize)), gone1))) ⦃ _ ⦄
    rw [@Map.contains_key_eq participant.Run _ Global Rel.runOrder core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket participant.Run) (fun _ => rfl) Run.Insts.CoreCmpOrd Run.Insts.CoreCmpOrd
      Rel.run_cmp bm hb r0, bind_tc_ok]
    have ei : items = (pre ++ [(r0, v0)]) ++ rest := by rw [e1]; simp
    split
    · next hy =>
      refine (spec_ok _).2 ⟨⟨pre ++ [(r0, v0)], ei, ?_, ?_⟩, by simp⟩
      · rw [e2]; simp [lacking]; exact Option.isSome_iff_ne_none.1 hy
      · simp at e3 ⊢; omega
    · next hy =>
      have hg : g.val.length < Usize.max := by simp at e3; omega
      refine spec_bind (alloc.vec.Vec.push_spec g r0 hg) fun g' hg' => ?_
      refine (spec_ok _).2 ⟨⟨pre ++ [(r0, v0)], ei, ?_, ?_⟩, by simp⟩
      · have hn : (Map.look bm.items r0).isNone = true := by simpa using hy
        rw [hg', e2]; simp [lacking, hn]
      · rw [hg']; simp at e3 ⊢; omega

theorem mem_lacking (bm : Waiting) (items : List (participant.Run × Std.Array U8 64#usize)) (k : participant.Run) :
    k ∈ lacking bm items ↔ (Map.look items k).isSome ∧ (Map.look bm.items k).isNone := by
  simp only [lacking, List.mem_map, List.mem_filter, Map.look, Option.isSome_map, List.find?_isSome]
  constructor
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩; exact ⟨⟨x, hx, by simp⟩, by simpa using hn⟩
  · rintro ⟨⟨x, hx, e⟩, hn⟩
    have e' : x.1 = k := by simpa using e
    exact ⟨x, ⟨hx, by rw [e']; simpa using hn⟩, e'⟩

theorem rel_isSome {α β : Type} {R : α → β → Prop} {a : Option α} {b : Option β} (h : Option.Rel R a b) :
    a.isSome = b.isSome := by cases h <;> rfl

variable {X : MoulinMajority.Rust.Ext}
theorem prune_phases_ref {p : Participant} {q : PartyQ (DutyQ batch.Ready signing.Signing) batch.Ready ApprovalsQ}
    (h : MI X p q) (hsz : p.signings.items.length ≤ Usize.max) :
    Participant.prune_signings p ⦃ p' => MI X p' (SignerQ.PartyQ.prune q) ⦄ := by
  unfold Participant.prune_signings
  simp only [BTreeMap.iter, bind_tc_ok]
  refine spec_bind (prune_loop_spec p.waiting h.waiting.rises p.signings.items (alloc.vec.Vec.new participant.Run)
    (by simpa using hsz)) fun g hg => ?_
  refine spec_mono (forget_phases_spec p _ h.phases.rises) ?_
  rintro p' ⟨⟨w, rfl⟩, hr, hl⟩
  refine ⟨h.host, h.committee, h.keyGens, h.messages, ⟨hr, fun k => ?_, fun k' hk => ?_⟩, h.approvals, h.waiting, h.ready,
    h.started⟩
  · have hw := rel_isSome (h.waiting.holds k)
    have hv := h.phases.holds k
    have hm : k ∈ (alloc.vec.Vec.deref g).val ↔
        (Map.look p.signings.items k).isSome ∧ (Map.look p.waiting.items k).isNone := by
      rw [← mem_lacking]; simp [alloc.vec.Vec.deref, hg]
    rw [hl k]
    show Option.Rel _ _ (if (q.waiting (Rel.num k)).isSome then q.phases (Rel.num k) else none)
    by_cases hk : k ∈ (alloc.vec.Vec.deref g).val
    · rw [if_pos hk]
      obtain ⟨-, hn⟩ := hm.1 hk
      rw [if_neg (by rw [← hw]; simpa using hn)]; exact .none
    · rw [if_neg hk]
      by_cases hwk : (Map.look p.waiting.items k).isSome
      · rw [if_pos (hw ▸ hwk)]; exact hv
      · have hn : Map.look p.signings.items k = none := by
          by_contra c
          exact hk (hm.2 ⟨Option.isSome_iff_ne_none.2 c, by simpa using hwk⟩)
        rw [if_neg (by rw [← hw]; exact hwk), hn]; exact .none
  · show (if (q.waiting k').isSome then q.phases k' else none) = none
    rw [h.phases.onto k' hk]; simp
end Refine.MoulinMajorityFull.RefOnline
