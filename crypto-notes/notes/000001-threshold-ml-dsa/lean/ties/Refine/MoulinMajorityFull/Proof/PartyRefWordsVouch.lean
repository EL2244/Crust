import Refine.MoulinMajorityFull.Proof.PartyRefWordsNames
open Rust
open MoulinMajority moulin_majority_full.signer.party
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
namespace RefWords
open Refine.MoulinMajorityFull.Code
variable [X : Rust.Ext]

abbrev Held := Std.Array U8 64#usize × (Std.Array U8 64#usize × Option signer.values.Holding)

omit [Rust.Ext] in
theorem vouch_loop_spec (l : List Held) (hr : @Map.Rises _ _ Rel.digOrder l) :
    Signer.withdraw_vouches_loop0 ⟨l⟩ ⟨[]⟩ ⦃ vm => @Map.Rises _ _ Grant.order vm.items ∧
      (∀ n a v, @Map.look _ _ Grant.order vm.items (n, a) = some v ↔ ∃ e ∈ l, e.2.1 = n ∧ e.1 = a ∧ e.2.2 = some v) ∧
      vm.items.length ≤ l.length ⦄ := by
  unfold Signer.withdraw_vouches_loop0
  refine items_loop l _ (fun pre vm => @Map.Rises _ _ Grant.order vm.items ∧
      (∀ n a v, @Map.look _ _ Grant.order vm.items (n, a) = some v ↔ ∃ e ∈ pre, e.2.1 = n ∧ e.1 = a ∧ e.2.2 = some v) ∧
      vm.items.length ≤ pre.length) _ _ (by refine ⟨?_, ?_, ?_⟩ <;> simp [Map.Rises, Map.look]) ?_ ?_
  · rintro pre ⟨ap, nm, hold⟩ rest vm e ⟨hvr, hv, hl⟩
    have below : ∀ e' ∈ pre, e'.1 ≠ ap := by
      let _ := Rel.digOrder
      intro e' he' c
      have : @Map.Rises _ _ Rel.digOrder (pre ++ (ap, nm, hold) :: rest) := e ▸ hr
      have := List.pairwise_append.1 this
      exact lt_irrefl _ (c ▸ this.2.2 e' he' (ap, nm, hold) (by simp))
    simp only [Signer.withdraw_vouches_loop0.body,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    cases hold with
    | none =>
      refine (spec_ok _).2 ⟨vm, rfl, hvr, fun n a v => ?_, by simp; omega⟩
      rw [hv]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨e', h1, h2⟩; exact ⟨e', .inl h1, h2⟩
      · rintro ⟨e', h1 | rfl, h2⟩
        · exact ⟨e', h1, h2⟩
        · simp at h2
    | some hh =>
      simp only [Code.vec_clone, bind_tc_ok]
      obtain ⟨vm', ev, hr', hl'⟩ := @Map.insert_eq Grant.Key _ Global Grant.order core.core.clone.CloneGlobal Grant.ord
        Grant.ord_cmp vm hvr (nm, ap) hh
      change (do
        let (_, vouched1) ← alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal Grant.ord vm (nm, ap) hh
        ok (ControlFlow.cont ((⟨rest⟩ : alloc.collections.btree.map.Iter _ _), vouched1))) ⦃ _ ⦄
      have hlen := @insert_length _ _ Grant.order Grant.ord Grant.ord_cmp vm hvr (nm, ap) hh
      rw [ev] at hlen
      replace hlen := (spec_ok _).1 hlen
      rw [ev, bind_tc_ok]
      refine (spec_ok _).2 ⟨vm', rfl, hr', fun n a v => ?_, by simp at hlen ⊢; omega⟩
      rw [hl']
      simp only [List.mem_append, List.mem_singleton]
      by_cases c : (n, a) = (nm, ap)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
        rw [if_pos rfl]
        constructor
        · rintro ⟨⟩; exact ⟨_, .inr rfl, rfl, rfl, rfl⟩
        · rintro ⟨e', h1 | rfl, h2, h3, h4⟩
          · exact absurd h3 (below e' h1)
          · simpa using h4
      · rw [if_neg c, hv]
        constructor
        · rintro ⟨e', h1, h2⟩; exact ⟨e', .inl h1, h2⟩
        · rintro ⟨e', h1 | rfl, h2, h3, h4⟩
          · exact ⟨e', h1, h2, h3, h4⟩
          · exact absurd (by rw [← h2, ← h3]) c
  · intro vm h
    simp only [Signer.withdraw_vouches_loop0.body,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    exact (spec_ok _).2 ⟨vm, rfl, h⟩

omit [Rust.Ext] in
theorem vouch_list_spec (l : List (Grant.Key × alloc.vec.Vec U8)) (hl : l.length < Usize.max) :
    Signer.withdraw_vouches_loop1 ⟨l⟩ (alloc.vec.Vec.new _) ⦃ v => v.val = l.map (fun x => (x.1.1, x.2)) ⦄ := by
  unfold Signer.withdraw_vouches_loop1
  refine items_loop l _ (fun pre v => v.val = pre.map (fun x => (x.1.1, x.2))) _ _ rfl ?_ ?_
  · rintro pre ⟨⟨n, a⟩, hb⟩ rest v e hv
    simp only [Signer.withdraw_vouches_loop1.body,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok,
      Code.vec_clone]
    have : pre.length < Usize.max := by have := congrArg List.length e; simp at this; omega
    refine spec_bind (alloc.vec.Vec.push_spec v (n, hb) (by rw [hv]; simpa using this)) fun v' hv' => ?_
    exact (spec_ok _).2 ⟨v', rfl, by rw [hv', hv]; simp⟩
  · intro v hv
    simp only [Signer.withdraw_vouches_loop1.body,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩

theorem withdrawVouches_ref {p q} (h : SIs p q) (hf : p.participant.waiting.items.length < Usize.max)
    (hn : p.messages.items.length < Usize.max) {y} (hy : Words.withdrawVouches X.toTables q = .ok y) :
    Signer.withdraw_vouches p ⦃ r => SIs r.2 y.2 ⦄ := by
  unfold Words.withdrawVouches at hy
  obtain rfl := (Result.ok_injective hy).symm
  unfold Signer.withdraw_vouches
  simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, alloc.collections.btree.map.BTreeMap.iter, bind_tc_ok]
  refine spec_bind (vouch_loop_spec p.messages.items h.messages.rises) fun vm ⟨hvr, hv, hl⟩ => ?_
  refine spec_bind (vouch_list_spec vm.items (by omega)) fun v hvl => ?_
  refine spec_mono (take_back_each_spec h hf _) fun r hr => ?_
  rw [Code.deref_val, hvl] at hr
  have eA : (fun a => ∃ x ∈ vm.items.map (fun x => (x.1.1, x.2)), a = Words.approval X.toTables (Rel.dig x.1) (bytes x.2.val)) =
      fun a => ∃ n a' hb, q.messages a' = some (n, some hb) ∧ a = Words.approval X.toTables n hb := by
    funext a
    apply propext
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨⟨⟨n, ap⟩, hb⟩, hx0, rfl⟩ := List.mem_map.1 hx
      have hlk := @look_of_mem _ _ Grant.order _ hvr _ _ hx0
      obtain ⟨e, he, h1, h2, h3⟩ := (hv n ap hb).1 hlk
      have hl2 := @look_of_mem _ _ Rel.digOrder _ h.messages.rises e.1 e.2 he
      have hq := h.messages.holds e.1
      rw [hl2] at hq
      rcases hq2 : q.messages (Rel.dig e.1) with _ | ⟨n0, v0⟩
      · rw [hq2] at hq; cases hq
      · rw [hq2] at hq
        cases hq with
        | some hr2 =>
          obtain ⟨r1, r2⟩ := hr2
          rw [h3] at r2
          simp only [Option.map_some] at r2
          refine ⟨n0, Rel.dig e.1, bytes hb.val, by rw [hq2, ← r2], ?_⟩
          show Words.approval X.toTables (Rel.dig n) (bytes hb.val) = Words.approval X.toTables n0 (bytes hb.val)
          rw [← h1, r1]
    · rintro ⟨n0, a', hb0, hq, rfl⟩
      obtain ⟨k, rfl⟩ : ∃ k, Rel.dig k = a' := by
        by_contra c; exact absurd (h.messages.onto a' fun k e => c ⟨k, e⟩) (by rw [hq]; simp)
      have hh := h.messages.holds k
      rw [hq] at hh
      rcases hz : @Map.look _ _ Rel.digOrder p.messages.items k with _ | e2
      · rw [hz] at hh; cases hh
      · rw [hz] at hh
        cases hh with
        | some hr2 =>
          obtain ⟨r1, r2⟩ := hr2
          rcases hh2 : e2.2 with _ | hv0
          · rw [hh2] at r2; cases r2
          · rw [hh2] at r2
            simp only [Option.map_some, Option.some.injEq] at r2
            have mem : (k, e2) ∈ p.messages.items := by
              obtain ⟨v', hv'⟩ := (@mem_look _ _ Rel.digOrder p.messages.items k).2 (by rw [hz]; rfl)
              have := @look_of_mem _ _ Rel.digOrder _ h.messages.rises k v' hv'
              rw [hz] at this; cases this; exact hv'
            have hl3 : @Map.look _ _ Grant.order vm.items (e2.1, k) = some hv0 :=
              (hv e2.1 k hv0).2 ⟨(k, e2), mem, rfl, rfl, hh2⟩
            obtain ⟨u, hu⟩ := (@mem_look _ _ Grant.order vm.items (e2.1, k)).2 (by rw [hl3]; rfl)
            have := @look_of_mem _ _ Grant.order _ hvr _ _ hu
            rw [hl3] at this; cases this
            refine ⟨(e2.1, hv0), List.mem_map.2 ⟨((e2.1, k), hv0), hu, rfl⟩, ?_⟩
            show Words.approval X.toTables n0 hb0 = Words.approval X.toTables (Rel.dig e2.1) (bytes hv0.val)
            rw [r1, r2]
  rw [eA] at hr
  exact hr
end RefWords
end Refine.MoulinMajorityFull
