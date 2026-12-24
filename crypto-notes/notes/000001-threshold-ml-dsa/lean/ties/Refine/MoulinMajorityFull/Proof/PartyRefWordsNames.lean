import Refine.MoulinMajorityFull.Proof.PartyRefWordsList
open Common Rust
open MoulinMajority moulin_majority_full.signer.party
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
namespace RefWords
open Refine.MoulinMajorityFull.Code
variable [X : Rust.Ext]

omit [Rust.Ext] in
theorem mem_look {K V : Type} [LinearOrder K] (l : List (K × V)) (k : K) :
    (∃ v, (k, v) ∈ l) ↔ (Map.look l k).isSome := by
  simp only [Map.look, Option.isSome_map]
  constructor
  · rintro ⟨v, hv⟩
    rw [Option.isSome_iff_exists]
    cases h : l.find? (fun x => x.1 = k) with
    | none => exact absurd (List.find?_eq_none.1 h (k, v) hv) (by simp)
    | some x => exact ⟨x, rfl⟩
  · intro h
    rw [Option.isSome_iff_exists] at h
    obtain ⟨x, hx⟩ := h
    have hk : x.1 = k := by simpa using List.find?_some hx
    exact ⟨x.2, by rw [← hk]; exact List.mem_of_find?_eq_some hx⟩

omit [Rust.Ext] in
theorem insert_length {K V : Type} [LinearOrder K] (o : core.cmp.Ord K) (ho : Map.Cmp o)
    (m : alloc.collections.btree.map.BTreeMap K V Global) (hm : Map.Rises m.items) (k : K) (v : V) :
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal o m k v ⦃ r =>
      r.2.items.length ≤ m.items.length + 1 ⦄ := by
  simp only [alloc.collections.btree.map.BTreeMap.insert, Map.split_eq o ho k m.items hm, bind_tc_ok]
  refine (spec_ok _).2 ?_
  simp only [List.length_append, List.length_cons]
  have := filter_two_le (fun x : K × V => decide (x.1 < k)) (fun x => decide (k < x.1))
    (fun x hx => by simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hx ⊢; exact not_lt_of_gt hx) m.items
  simp at this ⊢; omega

omit [Rust.Ext] in
theorem names_loop_spec (l : List (Std.Array U8 64#usize × (Std.Array U8 64#usize × Option signer.values.Holding))) :
    Signer.withdraw_bytes_loop0 ⟨l⟩ ⟨[]⟩ ⦃ nm =>
      Rel.MapIs Rel.digOrder Rel.dig (fun _ _ => True) nm (fun d => if ∃ e ∈ l, Rel.dig e.2.1 = d then some () else none) ∧
      nm.items.length ≤ l.length ⦄ := by
  unfold Signer.withdraw_bytes_loop0
  refine items_loop l _ (fun pre nm => Rel.MapIs Rel.digOrder Rel.dig (fun _ _ => True) nm
      (fun d => if ∃ e ∈ pre, Rel.dig e.2.1 = d then some () else none) ∧ nm.items.length ≤ pre.length) _ _
    ⟨⟨List.Pairwise.nil, fun k => by simp [Map.look], fun k' _ => by simp⟩, by simp⟩ ?_ ?_
  · rintro pre ⟨k, n, hold⟩ rest nm e ⟨hm, hl⟩
    simp only [Signer.withdraw_bytes_loop0.body,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    change (do
      let (_, names1) ← alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8) nm n ()
      ok (ControlFlow.cont ((⟨rest⟩ : alloc.collections.btree.map.Iter _ _), names1))) ⦃ _ ⦄
    refine spec_bind (spec_both (Rel.MapIs.insert Rel.dig_inj Rel.dig_cmp hm n (v' := ()) trivial)
      (@insert_length _ _ Rel.digOrder _ Rel.dig_cmp nm hm.rises n ())) fun res hres => ?_
    obtain ⟨o, nm'⟩ := res
    obtain ⟨⟨-, hm'⟩, hl'⟩ := hres
    refine (spec_ok _).2 ⟨nm', rfl, ?_, by simp at hl' ⊢; omega⟩
    convert hm' using 1
    funext d
    by_cases c : d = Rel.dig n
    · subst c; simp
    · rw [Function.update_of_ne c]
      simp only [List.mem_append, List.mem_singleton]
      congr 1
      apply propext
      constructor
      · rintro ⟨e', h1 | rfl, h2⟩
        · exact ⟨e', h1, h2⟩
        · exact absurd h2.symm c
      · rintro ⟨e', h1, h2⟩; exact ⟨e', .inl h1, h2⟩
  · intro nm h
    simp only [Signer.withdraw_bytes_loop0.body,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    exact (spec_ok _).2 ⟨nm, rfl, h⟩

omit [Rust.Ext] in
theorem list_loop_spec (l : List (Std.Array U8 64#usize × Unit)) (hl : l.length < Usize.max) :
    Signer.withdraw_bytes_loop1 ⟨l⟩ (alloc.vec.Vec.new _) ⦃ v => v.val = l.map (·.1) ⦄ := by
  unfold Signer.withdraw_bytes_loop1
  refine items_loop l _ (fun pre v => v.val = pre.map (·.1)) _ _ rfl ?_ ?_
  · rintro pre ⟨k, u⟩ rest v e hv
    simp only [Signer.withdraw_bytes_loop1.body,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    have : pre.length < Usize.max := by have := congrArg List.length e; simp at this; omega
    refine spec_bind (alloc.vec.Vec.push_spec v k (by rw [hv]; simpa using this)) fun v' hv' => ?_
    exact (spec_ok _).2 ⟨v', rfl, by rw [hv', hv]; simp⟩
  · intro v hv
    simp only [Signer.withdraw_bytes_loop1.body,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩

omit [Rust.Ext] in
theorem look_of_mem {K V : Type} [LinearOrder K] {l : List (K × V)} (hr : Map.Rises l) {k : K} {v : V} (h : (k, v) ∈ l) :
    Map.look l k = some v := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    have hx := (List.pairwise_cons.1 hr).1
    rw [Map.look_cons]
    rcases List.mem_cons.1 h with e | e
    · subst e; simp
    · have : x.1 < k := hx _ e
      rw [if_neg (ne_of_lt this)]
      exact ih (List.pairwise_cons.1 hr).2 e

theorem listed_names {p q} (h : SIs p q) {nm : alloc.collections.btree.map.BTreeMap (Std.Array U8 64#usize) Unit Global}
    (hn : Rel.MapIs Rel.digOrder Rel.dig (fun _ _ => True) nm
      (fun d => if ∃ e ∈ p.messages.items, Rel.dig e.2.1 = d then some () else none)) (M : Bytes) :
    (fun a => ∃ n ∈ nm.items.map (·.1), a = Words.approval X.toTables (Rel.dig n) M) =
      fun a => ∃ n a' v, q.messages a' = some (n, v) ∧ a = Words.approval X.toTables n M := by
  funext a
  apply propext
  constructor
  · rintro ⟨n, hn1, rfl⟩
    obtain ⟨⟨n', u⟩, hu, rfl⟩ := List.mem_map.1 hn1
    have hs := (@mem_look _ _ Rel.digOrder nm.items n').1 ⟨u, hu⟩
    have hh := hn.holds n'
    revert hh hs
    generalize @Map.look _ _ Rel.digOrder nm.items n' = z
    intro hs hh
    rcases z with _ | _
    · cases hs
    · rcases hf : (if ∃ e ∈ p.messages.items, Rel.dig e.2.1 = Rel.dig n' then some () else none) with _ | _
      · rw [hf] at hh; cases hh
      · have ex : ∃ e ∈ p.messages.items, Rel.dig e.2.1 = Rel.dig n' := by
          by_contra c; rw [if_neg c] at hf; cases hf
        obtain ⟨e, he, hd⟩ := ex
        have hl := @look_of_mem _ _ Rel.digOrder _ h.messages.rises e.1 e.2 he
        have hq := h.messages.holds e.1
        rw [hl] at hq
        rcases hq2 : q.messages (Rel.dig e.1) with _ | ⟨n0, v0⟩
        · rw [hq2] at hq; cases hq
        · rw [hq2] at hq
          cases hq with
          | some hr =>
            have e0 : n0 = Rel.dig n' := hr.1.symm.trans hd
            exact ⟨n0, Rel.dig e.1, v0, hq2, congrArg (fun z => Words.approval X.toTables z M) e0.symm⟩
  · rintro ⟨n0, a', v0, hq, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, Rel.dig k = a' := by
      by_contra c; exact absurd (h.messages.onto a' fun k e => c ⟨k, e⟩) (by rw [hq]; simp)
    have hh := h.messages.holds k
    rw [hq] at hh
    rcases hz : @Map.look _ _ Rel.digOrder p.messages.items k with _ | e2
    · rw [hz] at hh; cases hh
    · rw [hz] at hh
      cases hh with
      | some hr =>
        have mem : (k, e2) ∈ p.messages.items := by
          have := (@mem_look _ _ Rel.digOrder p.messages.items k).2 (by rw [hz]; rfl)
          obtain ⟨v', hv'⟩ := this
          have := @look_of_mem _ _ Rel.digOrder _ h.messages.rises k v' hv'
          rw [hz] at this; cases this; exact hv'
        have hF : (if ∃ e ∈ p.messages.items, Rel.dig e.2.1 = Rel.dig e2.1 then some () else none) = some () :=
          if_pos ⟨(k, e2), mem, rfl⟩
        have hh2 := hn.holds e2.1
        rw [hF] at hh2
        rcases hz2 : @Map.look _ _ Rel.digOrder nm.items e2.1 with _ | u
        · rw [hz2] at hh2; cases hh2
        · have hm2 : (e2.1, u) ∈ nm.items := by
            obtain ⟨v', hv'⟩ := (@mem_look _ _ Rel.digOrder nm.items e2.1).2 (by rw [hz2]; rfl)
            have := @look_of_mem _ _ Rel.digOrder _ hn.rises e2.1 v' hv'
            rw [hz2] at this; cases this; exact hv'
          exact ⟨e2.1, List.mem_map.2 ⟨(e2.1, u), hm2, rfl⟩, by rw [hr.1]⟩

theorem withdraw_bytes_spec {p q} (h : SIs p q) (hf : p.participant.waiting.items.length < Usize.max)
    (hm : p.messages.items.length < Usize.max) (msg : Slice U8) :
    Signer.withdraw_bytes p msg ⦃ r => SIs r.2 (Words.takeBack q fun a =>
      ∃ n a' v, q.messages a' = some (n, v) ∧ a = Words.approval X.toTables n (bytes msg.val)) ⦄ := by
  unfold Signer.withdraw_bytes
  simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, alloc.collections.btree.map.BTreeMap.iter, bind_tc_ok]
  refine spec_bind (names_loop_spec p.messages.items) fun nm ⟨hn, hl⟩ => ?_
  refine spec_bind (list_loop_spec nm.items (by omega)) fun v hv => ?_
  refine spec_mono (take_back_names_spec h hf _ msg) fun r hr => ?_
  rw [Code.deref_val, hv, listed_names h hn] at hr
  exact hr

theorem withdraw_ref {p q} (h : SIs p q) (hf : p.participant.waiting.items.length < Usize.max)
    (hn : p.messages.items.length < Usize.max) {ctx m : Bytes} {s : Slice U8}
    (hm : ctx.length ≤ 255 ∧ bytes s.val = formatted ctx m) {y} (hy : Words.withdraw X.toTables q ctx m = .ok y) :
    Signer.withdraw_bytes p s ⦃ r => SIs r.2 y.2 ⦄ := by
  unfold Words.withdraw at hy
  rw [if_neg (by omega)] at hy
  obtain rfl := (Result.ok_injective hy).symm
  refine spec_mono (withdraw_bytes_spec h hf hn s) fun r hr => ?_
  rw [hm.2] at hr
  exact hr

theorem unvouch_ref {p q} (h : SIs p q) (hf : p.participant.waiting.items.length < Usize.max)
    (hn : p.messages.items.length < Usize.max) {rb : Bytes} {s : Slice U8} (hm : bytes s.val = X.holding rb)
    {y} (hy : Words.unvouch X.toTables q rb = .ok y) :
    Signer.withdraw_bytes p s ⦃ r => SIs r.2 y.2 ⦄ := by
  unfold Words.unvouch at hy
  obtain rfl := (Result.ok_injective hy).symm
  refine spec_mono (withdraw_bytes_spec h hf hn s) fun r hr => ?_
  rw [hm] at hr
  exact hr
end RefWords
end Refine.MoulinMajorityFull
