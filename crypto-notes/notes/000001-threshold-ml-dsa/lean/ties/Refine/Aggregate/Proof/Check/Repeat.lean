import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Outer.Proof.Reader.RefPure
import Refine.Aggregate.Proof.Check.MathRepeat
import Refine.Aggregate.Proof.Check.RepeatMap
import Refine.Aggregate.Proof.Messages.Loop
import Refine.Aggregate.Proof.Table.MathPoints
import Rust.AggregateVerify.Funs.KeyList
open Refine.Aggregate.Messages aggregate_verify.api.public_key aggregate_verify.key_list aggregate_verify.register aggregate_verify.register.draws

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

theorem first_repeat_spec {T : Type} {inst : core.cmp.Ord T} {c} (h : Lawful inst c) (cp) (v : Slice T) :
    first_repeat inst cp v ⦃ r => r = none ↔ v.val.Nodup ⦄ := by
  unfold first_repeat first_repeat_loop
  simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, bind_tc_ok]
  refine range_loop _ _ (fun k m => RepeatHolds c m (v.val.take k) ∧ (v.val.take k).Nodup) _ ?_ ?_ _ _
    ⟨⟨by simp, by simp⟩, by simp⟩
  · rintro i it it' m hi ⟨hm, hn⟩ e
    simp only [first_repeat_loop.body, e, bind_tc_ok]
    have hi' : i.val < v.val.length := by simpa using hi
    step as ⟨t, ht⟩
    have ht' : v.val.take (i.val + 1) = v.val.take i.val ++ [t] := by rw [ht, List.take_succ_eq_append_getElem hi']
    step with repeat_insert h _ m hm as ⟨o, m', h1, h2⟩
    cases o with
    | none =>
      refine (WP.spec_ok _).2 (.inl ⟨_, rfl, ht' ▸ h2 rfl, ?_⟩)
      rw [ht', List.nodup_append]
      exact ⟨hn, by simp, fun a ha b hb q => h1.1 rfl (by rw [← List.mem_singleton.1 hb, ← q]; exact ha)⟩
    | some j =>
      refine (WP.spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun q => ?_⟩)
      have := q.sublist (List.take_sublist (i.val + 1) v.val)
      rw [ht', List.nodup_append] at this
      have ht : t ∈ v.val.take i.val := by simpa using h1
      exact this.2.2 t ht t (by simp) rfl
  · rintro it it' m k hk ⟨_, hn⟩ e
    simp only [first_repeat_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, iff_of_true rfl ?_⟩
    rwa [List.take_of_length_le (by simpa using hk)] at hn

theorem insert_items {T V : Type} {inst : core.cmp.Ord T} {c} (h : Lawful inst c) (A)
    (m : alloc.collections.btree.map.BTreeMap T V Global) (hp : (m.items.map Prod.fst).Pairwise (c · · = .lt)) (k : T)
    (v : V) : alloc.collections.btree.map.BTreeMap.insert A inst m k v ⦃ o m' =>
      (o = none → ∀ x ∈ m'.items, x ∈ m.items ∨ x = (k, v)) ∧ ∀ x, o = some x → ∃ y ∈ m.items, y.1 = k ∧ y.2 = x ⦄ := by
  obtain ⟨a, y, b, hs, hy⟩ := repeat_split h k m.items hp
  simp only [alloc.collections.btree.map.BTreeMap.insert, hs, bind_tc_ok]
  cases y with
  | some x =>
    refine (WP.spec_ok _).2 ⟨by simp, fun z hz => ⟨x, hy.1, hy.2, by simpa using hz⟩⟩
  | none =>
    obtain ⟨e, -, -⟩ := hy
    refine (WP.spec_ok _).2 ⟨fun _ z hz => ?_, by simp⟩
    simp only [Option.map_none, Option.getD_none, List.mem_append, List.mem_cons] at hz
    rw [e, List.mem_append]
    tauto

theorem first_repeat_some {T : Type} {inst : core.cmp.Ord T} {c} (h : Lawful inst c) (cp) (v : Slice T) :
    first_repeat inst cp v ⦃ r => ∀ i j, r = some (i, j) → i.val < j.val ∧ j.val < v.val.length ∧
      v.val[i.val]? = v.val[j.val]? ⦄ := by
  unfold first_repeat first_repeat_loop
  simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, bind_tc_ok]
  refine range_loop _ _ (fun k m => RepeatHolds c m (v.val.take k) ∧
    ∀ x ∈ m.items, x.2.val < k ∧ v.val[x.2.val]? = some x.1) _ ?_ ?_ _ _ ⟨⟨by simp, by simp⟩, by simp⟩
  · rintro i it it' m hi ⟨hm, hx⟩ e
    simp only [first_repeat_loop.body, e, bind_tc_ok]
    have hi' : i.val < v.val.length := by simpa using hi
    step as ⟨t, ht⟩
    have ht' : v.val.take (i.val + 1) = v.val.take i.val ++ [t] := by rw [ht, List.take_succ_eq_append_getElem hi']
    obtain ⟨⟨o, m'⟩, e1, h1, h2⟩ := WP.spec_imp_exists (repeat_insert h core.core.clone.CloneGlobal m hm t i)
    have g := insert_items h core.core.clone.CloneGlobal m hm.1 t i
    rw [e1] at g
    obtain ⟨g1, g2⟩ := (WP.spec_ok _).1 g
    rw [e1]
    simp only [bind_tc_ok]
    cases o with
    | none =>
      refine (WP.spec_ok _).2 (.inl ⟨_, rfl, ht' ▸ h2 rfl, fun x hx' => ?_⟩)
      rcases g1 rfl x hx' with q | rfl
      · exact ⟨by have := (hx x q).1; omega, (hx x q).2⟩
      · exact ⟨by simp, by rw [List.getElem?_eq_getElem hi', ht]⟩
    | some j =>
      obtain ⟨y, hy, y1, y2⟩ := g2 j rfl
      refine (WP.spec_ok _).2 (.inr ⟨_, rfl, fun a b q => ?_⟩)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj q)
      obtain ⟨l1, l2⟩ := hx y hy
      rw [← y2]
      exact ⟨l1, hi', by rw [l2, List.getElem?_eq_getElem hi', ← ht, y1]⟩
  · rintro it it' m k hk _ e
    simp only [first_repeat_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simp⟩

theorem first_repeat_least {T : Type} {inst : core.cmp.Ord T} {c} (h : Lawful inst c) (cp) (v : Slice T) :
    first_repeat inst cp v ⦃ r => ∀ i j, r = some (i, j) → (v.val.take j.val).Nodup ⦄ := by
  unfold first_repeat first_repeat_loop
  simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, bind_tc_ok]
  refine range_loop _ _ (fun k m => RepeatHolds c m (v.val.take k) ∧ (v.val.take k).Nodup) _ ?_ ?_ _ _
    ⟨⟨by simp, by simp⟩, by simp⟩
  · rintro i it it' m hi ⟨hm, hn⟩ e
    simp only [first_repeat_loop.body, e, bind_tc_ok]
    have hi' : i.val < v.val.length := by simpa using hi
    step as ⟨t, ht⟩
    have ht' : v.val.take (i.val + 1) = v.val.take i.val ++ [t] := by rw [ht, List.take_succ_eq_append_getElem hi']
    step with repeat_insert h _ m hm as ⟨o, m', h1, h2⟩
    cases o with
    | none =>
      refine (WP.spec_ok _).2 (.inl ⟨_, rfl, ht' ▸ h2 rfl, ?_⟩)
      rw [ht', List.nodup_append]
      exact ⟨hn, by simp, fun a ha b hb q => h1.1 rfl (by rw [← List.mem_singleton.1 hb, ← q]; exact ha)⟩
    | some j =>
      refine (WP.spec_ok _).2 (.inr ⟨_, rfl, fun a b q => ?_⟩)
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj q)
      exact hn
  · rintro it it' m k hk _ e
    simp only [first_repeat_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simp⟩

theorem lawful_tr : Lawful (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)
    fun a b => repeatLex (fun x y => compare x.val y.val) a.val b.val where
  cmp a b := repeat_array_cmp lawful_u8 a b
  eq _ _ := (repeatLex_eq lawful_u8 _ _).trans ⟨fun e => Std.Array.ext _ _ e, fun e => e ▸ rfl⟩
  gt _ _ := repeatLex_gt lawful_u8 _ _
  trans _ _ _ := repeatLex_trans lawful_u8 _ _ _

theorem repeat_byte_inj : Function.Injective byte := fun x y e =>
  UScalar.eq_of_val_eq (by simpa using congrArg Fin.val e)

theorem duplicate_spec (v : Slice (Array U8 64#usize)) :
    duplicate v ⦃ r => r = none ↔ (v.val.map (bytes ·.val)).Nodup ⦄ := by
  unfold duplicate
  have inj : Function.Injective fun x : Array U8 64#usize => bytes x.val :=
    fun a b e => Std.Array.ext _ _ (List.map_injective_iff.2 repeat_byte_inj e)
  rw [List.nodup_map_iff inj]
  exact first_repeat_spec lawful_tr _ v

theorem repeat_words_spec (v : Slice U64) :
    first_repeat core.cmp.OrdU64 core.marker.CopyU64 v ⦃ r => r = none ↔ (wds v.val).Nodup ⦄ := by
  rw [wds, List.nodup_map_iff fun a b e => UScalar.eq_of_val_eq (by simpa using congrArg Fin.val e)]
  exact first_repeat_spec lawful_u64 _ v

theorem spec_both {α : Type} {m : Result α} {P Q : α → Prop} (hp : m ⦃ P ⦄) (hq : m ⦃ Q ⦄) : m ⦃ x => P x ∧ Q x ⦄ := by
  obtain ⟨x, e, px⟩ := WP.spec_imp_exists hp
  rw [e] at hq ⊢
  exact (WP.spec_ok _).2 ⟨px, (WP.spec_ok _).1 hq⟩

theorem duplicate_pair (v : Slice (Array U8 64#usize)) :
    duplicate v ⦃ r => (r = none ↔ (v.val.map (bytes ·.val)).Nodup) ∧
      (∀ i j, r = some (i, j) → i.val < j.val ∧ j.val < v.val.length ∧ v.val[i.val]? = v.val[j.val]?) ∧
      ∀ i j, r = some (i, j) → (v.val.take j.val).Nodup ⦄ :=
  spec_both (duplicate_spec v) (spec_both (first_repeat_some lawful_tr _ v) (first_repeat_least lawful_tr _ v))

theorem repeat_words_pair (v : Slice U64) :
    first_repeat core.cmp.OrdU64 core.marker.CopyU64 v ⦃ r => (r = none ↔ (wds v.val).Nodup) ∧
      (∀ i j, r = some (i, j) → i.val < j.val ∧ j.val < v.val.length ∧ v.val[i.val]? = v.val[j.val]?) ∧
      ∀ i j, r = some (i, j) → (v.val.take j.val).Nodup ⦄ :=
  spec_both (repeat_words_spec v) (spec_both (first_repeat_some lawful_u64 _ v) (first_repeat_least lawful_u64 _ v))

@[step] theorem adformat_spec (t : Array U8 64#usize) :
    address t ⦃ r => wd r = addrWord (bytes t.val) ⦄ := by
  unfold address
  step*
  rw [addrWord]
  refine wd_from_le_bytes t.val 0 _ fun k hk => ?_
  have : t.val.length = 64 := by simp
  interval_cases k <;> simp [*, List.getD_eq_getElem?_getD]

@[step] theorem adformates_of_spec (v : Slice (Array U8 64#usize)) :
    addresses_of v ⦃ r => wds r.val = (v.val.map (bytes ·.val)).map addrWord ⦄ := by
  unfold addresses_of addresses_of_loop
  refine range_loop _ _ (fun k (o : alloc.vec.Vec U64) =>
    wds o.val = ((v.val.take k).map (bytes ·.val)).map addrWord) _ ?_ ?_ _ _ (by simp [wds, alloc.vec.Vec.with_capacity])
  · rintro i it it' o hi ho e
    simp only [addresses_of_loop.body, e, bind_tc_ok]
    have hi' : i.val < v.val.length := by simpa using hi
    have hl : o.val.length = i.val := by simpa [hi'.le] using congrArg List.length ho
    step as ⟨t, ht⟩
    step as ⟨a, ha⟩
    step as ⟨o', ho'⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [ho', List.take_succ_eq_append_getElem hi', List.map_append, List.map_append, ← ho]
    simp [wds, ha, ht]
  · rintro it it' o k hk ho e
    simp only [addresses_of_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simpa using hk)] at ho

@[step] theorem weights_of_spec (l : KeySlice) :
    weights_of l ⦃ r => r.val = l.val.map fun x => x.2.val ⦄ := by
  unfold weights_of weights_of_loop
  refine range_loop _ _ (fun k (o : alloc.vec.Vec U64) =>
    o.val = (l.val.take k).map fun x => x.2.val) _ ?_ ?_ _ _ (by simp [alloc.vec.Vec.with_capacity])
  · rintro i it it' o hi ho e
    simp only [weights_of_loop.body, e, bind_tc_ok]
    have hi' : i.val < l.val.length := by simpa using hi
    have hl : o.val.length = i.val := by simpa [hi'.le] using congrArg List.length ho
    step as ⟨k, w, ht⟩
    step as ⟨a, ha⟩
    step as ⟨o', ho'⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [ho', List.take_succ_eq_append_getElem hi', List.map_append, ← ho]
    simp [ha, ← ht]
  · rintro it it' o k hk ho e
    simp only [weights_of_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simpa using hk)] at ho

@[step] theorem list_keys_spec (l : KeySlice) (keys : alloc.vec.Vec PublicKey) (h : keys.length = 0) :
    aggregate_verify.key_list.register_with_loop ⟨0#usize, l.len⟩ l keys ⦃ r => r.val = l.val.map Prod.fst ⦄ := by
  unfold aggregate_verify.key_list.register_with_loop
  refine range_loop _ _ (fun k (o : alloc.vec.Vec PublicKey) => o.val = (l.val.take k).map Prod.fst) _ ?_ ?_ _ _
    (by simpa using h)
  · rintro i it it' o hi ho e
    have hi' : i.val < l.val.length := by simpa using hi
    have hl : o.val.length = i.val := by simpa [hi'.le] using congrArg List.length ho
    simp only [aggregate_verify.key_list.register_with_loop.body, e, bind_tc_ok, PublicKey.Insts.CoreCloneClone.clone,
      Rust.array_clone]
    step as ⟨k, w, ht⟩
    step as ⟨o', ho'⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [ho', List.take_succ_eq_append_getElem hi', List.map_append, ← ho]
    simp [← ht]
  · rintro it it' o k hk ho e
    simp only [aggregate_verify.key_list.register_with_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simpa using hk)] at ho

end Refine.Aggregate.Check
