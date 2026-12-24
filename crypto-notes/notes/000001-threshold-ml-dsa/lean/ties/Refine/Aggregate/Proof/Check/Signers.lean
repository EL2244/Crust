import Digest.Ring
import Refine.Aggregate.Proof.Check.Header
import Refine.Aggregate.Proof.Messages.PairList
import Refine.Aggregate.Statement.Calls
open Refine.Aggregate.Messages aggregate_verify.api.message

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

theorem trusted : Trusted := fun b => WP.spec_mono (trusted_spec b) fun r h => by
  cases r with
  | none => rw [if_neg h]; rfl
  | some id => rw [if_pos h.1, ← h.2]; rfl

theorem weighed : Weighed := meets_spec

theorem index_list_spec (s : Signers) (h : s.bits.length ≤ 256) :
    s.index_list ⦃ v => v.val.map (·.val) = setBitsOf s.bits.val ⦄ := by
  unfold Signers.index_list Signers.index_list_loop
  step as ⟨e, he⟩
  have he' : e.val = 64 * s.bits.val.length := by scalar_tac
  refine range_loop _ _ (fun k (v : alloc.vec.Vec U32) => k ≤ e.val ∧ v.val.map (·.val) =
    (List.range k).filter fun i => s.bits.val[i / 64]!.val.testBit (i % 64)) _ ?_ ?_ _ _ ⟨by simp, by simp⟩
  · rintro i it it' v hi ⟨_, hv⟩ x
    simp only [Signers.index_list_loop.body, x, bind_tc_ok, lift]
    have hl : v.val.length ≤ i.val := by
      have := congrArg List.length hv
      rw [List.length_map] at this
      exact this ▸ (List.length_filter_le _ _).trans (by simp)
    step as ⟨i1, hi1⟩
    step as ⟨w, hw⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have ew : s.bits.val[i.val / 64]! = w := by rw [hw, ← hi1, getElem!_pos]
    have eb : (i4 &&& 1#u64 = 1#u64) ↔ w.val.testBit (i.val % 64) = true := by
      have := shift_and_one w.val (i.val % 64)
      rw [← hi3, ← hi4] at this
      constructor
      · intro c
        have c' : i4.val &&& 1 = 1 := by simpa using congrArg UScalar.val c
        rw [c', hi3] at this
        cases t : w.val.testBit (i.val % 64) <;> simp [t] at this ⊢
      · intro c
        apply UScalar.eq_of_val_eq
        rw [hi3, c] at this
        simpa using this
    split
    · rename_i c
      step as ⟨v1, hv1⟩
      refine .inl ⟨_, rfl, by omega, ?_⟩
      have : (UScalar.cast .U32 i).val = i.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simp only [alloc.vec.Vec.length] at h; simp [UScalarTy.numBits]; omega)
      rw [hv1, List.map_append, hv, List.range_succ, List.filter_append, List.filter_cons_of_pos (by rw [ew]; exact eb.1 c)]
      simp [this]
    · rename_i c
      refine (WP.spec_ok _).2 (.inl ⟨_, rfl, by omega, ?_⟩)
      rw [hv, List.range_succ, List.filter_append, List.filter_cons_of_neg (by rw [ew]; exact mt eb.2 c)]
      simp
  · rintro it it' v k hk ⟨h1, hv⟩ x
    simp only [Signers.index_list_loop.body, x, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hv, setBitsOf, ← he', Nat.le_antisymm h1 hk]

theorem signers_clone_spec (m : Message) :
    Message.Insts.CoreCloneClone.clone m ⦃ r => r = m ⦄ := by
  unfold Message.Insts.CoreCloneClone.clone
  simp only [lift, bind_tc_ok]
  step with core.array.CloneArray.clone_spec core.clone.CloneU64 m.words (fun _ _ => rfl) as ⟨a, ha⟩
  step with core.array.CloneArray.clone_spec core.clone.CloneU8 m.mprime (fun _ _ => rfl) as ⟨b, hb⟩
  subst ha hb
  rfl

theorem pair_spec (s : Signers) (h : Readable s) (i : Usize) (index : U32)
    (hi : (setBitsOf s.bits.val)[i.val]? = some index.val) :
    s.pair i index ⦃ o => o.map (fun p => (p.1.val, msgOf p.2)) = (shownOf s).pairs[i.val]? ∧ ∀ p ∈ o, MessageOk p.2 ⦄ := by
  have h2 := h.2
  unfold Signers.pair shownOf
  cases e : s.signed with
  | One m =>
    rw [e] at h2
    simp only
    step with signers_clone_spec as ⟨f, hf⟩
    simpa [hi, hf] using h2
  | Pairs sh =>
    rw [e] at h2
    replace h2 : MessageListOk sh.val.messages := by first | exact h2 | exact h2.1
    simp only
    step as ⟨l, hl⟩
    subst hl
    step with message_spec _ _ h2 as ⟨o, ho, hok⟩
    cases o with
    | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok, WP.spec_ok]
      have : (messagesOf sh.val.messages).length ≤ i.val := List.getElem?_eq_none_iff.1 ho.symm
      exact ⟨(List.getElem?_eq_none (by rw [List.length_zip]; omega)).symm, by simp⟩
    | some f =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, WP.spec_ok]
      refine ⟨?_, by simpa using hok f rfl⟩
      exact (List.getElem?_zip_eq_some (z := (index.val, msgOf f)).2 ⟨hi, ho.symm⟩).symm

theorem listing : Listing := fun s h => ⟨rfl, rfl, by
  unfold Signers.indices
  step with index_list_spec s h.1 as ⟨v, hv⟩
  exact (WP.spec_ok _).2 hv, pair_spec s h⟩

theorem pairs_from (s : Signers) (h : Readable s)
    (inst : core.ops.function.FnMut Signers (Usize × U32) (Option (U32 × Message)))
    (hc : ∀ i index, inst.call_mut s (i, index) = do let o ← s.pair i index; ok (o, s)) :
    ∀ (rest : List U32) (v : alloc.vec.into_iter.IntoIter U32) (k : Usize), alloc.vec.Vec.val v = rest →
      rest.map (·.val) = (setBitsOf s.bits.val).drop k.val → k.val + rest.length ≤ 2 ^ 14 →
      ∃ l, Rust.Yields (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
        (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorVecIntoIter U32)) inst)
        ⟨⟨v, k⟩, s⟩ l ∧ l.map (fun p => (p.1.val, msgOf p.2)) = (shownOf s).pairs.drop k.val ∧ ∀ p ∈ l, MessageOk p.2
  | [], v, k, hv, hr, _ => by
    have e : alloc.vec.into_iter.IteratorIntoIter.next (T := U32) v = ok (none, v) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i c; exact absurd (hv.symm.trans c) (by simp)
    refine ⟨[], .nil (s' := ⟨⟨v, k⟩, s⟩) ?_, ?_, by simp⟩
    · rw [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next]
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next, e]
    · have : (setBitsOf s.bits.val).length ≤ k.val := by simpa using hr.symm
      refine (List.drop_of_length_le ?_).symm
      unfold shownOf
      split <;> simp <;> omega
  | x :: rest, v, k, hv, hr, hk => by
    obtain ⟨w, e, hw⟩ : ∃ w : alloc.vec.into_iter.IntoIter U32,
        alloc.vec.into_iter.IteratorIntoIter.next (T := U32) v = ok (some x, w) ∧ alloc.vec.Vec.val w = rest := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rename_i c; exact absurd (hv.symm.trans c) (by simp)
      · rename_i a t c
        obtain ⟨rfl, rfl⟩ := List.cons.inj (hv.symm.trans c)
        exact ⟨_, rfl, by simp⟩
    obtain ⟨k1, ek, hk1⟩ := WP.spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by simp at hk; scalar_tac))
    replace hk1 : k1.val = k.val + 1 := by simpa using hk1
    have hx : (setBitsOf s.bits.val)[k.val]? = some x.val := by
      have : ((setBitsOf s.bits.val).drop k.val)[0]? = some x.val := by rw [← hr]; rfl
      rwa [List.getElem?_drop] at this
    obtain ⟨l, hl, hp, hf⟩ := pairs_from s h inst hc rest w k1 hw
      (by rw [hk1, ← List.drop_drop, ← hr]; rfl) (by simp at hk; omega)
    obtain ⟨o, eo, ho, hok⟩ := WP.spec_imp_exists (pair_spec s h k x hx)
    have en : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorVecIntoIter U32)
        ⟨v, k⟩ = ok (some (k, x), ⟨w, k1⟩) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next, e, ek]
    rw [hk1] at hp
    cases o with
    | some p =>
      refine ⟨p :: l, .cons (s' := ⟨⟨w, k1⟩, s⟩) ?_ hl, ?_, by simpa using ⟨hok p rfl, by simpa using hf⟩⟩
      · rw [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next]
        simp [en, hc, eo]
      · obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.1 ho.symm
        rw [List.map_cons, hp, List.drop_eq_getElem_cons lt, eq]
    | none =>
      have le := List.getElem?_eq_none_iff.1 ho.symm
      refine ⟨l, ?_, by rw [hp, List.drop_of_length_le le, List.drop_of_length_le (by omega)], hf⟩
      have same : core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
          (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorVecIntoIter U32)) inst
          ⟨⟨v, k⟩, s⟩ = core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
          (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorVecIntoIter U32)) inst
          ⟨⟨w, k1⟩, s⟩ := by
        rw [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next]
        simp [en, hc, eo]
      cases hl with
      | nil a => exact .nil (same.trans a)
      | cons a b => exact .cons (same.trans a) b

theorem pairs_yield (s : Signers) (h : Readable s)
    (inst : core.ops.function.FnMut Signers (Usize × U32) (Option (U32 × Message)))
    (hc : ∀ i index, inst.call_mut s (i, index) = do let o ← s.pair i index; ok (o, s)) (v : alloc.vec.Vec U32)
    (hv : v.val.map (·.val) = setBitsOf s.bits.val) :
    ∃ l, Rust.Yields (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorVecIntoIter U32)) inst)
      ⟨⟨v, 0#usize⟩, s⟩ l ∧ l.map (fun p => (p.1.val, msgOf p.2)) = (shownOf s).pairs ∧ ∀ p ∈ l, MessageOk p.2 := by
  have hl : v.val.length ≤ 64 * s.bits.val.length := by
    rw [← List.length_map (f := (·.val)), hv]
    exact (List.length_filter_le _ _).trans (by simp)
  have := h.1
  simpa using pairs_from s h inst hc v.val v 0#usize rfl (by simpa using hv) (by scalar_tac)

theorem paired : Paired := fun s h => by
  unfold Signers.pairs Signers.indices
  simp only [bind_assoc_eq]
  step with index_list_spec s h.1 as ⟨v, hv⟩
  simp only [alloc.vec.IntoIteratorVec.into_iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.filter_map.default]
  have := pairs_yield s h Signers.pairs.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeU32OptionPairU32Message
    (fun i index => rfl) v hv
  erw [bind_tc_ok, core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  exact (WP.spec_ok _).2 this

end Refine.Aggregate.Check
