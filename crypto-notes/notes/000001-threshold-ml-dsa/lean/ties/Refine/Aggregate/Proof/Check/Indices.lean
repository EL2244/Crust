import Refine.Aggregate.Proof.Check.Header
import Refine.Aggregate.Proof.Check.MathCover
import Refine.Aggregate.Proof.Check.MathEntry
import Refine.Aggregate.Proof.Messages.PairList
import Refine.Aggregate.Proof.Table.Loop
import Rust.AggregateVerify.Funs.Check
open Refine.Aggregate.Messages aggregate_verify.forms.two_layer

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

theorem indices_not_val (y : U64) : (~~~ y).val = 2 ^ 64 - 1 - y.val := by
  show (~~~ y.bv).toNat = 2 ^ 64 - 1 - y.bv.toNat
  rw [BitVec.toNat_not]

theorem indices_below_u64 (l : List U64) : Below 64 (u64s l) := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  exact y.hBounds

theorem indices_getD_u64 (l : List U64) (j : ℕ) (h : j < l.length) : (u64s l).getD j 0 = l[j].val := by
  simp [u64s, List.getD_eq_getElem?_getD, h]

theorem indices_zero (m : ℕ) : bitSet 64 (u64s (List.replicate m 0#u64)) = ∅ := by
  ext p
  rw [mem_bitSet (by norm_num)]
  by_cases a : p / 64 < m <;> simp [u64s, List.getD_eq_getElem?_getD, a]

theorem indices_lift32 (x : U8) : lift (core.convert.num.FromU32U8.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]
theorem indices_lift64 (x : U8) : lift (core.convert.num.FromU64U8.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]
theorem indices_liftSize (x : U8) : lift (core.convert.num.FromUsizeU8.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]

theorem indices_lowest {x : ℕ} (h0 : x ≠ 0) (hx : x < 2 ^ 64) :
    core.num.lowBit 64 x < 64 ∧ Lowest x (core.num.lowBit 64 x) := by
  unfold core.num.lowBit
  cases e : (List.range 64).find? x.testBit with
  | none =>
    refine absurd ((bitList_eq_nil hx).1 ?_) h0
    rw [List.find?_eq_none] at e
    exact List.filter_eq_nil_iff.2 e
  | some t =>
    rw [List.find?_range_eq_some] at e
    exact ⟨List.mem_range.1 e.2.1, e.1, fun z hz => by simpa using e.2.2 z hz⟩

@[step] theorem put_indices_spec (w : U64) (first : U32) (out : alloc.vec.Vec U32) (hf : first.val + 64 ≤ 2 ^ 32)
    (ho : out.length + 64 ≤ Usize.max) : put_indices w first out ⦃ v =>
      u32s v.val = u32s out.val ++ (bitList 64 w.val).map (first.val + ·) ⦄ := by
  unfold put_indices put_indices_loop
  refine loop.spec_decr_nat (fun s => s.2.val) (fun s => u32s s.1.val ++ (bitList 64 s.2.val).map (first.val + ·) =
    u32s out.val ++ (bitList 64 w.val).map (first.val + ·)) _ _ _ ?_ rfl
  rintro ⟨v, r⟩ a
  dsimp only at a
  unfold put_indices_loop.body
  by_cases h0 : r.val = 0
  · have : r = 0#u64 := by scalar_tac
    subst this
    simpa [(bitList_eq_nil (w := 64) (x := 0) (by norm_num)).2 rfl] using a
  · obtain ⟨h1, h2⟩ := indices_lowest h0 r.hBounds
    have hne : (r != 0#u64) = true := by simp; scalar_tac
    have hl := congrArg List.length a
    have hp := pop_le 64 w.val
    rw [bitList_clear h2 h1] at a hl
    simp only [u32s, pop, List.length_append, List.length_map, List.length_cons] at hl hp
    obtain ⟨t, ht, e⟩ : ∃ t : U32, t.val = core.num.lowBit 64 r.val ∧ core.num.U64.trailing_zeros r = ok t :=
      ⟨_, by simp only [UScalar.val]; exact Nat.mod_eq_of_lt (lt_trans h1 (by norm_num)),
        core.num.U64.trailing_zeros_eq r⟩
    simp only [hne, e, if_true, bind_tc_ok]
    step as ⟨s, hs⟩
    step as ⟨v', hv'⟩
    step as ⟨p, hp'⟩
    step as ⟨q, hq, _⟩
    have hq' : q.val = r.val &&& (r.val - 1) := by simp [hq, hp']
    refine ⟨?_, by rw [hq']; exact clear_lt h0⟩
    rw [← a, hq', hv']
    simp [u32s, hs, ht]

def Takes (list : Option Usize) (e : Entries.Entry) : Prop := ∀ r ∈ list, e.r = r.val
instance (list e) : Decidable (Takes list e) := by unfold Takes; infer_instance

@[step] theorem add_to_spec (x : forms.two_layer.Entry) (bits : Slice U64) (full : Usize) (hf : full.val ≤ 512)
    (hx : ∀ i < full.val, i / 8 < x.bits.length) : Entry.add_to x bits full ⦃ u =>
      u64s u.val = copyTo (u64s x.bits.val) (u64s bits.val) (x.shard.val * full.val) full.val ⦄ := by
  have hmax : 2 ^ 21 ≤ Usize.max := by scalar_tac
  have hm : x.shard.val * full.val ≤ 255 * 512 := Nat.mul_le_mul (by scalar_tac) hf
  unfold Entry.add_to Entry.add_to_loop
  apply range_loop _ full (fun k (u : Slice U64) => k ≤ full.val ∧
    u64s u.val = copyTo (u64s x.bits.val) (u64s bits.val) (x.shard.val * full.val) k)
  · intro i it it' u hi hI e
    simp only [Entry.add_to_loop.body, e]
    have hq := hx _ hi
    step as ⟨q, hq'⟩
    step as ⟨w, hw⟩
    step as ⟨m, hm'⟩
    step as ⟨m8, hm8⟩
    step as ⟨s, hs, _⟩
    step as ⟨y, hy, _⟩
    have hy' : y.val = byteOf (u64s x.bits.val) i.val := by
      rw [byteOf, indices_getD_u64 _ _ hq]; simp [hy, hs, hw, hq', hm8, hm']
    step with indices_liftSize as ⟨t, ht'⟩
    step as ⟨p, hp⟩
    step as ⟨a, ha⟩
    have ha' : a.val = x.shard.val * full.val + i.val := by rw [ha, hp, ht']
    step as ⟨b, hb⟩
    split
    · step as ⟨r, hr⟩
      step as ⟨r8, hr8⟩
      step as ⟨z, hz, _⟩
      step as ⟨b', hb'⟩
      have hbl : b'.val < u.val.length := by scalar_tac
      step as ⟨o, ho⟩
      step as ⟨n, hn, _⟩
      step as ⟨u', hu'⟩
      refine Or.inl ⟨_, rfl, by omega, ?_⟩
      have := byte_shift_lt (byteOf_lt (u64s x.bits.val) i.val) a.val
      have hz' : z.val = byteOf (u64s x.bits.val) i.val <<< (8 * (a.val % 8)) := by
        rw [hz, hy', hr8, hr]; exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using this)
      rw [copyTo_succ, ← hI.2, ← ha', orByte, orAt, ← hb', indices_getD_u64 _ _ hbl, ← hz', ← ho, ← UScalar.val_or, ← hn, hu']
      simp [u64s, List.map_set]
    · simp only [spec_ok]
      refine Or.inl ⟨_, rfl, by omega, ?_⟩
      rw [copyTo_succ, ← hI.2, ← ha', orByte, orAt_of_le (by simp [u64s]; scalar_tac)]
  · intro it it' u k hk hI e
    simp only [Entry.add_to_loop.body, e, bind_tc_ok]
    exact ⟨u, rfl, by rw [hI.2, show k = full.val by omega]⟩
  · simp [copyTo_zero]

@[step] theorem bits_of_spec (indices : Slice U32) (words : Usize) (h : ∀ x ∈ u32s indices.val, x < 64 * words.val) :
    bits_of indices words ⦃ u => u.length = words.val ∧
      bitSet 64 (u64s u.val) = (u32s indices.val).toFinset ⦄ := by
  unfold bits_of bits_of_loop
  step as ⟨z, hz, hzl⟩
  apply range_loop _ (Slice.len indices) (fun k (u : alloc.vec.Vec U64) => k ≤ indices.val.length ∧
    u.length = words.val ∧ bitSet 64 (u64s u.val) = ((u32s indices.val).take k).toFinset)
  · intro i it it' u hi hI e
    simp only [bits_of_loop.body, e]
    obtain ⟨h1, h2, h3⟩ := hI
    have hi' : i.val < indices.val.length := by scalar_tac
    have hm := h _ (List.mem_map.2 ⟨_, List.getElem_mem hi', rfl⟩)
    step as ⟨x, hx⟩
    step as ⟨m, hm'⟩
    step as ⟨s, hs, _⟩
    step as ⟨x', hx'⟩
    step as ⟨y, hy⟩
    step as ⟨q, hq⟩
    have hq' : q.val = indices.val[i.val].val / 64 := by scalar_tac
    step as ⟨a, back, ha, hback⟩
    step as ⟨o, ho, _⟩
    refine Or.inl ⟨_, rfl, by omega, by simp [hback, h2], ?_⟩
    have hql : q.val < u.val.length := by scalar_tac
    have e1 : u64s (back o).val = setBit (u64s u.val) indices.val[i.val].val := by
      have := one_shift_lt indices.val[i.val].val
      have hs' : s.val = 1 <<< (indices.val[i.val].val % 64) := by
        rw [hs, hm', hx]; exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using this)
      rw [setBit, orAt, ← hq', indices_getD_u64 _ _ hql, ← hs', ← ha, ← UScalar.val_or, ← ho, hback]
      simp [u64s, List.map_set]
    rw [e1, bitSet_setBit (by simp [u64s]; scalar_tac), h3, List.take_add_one]
    simp [u32s, hi']
  · intro it it' u k hk hI e
    simp only [bits_of_loop.body, e, bind_tc_ok]
    refine ⟨u, rfl, hI.2.1, ?_⟩
    rw [hI.2.2, List.take_of_length_le (by simp [u32s]; scalar_tac)]
  · refine ⟨by simp, hzl, ?_⟩
    simp [hz, indices_zero]

@[step] theorem within_spec (x y : Slice U64) (h : x.length = y.length) :
    within x y ⦃ r => r = true ↔ bitSet 64 (u64s x.val) ⊆ bitSet 64 (u64s y.val) ⦄ := by
  rw [subset_iff_words (indices_below_u64 _)]
  unfold within within_loop
  apply range_scan _ (Slice.len x)
    (fun k => ∀ j < k, (u64s x.val).getD j 0 &&& (2 ^ 64 - 1 - (u64s y.val).getD j 0) = 0)
  · intro i it it' hi hI e
    simp only [within_loop.body, e]
    have hx : i.val < x.val.length := by scalar_tac
    have hy : i.val < y.val.length := by scalar_tac
    have gx := indices_getD_u64 _ _ hx
    have gy := indices_getD_u64 _ _ hy
    step*
    all_goals first
      | (right; refine ⟨false, rfl, ?_⟩
         simp only [Bool.false_eq_true, false_iff, not_forall]
         refine ⟨i.val, by simp [u64s]; scalar_tac, ?_⟩
         rw [gx, gy]; simp_all [indices_not_val])
      | (left; intro j hj
         rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
         · exact hI j hj
         · rw [gx, gy]; simp_all [indices_not_val])
  · intro it it' k hk hI e
    simp only [within_loop.body, e]
    step*
    refine ⟨true, rfl, ?_⟩
    simp only [true_iff]
    intro j hj
    exact hI j (by simp [u64s] at hj; scalar_tac)
  · intro j hj; simp at hj

@[step] theorem indices_below_spec (all : Slice pair_list.PairList) (n : U32) (h : ∀ s ∈ all.val, PairListOk s) :
    indices_below all n ⦃ r => r = true ↔ ∀ s ∈ all.val, ∀ x ∈ indicesIn s, x < n.val ⦄ := by
  unfold indices_below indices_below_loop
  apply range_scan _ (Slice.len all)
    (fun k => ∀ j < k, (hj : j < all.val.length) → ∀ x ∈ indicesIn all.val[j], x < n.val)
  · intro i it it' hi hI e
    simp only [indices_below_loop.body, e]
    have hi' : i.val < all.val.length := by scalar_tac
    have hs := h _ (List.getElem_mem hi')
    have key : ∀ x, (all.val[i.val]).val.indices.val.getLast? = some x →
        (x.val < n.val ↔ ∀ y ∈ indicesIn all.val[i.val], y < n.val) := by
      intro x hx
      have := last_lt_iff hs.rising (x := x.val) (by simp [indicesIn, List.getLast?_map, hx]) n.val
      exact this
    have none_case : (all.val[i.val]).val.indices.val.getLast? = none → ∀ y ∈ indicesIn all.val[i.val], y < n.val := by
      intro hx y hy; simp [indicesIn, List.getLast?_eq_none_iff] at hx hy; simp_all
    have more : (∀ y ∈ indicesIn all.val[i.val], y < n.val) →
        ∀ j < i.val + 1, (hj : j < all.val.length) → ∀ x ∈ indicesIn all.val[j], x < n.val := by
      intro hy j hj hj'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hI j hj hj'
      · exact hy
    step*
    subst pl_post
    simp only [core.slice.Slice.last, bind_tc_ok, s_post]
    cases hg : (all.val[i.val]).val.indices.val.getLast? with
    | none => simp only [spec_ok]; exact Or.inl ⟨trivial, more (none_case hg)⟩
    | some x =>
      dsimp only
      split
      · simp only [spec_ok]
        refine Or.inr ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        have := (key x hg).2 (hall _ (List.getElem_mem hi'))
        scalar_tac
      · simp only [spec_ok]
        exact Or.inl ⟨trivial, more ((key x hg).1 (by scalar_tac))⟩
  · intro it it' k hk hI e
    simp only [indices_below_loop.body, e]
    step*
    refine ⟨true, rfl, ?_⟩
    simp only [true_iff]
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    exact hI j (by scalar_tac) hj
  · intro j hj; simp at hj

@[step] theorem pairLists_below_spec (v : Slice forms.two_layer.Entry) (count : Usize) :
    lists_below v count ⦃ r => r = true ↔ ∀ x ∈ v.val, x.pair_list.val < count.val ⦄ := by
  unfold lists_below lists_below_loop
  apply range_scan _ (Slice.len v) (fun k => ∀ j < k, (h : j < v.length) → v.val[j].pair_list.val < count.val)
  · intro i it it' hi hI e
    simp only [lists_below_loop.body, e]
    step*
    right; refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_forall]
    exact ⟨v.val[i.val], List.getElem_mem _, by scalar_tac⟩
  · intro it it' k hk hI e
    simp only [lists_below_loop.body, e]
    step*
    refine ⟨true, rfl, ?_⟩
    simp only [true_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact hI j (by scalar_tac) hj
  · intro j hj; simp at hj

theorem setBitsOf_eq (ws : List U64) : setBitsOf ws = (bitSet 64 (u64s ws)).sort (· ≤ ·) := by
  refine (sort_eq_of_rising (List.pairwise_lt_range.filter _) fun x => ?_).symm
  simp only [List.mem_filter, List.mem_range]
  constructor
  · intro a
    have hl : x < 64 * ws.length := by simpa [u64s] using lt_of_mem_bitSet a
    have hq : x / 64 < ws.length := by omega
    rw [mem_bitSet (by norm_num), indices_getD_u64 _ _ hq] at a
    exact ⟨hl, by rwa [getElem!_pos ws _ hq]⟩
  · rintro ⟨hl, a⟩
    have hq : x / 64 < ws.length := by omega
    rw [mem_bitSet (by norm_num), indices_getD_u64 _ _ hq]
    rwa [getElem!_pos ws _ hq] at a

end Refine.Aggregate.Check
