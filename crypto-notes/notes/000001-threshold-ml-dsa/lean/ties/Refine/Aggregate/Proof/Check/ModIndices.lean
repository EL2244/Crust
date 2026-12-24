import Refine.Aggregate.Proof.Check.Indices
import Refine.Aggregate.Proof.Check.ModHeader
import Refine.Aggregate.Proof.Check.ModMathCover
open Aggregate.Iop.KeyLists Aggregate.Iop.Mod.Indices Aggregate.Reader Refine.Aggregate.Messages aggregate_verify.forms.one_message aggregate_verify.forms.two_layer

namespace Refine.Aggregate.Check.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Check
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild
open Aggregate.Iop.Entries (Bytes Entry Call listed gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr tr wd saltOf bitWords Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

variable {c : header.Header} {com : Words Nw}

theorem indices_holds (h : HeaderOk c com) : (classOf (listSize com)).Holds (listSize com) :=
  (class_all.1 _ h.opens.2.2.2.1).1

theorem entry_indices_spec (h : HeaderOk c com) (x : forms.two_layer.Entry) (hx : EntOk (listSize com) x) :
    forms.two_layer.Entry.indices x c ⦃ v => u32s v.val = ((classOf (listSize com)).named (entOf x)).sort (· ≤ ·) ⦄ := by
  have hmax : 2 ^ 21 ≤ Usize.max := by scalar_tac
  have hl := hx.len
  have hH : (classOf (listSize com)).H ≤ 4032 ∧ x.bits.length ≤ 64 := by
    rcases class_cases (listSize com) with ⟨_, a, b⟩ | ⟨_, _, a, b⟩ | ⟨_, a, b⟩ <;> rw [b, hl, a] <;> simp
  have hs := x.shard.hBounds
  rw [sort_indices, show (entOf x).bm = bitSet 64 (u64s x.bits.val) from rfl, sort_bitSet (by norm_num)]
  unfold forms.two_layer.Entry.indices
  step with indices_lift32 as ⟨t, ht'⟩
  step with indices_a_shard_spec h as ⟨H, hH'⟩
  have hm : t.val * H.val ≤ 255 * 4032 := Nat.mul_le_mul (by scalar_tac) (by omega)
  step as ⟨first, hf⟩
  unfold Entry.indices_loop
  apply range_loop _ (alloc.vec.Vec.len x.bits) (fun k (v : alloc.vec.Vec U32) => k ≤ x.bits.length ∧
    v.length ≤ 64 * k ∧ u32s v.val = (placesTo 64 (u64s x.bits.val) k).map (first.val + ·))
  · intro i it it' v hi hI e
    simp only [Entry.indices_loop.body, e]
    obtain ⟨h1, h2, h3⟩ := hI
    have hi' : i.val < x.bits.val.length := by scalar_tac
    step as ⟨w, hw⟩
    step as ⟨j, hj⟩
    have hj' : j.val = i.val := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨v', hv'⟩
    have hp := pop_le 64 w.val
    have hlen := congrArg List.length hv'
    simp only [u32s, pop, List.length_append, List.length_map] at hlen hp
    refine Or.inl ⟨_, rfl, by scalar_tac, by scalar_tac, ?_⟩
    rw [hv', h3, placesTo_succ, indices_getD_u64 _ _ hi', ← hw, List.map_append, List.map_map]
    congr 2
    funext z
    simp only [Function.comp]; omega
  · intro it it' v k hk hI e
    simp only [Entry.indices_loop.body, e, bind_tc_ok]
    refine ⟨v, rfl, ?_⟩
    rw [hI.2.2, show k = (u64s x.bits.val).length by simp [u64s]; scalar_tac]
    congr 1
    funext z
    simp [Class.index, entOf, hf, ht', hH', Nat.mul_comm]
  · simp [alloc.vec.Vec.with_capacity, u32s, placesTo]

theorem put_digits_spec (h : HeaderOk c com) (x : forms.two_layer.Entry) (out : alloc.vec.Vec U64)
    (ho : out.length ≤ 2 ^ 20) : Entry.put_digits x c out ⦃ v =>
      wds v.val = wds out.val ++ digits (classOf (listSize com)) x.shard.val ⦄ := by
  have hmax : 2 ^ 21 ≤ Usize.max := by scalar_tac
  have h1 := h.lc
  have h2 := h.ln
  unfold Entry.put_digits digits
  simp only [header.Header.impl.lc, header.Header.impl.ln, bind_tc_ok]
  have hd : c.ln.val ≤ c.lc.val ∧ c.lc.val - c.ln.val ≤ 2 := by
    rcases class_cases (listSize com) with ⟨_, a, _⟩ | ⟨_, _, a, _⟩ | ⟨_, a, _⟩ <;> rw [a] at h1 h2 <;>
      simp only at h1 h2 <;> omega
  step as ⟨d, hd'⟩
  rw [← h1, ← h2, ← hd']
  unfold Entry.put_digits_loop
  refine loop.spec_decr_nat (fun s => d.val - s.1.start.val) (fun s => s.1.end = d ∧ s.1.start.val ≤ d.val ∧
    s.2.length = out.length + s.1.start.val ∧ wds s.2.val = wds out.val ++
      (List.range s.1.start.val).map fun l => KeyLists.wd ((x.shard.val >>> l) &&& 1)) _ _ _ ?_ (by simp)
  rintro ⟨it, v⟩ ⟨a1, a2, a3, a4⟩
  dsimp only at a1 a2 a3 a4
  unfold Entry.put_digits_loop.body
  by_cases hlt : it.start.val < it.end.val
  · obtain ⟨⟨o, it'⟩, e1, rfl, e3, e4⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U8_some_spec it hlt)
    simp only [e1, bind_tc_ok]
    rw [a1] at hlt
    step as ⟨p, hp, _⟩
    step as ⟨q, hq, _⟩
    step with indices_lift64 as ⟨r, hr⟩
    step as ⟨v', hv'⟩
    refine ⟨by rw [e4, a1], by omega, by simp [hv']; scalar_tac, ?_, by omega⟩
    rw [e3, List.range_succ, List.map_append, ← List.append_assoc, ← a4, hv', Table.wds_append]
    have : r.val = (x.shard.val >>> it.start.val) &&& 1 := by simp [hr, hq, hp]
    rw [List.map_singleton, ← this, Math.Check.wd_val]; rfl
  · obtain ⟨⟨o, it'⟩, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U8_none_spec it (by omega))
    have e3 : o = none := by simp at e2; first | exact e2 | exact e2.1
    subst e3
    simp only [e1, bind_tc_ok]
    rw [a1] at hlt
    rw [← show it.start.val = d.val by omega]
    simpa using a4

theorem union_spec (h : HeaderOk c com) (v : Slice forms.two_layer.Entry) (list : Option Usize) {es}
    (hv : Reads (listSize com) v.val es) : union c v list ⦃ u =>
      u.length = 2 ^ (classOf (listSize com)).lc / 64 ∧
        bitSet 64 (u64s u.val) = unionTo (classOf (listSize com)) es (fun i => Takes list (es i)) v.length ⦄ := by
  have hmax : 2 ^ 21 ≤ Usize.max := by scalar_tac
  have hH : (classOf (listSize com)).H ≤ 4032 ∧ (classOf (listSize com)).lc ≤ 14 := by
    rcases class_cases (listSize com) with ⟨_, a, b⟩ | ⟨_, _, a, b⟩ | ⟨_, a, b⟩ <;> rw [b, a] <;> simp
  have hc := h.lc
  have hS := indices_holds h
  unfold union
  simp only [header.Header.impl.lc, bind_tc_ok]
  have hb : c.lc.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨p, hp, _⟩
  have hp' : p.val = 2 ^ (classOf (listSize com)).lc := by
    have : 2 ^ (classOf (listSize com)).lc ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) hH.2
    rw [hp, hc, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨q, hq⟩
  step as ⟨z, hz, hzl⟩
  step with indices_a_shard_spec h as ⟨H, hH'⟩
  step as ⟨H2, hH2⟩
  step as ⟨full, hf⟩
  have hf' : full.val = (classOf (listSize com)).H / 8 := by scalar_tac
  unfold union_loop
  apply range_loop _ (Slice.len v) (fun k (u : alloc.vec.Vec U64) => k ≤ v.length ∧
    u.length = 2 ^ (classOf (listSize com)).lc / 64 ∧
      bitSet 64 (u64s u.val) = unionTo (classOf (listSize com)) es (fun i => Takes list (es i)) k)
  · intro i it it' u hi hI e
    simp only [union_loop.body, e]
    obtain ⟨h1, h2, h3⟩ := hI
    have hi' : i.val < v.val.length := by scalar_tac
    obtain ⟨ok1, ok2⟩ := hv _ hi'
    have add : ∀ s : Slice U64, s.val = u.val → Entry.add_to v.val[i.val] s full ⦃ s' =>
        s'.val.length = 2 ^ (classOf (listSize com)).lc / 64 ∧
          bitSet 64 (u64s s'.val) = bitSet 64 (u64s u.val) ∪ (classOf (listSize com)).named (es i.val) ⦄ := by
      intro s hs
      have hix : ∀ j < full.val, j / 8 < v.val[i.val].bits.length := fun j hj => by
        rw [ok1.len]; exact copy_index hS (by omega)
      step as ⟨s', hs'⟩
      have hl := congrArg List.length hs'
      simp only [u64s, List.length_map, length_copyTo, hs] at hl
      refine ⟨hl.trans h2, ?_⟩
      rw [← ok2, ← bitSet_copy hS ok1.step4 (bits := u64s v.val[i.val].bits.val) rfl (by simpa [u64s] using h2), ← hf',
        hs', hs]
      rfl
    have hsucc := unionTo_succ (classOf (listSize com)) es (fun i => Takes list (es i)) i.val
    cases list with
    | none =>
      rw [if_pos (by simp [Takes])] at hsucc
      simp only [bind_tc_ok, if_true, alloc.vec.Vec.deref_mut, lift]
      step as ⟨x, hx⟩
      subst hx
      step with add _ rfl as ⟨s, s1, s2⟩
      exact Or.inl ⟨_, rfl, hi', s1, by rw [hsucc, ← h3, ← s2]; rfl⟩
    | some r =>
      simp only [alloc.vec.Vec.deref_mut, lift]
      step as ⟨y, hy⟩
      have hb : y.pair_list = r ↔ Takes (some r) (es i.val) := by
        simp only [Takes, ← ok2, entOf, hy, Option.mem_def, Option.some.injEq, forall_eq']
        exact ⟨fun a => by rw [a], fun a => by scalar_tac⟩
      simp only [decide_eq_true_eq]
      split
      · rename_i hb1
        rw [if_pos (hb.1 hb1)] at hsucc
        step as ⟨x, hx⟩
        subst hx
        step with add _ rfl as ⟨s, s1, s2⟩
        exact Or.inl ⟨_, rfl, hi', s1, by rw [hsucc, ← h3, ← s2]; rfl⟩
      · rename_i hb1
        rw [if_neg (fun a => hb1 (hb.2 a))] at hsucc
        simp only [spec_ok]
        exact Or.inl ⟨_, rfl, hi', h2, by rw [hsucc, h3]⟩
  · intro it it' u k hk hI e
    simp only [union_loop.body, e, bind_tc_ok]
    exact ⟨u, rfl, hI.2.1, by rw [hI.2.2, show k = v.length by scalar_tac]⟩
  · refine ⟨by simp, by omega, ?_⟩
    simp [hz, indices_zero]

theorem weight_of_spec (h : HeaderOk c com) (indices : Slice U32) (hr : (u32s indices.val).Pairwise (· < ·))
    (hn : ∀ x ∈ u32s indices.val, x < listSize com) :
    weight_of c indices ⦃ r => r.val = ∑ j ∈ (u32s indices.val).toFinset, weightOf com j ⦄ := by
  rw [← sum_map_rising _ hr]
  unfold weight_of weight_of_loop
  have hlt := sum_take_indices_lt h.opens hr hn
  apply range_loop _ (Slice.len indices)
    (fun k (w : U64) => w.val = (((u32s indices.val).map (weightOf com)).take k).sum)
  · intro i it it' w hi hI e
    simp only [weight_of_loop.body, e]
    have hi' : i.val < indices.val.length := by scalar_tac
    have hm : indices.val[i.val].val ∈ u32s indices.val := List.mem_map.2 ⟨_, List.getElem_mem hi', rfl⟩
    have ht : (((u32s indices.val).map (weightOf com)).take (i.val + 1)).sum =
        (((u32s indices.val).map (weightOf com)).take i.val).sum + weightOf com indices.val[i.val].val := by
      rw [List.sum_take_succ _ _ (by simp [u32s]; exact hi')]
      simp [u32s]
    have := hlt (i.val + 1)
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    have hj2 : j1.val = (indices.val[i.val]).val := by rw [hj1, U32.cast_Usize_val_eq, hj]
    step with weight_spec h j1 (by rw [hj2]; exact hn _ hm) as ⟨wt, hwt⟩
    rw [hj2] at hwt
    step*
  · intro it it' w k hk hI e
    simp only [weight_of_loop.body, e]
    step*
    refine ⟨w, rfl, ?_⟩
    rw [hI, List.take_of_length_le (by simp [u32s]; scalar_tac)]
  · simp

theorem weight_met_spec (h : HeaderOk c com) (bits : Slice U64) (need : Need)
    (hl : bits.length = 2 ^ (classOf (listSize com)).lc / 64) (hn : ∀ j ∈ bitSet 64 (u64s bits.val), j < listSize com) :
    weight_met c bits need ⦃ r =>
      ExactK r (Met need (∑ j ∈ bitSet 64 (u64s bits.val), weightOf com j) (totalOf com)) (· = .BelowNeed)
        fun w => w.val = ∑ j ∈ bitSet 64 (u64s bits.val), weightOf com j ⦄ := by
  have hw := n_le (indices_holds h)
  have loop : ∀ e : Usize, e.val = listSize com → weight_met_loop ⟨0#usize, e⟩ c bits 0#u64
      ⦃ w => w.val = ∑ j ∈ bitSet 64 (u64s bits.val), weightOf com j ⦄ := by
    intro e he
    rw [← weightTo_all _ hn]
    unfold weight_met_loop
    apply range_loop _ e (fun k (w : U64) => k ≤ e.val ∧ w.val = weightTo (weightOf com) (bitSet 64 (u64s bits.val)) k)
    · intro i it it' w hi hI e1
      simp only [weight_met_loop.body, e1]
      have hb : i.val / 64 < bits.val.length := by scalar_tac
      have ht := bit_test (u64s bits.val) i.val
      rw [indices_getD_u64 _ _ hb] at ht
      have hs := weightTo_succ (weightOf com) (bitSet 64 (u64s bits.val)) i.val
      have hb2 := weightTo_lt h.opens (bitSet 64 (u64s bits.val)) (m := i.val + 1) (by omega)
      step as ⟨q, hq⟩
      step as ⟨x, hx⟩
      step as ⟨m, hm⟩
      step as ⟨y, hy, _⟩
      step as ⟨z, hz, _⟩
      have hz' : z.val = (bits.val[i.val / 64].val >>> (i.val % 64)) &&& 1 := by simp [hz, hy, hx, hq, hm]
      split
      · rename_i h1
        have : i.val ∈ bitSet 64 (u64s bits.val) := ht.1 (by rw [← hz', h1]; rfl)
        rw [if_pos this] at hs
        step with weight_spec h as ⟨a, ha⟩
        step as ⟨b, hb⟩
        exact Or.inl ⟨_, rfl, by omega, by omega⟩
      · rename_i h1
        have : i.val ∉ bitSet 64 (u64s bits.val) := fun a => h1 (by have := ht.2 a; scalar_tac)
        rw [if_neg this] at hs
        simp only [spec_ok]
        exact Or.inl ⟨_, rfl, by omega, by omega⟩
    · intro it it' w k hk hI e1
      simp only [weight_met_loop.body, e1, bind_tc_ok]
      exact ⟨w, rfl, by rw [hI.2, show k = listSize com by omega]⟩
    · simp [weightTo]
  unfold weight_met
  simp only [header.Header.impl.n, header.Header.impl.total, bind_tc_ok]
  step as ⟨e, he⟩
  step with loop e (by have := h.n; scalar_tac) as ⟨w, hw⟩
  step with met_spec as ⟨b, hb⟩
  rw [hw, h.total] at hb
  split <;> simp_all [ExactK]

end Refine.Aggregate.Check.Mod
