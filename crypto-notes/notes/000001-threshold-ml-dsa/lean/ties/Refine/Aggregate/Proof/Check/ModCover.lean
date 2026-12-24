import Refine.Aggregate.Proof.Check.Cover
import Refine.Aggregate.Proof.Check.ModIndices
open Aggregate.Iop.KeyLists Aggregate.Reader Refine.Aggregate.Messages aggregate_verify.forms.two_layer aggregate_verify.pair_list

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

theorem valid_spec (h : HeaderOk c com) (a : Asked) (ha : AskedOk a) :
    Asked.valid a c ⦃ r => r = true ↔ (callOf a).Ok (listSize com) ∧ NeedValid a ⦄ := by
  cases a with
  | One m need =>
    unfold Asked.valid
    step with need_valid_spec m need as ⟨b, hb⟩
    simp only [callOf, Call.Ok, true_and]
    exact hb
  | PairLists all =>
    unfold Asked.valid
    simp only [get_n, bind_tc_ok, NeedValid, and_true, callOf, Call.Ok, List.length_map]
    have hlen : all.length = all.val.length := rfl
    split
    · rename_i h1
      split
      · rename_i h2
        have h4 : all.val.length ≤ 4 := by
          have e : MOST = 4#usize := by unfold MOST; rfl
          rw [e] at h2; scalar_tac
        step with indices_below_spec all c.n ha as ⟨b, hb⟩
        rw [hb, h.n]
        constructor
        · intro hx
          refine ⟨by scalar_tac, h4, fun list hs => ?_⟩
          obtain ⟨s, hs1, rfl⟩ := List.mem_map.1 hs
          have hok : PairListOk s := ha s hs1
          refine ⟨?_, by rw [hok.fst]; exact hok.rising, fun p hp => ?_⟩
          · intro e
            have := congrArg List.length e
            rw [pairsOf, List.length_zip, listOf_length, hok.count, Nat.min_self] at this
            exact hok.some (List.eq_nil_of_length_eq_zero this)
          · have : p.1 ∈ indicesIn s := by
              rw [← hok.fst]; exact List.mem_map_of_mem hp
            exact hx s hs1 _ this
        · rintro ⟨-, -, hx⟩ s hs x hxs
          have := (hx (pairsOf s) (List.mem_map_of_mem hs)).2.2
          rw [← (ha s hs).fst] at hxs
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hxs
          exact this p hp
      · rename_i h2
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨-, h4, -⟩
        have e : MOST = 4#usize := by unfold MOST; rfl
        rw [e] at h2; scalar_tac
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨h1, -, -⟩
      scalar_tac

theorem unionTo_iff (s : Aggregate.Reader.Mod.Shape) (es : ℕ → Entries.Entry) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (m : ℕ)
    (h : ∀ c < m, P c ↔ Q c) : unionTo s es P m = unionTo s es Q m := by
  ext j
  simp only [mem_unionTo]
  exact ⟨fun ⟨c, hc, hp, hj⟩ => ⟨c, hc, (h c hc).1 hp, hj⟩, fun ⟨c, hc, hp, hj⟩ => ⟨c, hc, (h c hc).2 hp, hj⟩⟩

theorem class_bits (n : ℕ) : 2 ^ (classOf n).lc / 64 ≤ 256 ∧ 1 ≤ 2 ^ (classOf n).lc / 64 := by
  rcases class_cases n with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> simp

theorem pairList_covered_spec (h : HeaderOk c com) (v : Slice forms.two_layer.Entry) {es}
    (hv : Reads (listSize com) v.val es) (r : Usize) (sh : PairList) (hs : PairListOk sh)
    (hn : ∀ x ∈ indicesIn sh, x < listSize com) :
    list_covered c v r sh ⦃ res => ExactK res
      (listed (pairsOf sh) = unionTo (classOf (listSize com)) es (fun i => (es i).r = r.val) v.length) (· = .Cover)
      fun sg => shownOf sg = ⟨pairsOf sh, ∑ j ∈ listed (pairsOf sh), weightOf com j, totalOf com⟩ ∧
        sg.id = c.id ∧ Readable sg ⦄ := by
  have hcb := class_bits (listSize com)
  have hnle := n_le (indices_holds h)
  unfold list_covered
  step with union_spec h v (some r) hv as ⟨named, hn1, hn2⟩
  rw [unionTo_iff _ _ _ (fun i => (es i).r = r.val) _ fun i _ => by simp [Takes]] at hn2
  step with indices_spec sh as ⟨s1, hs1⟩
  have hindex : u32s s1.val = indicesIn sh := by rw [hs1]; rfl
  have hsb : ∀ x ∈ u32s s1.val, x < 64 * named.len.val := by
    intro x hx; rw [hindex] at hx; have := hn x hx; simp only [alloc.vec.Vec.len, hn1]; scalar_tac
  step with bits_of_spec s1 named.len hsb as ⟨bits, hb1, hb2⟩
  rw [hindex] at hb2
  step with within_spec bits.deref named.deref (by rw [Slice.length, Slice.length, deref_val_c, deref_val_c]; scalar_tac) as ⟨w1, hw1⟩
  have hb3 : bitSet 64 (u64s bits.deref.val) = (indicesIn sh).toFinset := by rw [deref_val_c]; exact hb2
  have hn3 : bitSet 64 (u64s named.deref.val) = unionTo (classOf (listSize com)) es (fun i => (es i).r = r.val) v.length := by
    rw [deref_val_c]; exact hn2
  rw [hb3, hn3, ← listed_pairList hs] at hw1
  simp only [base.demand_eq, bind_tc_ok]
  by_cases e1 : w1 = true
  · rw [if_pos e1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with within_spec named.deref bits.deref (by rw [Slice.length, Slice.length, deref_val_c, deref_val_c]; scalar_tac) as ⟨w2, hw2⟩
    rw [hb3, hn3, ← listed_pairList hs] at hw2
    by_cases e2 : w2 = true
    · rw [if_pos e2]
      simp only [bind_tc_ok]
      step with indices_spec sh as ⟨s5, hs5⟩
      have hindex5 : u32s s5.val = indicesIn sh := by rw [hs5]; rfl
      step with weight_of_spec h s5 (by rw [hindex5]; exact hs.rising) (by rw [hindex5]; exact hn) as ⟨wt, hwt⟩
      simp only [get_id, get_total, Signers.of_pair_list, PairList.Insts.CoreCloneClone.clone,
        alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok, WP.spec_ok, ExactK]
      have hsb2 : setBitsOf bits.val = indicesIn sh := by rw [setBitsOf_eq, hb2, indices_sort hs]
      refine ⟨le_antisymm (hw1.1 e1) (hw2.1 e2), ?_, trivial, readable_pairList hs (by rw [hb1]; scalar_tac) hsb2⟩
      simp only [shownOf, hsb2, hwt, hindex5, h.total, listed_pairList hs]
      rfl
    · rw [if_neg e2]
      simp only [bind_tc_ok]
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      exact ⟨fun e => e2 (hw2.2 (le_of_eq e.symm)), rfl⟩
  · rw [if_neg e1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨fun e => e1 (hw1.2 (le_of_eq e)), rfl⟩

theorem pairLists_covered_spec (h : HeaderOk c com) (v : Slice forms.two_layer.Entry) {es}
    (hv : Reads (listSize com) v.val es) (all : Slice PairList) (ha : ∀ s ∈ all.val, PairListOk s)
    (hn : ∀ s ∈ all.val, ∀ x ∈ indicesIn s, x < listSize com) :
    lists_covered c v all ⦃ res => ExactK res
      (∀ r < all.val.length, listed ((all.val.map pairsOf).getD r []) =
        unionTo (classOf (listSize com)) es (fun i => (es i).r = r) v.length) (· = .Cover)
      fun out => Shows c ((all.val.map pairsOf).map (coverShown com)) out.val ⦄ := by
  have hg : ∀ r (hr : r < all.val.length), (all.val.map pairsOf).getD r [] = pairsOf all.val[r] := fun r hr => by
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map]
  unfold lists_covered lists_covered_loop
  refine range_loop _ _ (fun k (out : alloc.vec.Vec Signers) => k ≤ all.val.length ∧
    (∀ r < k, listed ((all.val.map pairsOf).getD r []) =
      unionTo (classOf (listSize com)) es (fun i => (es i).r = r) v.length) ∧
    Shows c (((all.val.take k).map pairsOf).map (coverShown com)) out.val) _ ?_ ?_ _ _
    ⟨by simp, by simp, by simp [alloc.vec.Vec.with_capacity, Shows]⟩
  · rintro i it it' out hi ⟨-, hp, hS⟩ e
    have hi' : i.val < all.val.length := by simpa using hi
    have hlen : out.val.length = i.val := by
      have := congrArg List.length hS.1
      simp only [List.length_map, List.length_take] at this
      omega
    simp only [lists_covered_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨sh, hsh⟩
    subst hsh
    have hm := List.getElem_mem hi'
    step with pairList_covered_spec h v hv i _ (ha _ hm) (hn _ hm) as ⟨r1, hr1⟩
    cases r1 with
    | Ok sg =>
      obtain ⟨h1, h2, h3, h4⟩ := hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step as ⟨out1, ho⟩
      refine .inl ⟨_, rfl, hi', fun r hr => ?_, ?_, fun s hs => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with a | rfl
        · exact hp r a
        · rw [hg _ hi']; exact h1
      · rw [ho, List.map_append, hS.1, List.take_add_one, List.getElem?_eq_getElem hi']
        rw [Option.toList_some, List.map_append, List.map_append, List.map_singleton, h2]
        rfl
      · rw [ho, List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · exact hS.2 s hs
        · exact ⟨h3, h4⟩
    | Err x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
        WP.spec_ok]
      exact .inr ⟨_, rfl, fun a => hr1.1 (by rw [← hg _ hi']; exact a _ hi'), hr1.2⟩
  · rintro it it' out k hk1 ⟨hk2, hp, hS⟩ e
    simp only [lists_covered_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    obtain rfl : k = all.val.length := le_antisymm hk2 (by simpa using hk1)
    rw [List.take_length] at hS
    exact ⟨_, rfl, hp, hS⟩

theorem pairLists_named {n} {v : Slice forms.two_layer.Entry} {es} (hv : Reads n v.val es) (k : ℕ) :
    (∀ x ∈ v.val, x.pair_list.val < k) ↔ ∀ i < v.length, (es i).r < k := by
  constructor
  · intro a i hi
    rw [← (hv i hi).2]
    exact a _ (List.getElem_mem hi)
  · intro a x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := a i hi
    rwa [← (hv i hi).2] at this

theorem covered_spec (h : HeaderOk c com) (a : Asked) (ha : AskedOk a) (hc : (callOf a).Ok (listSize com))
    (v : Slice forms.two_layer.Entry) {es} (hv : Reads (listSize com) v.val es) :
    Asked.covered a c v ⦃ r => ExactK r ((classOf (listSize com)).Step5 v.length es (callOf a) ∧
        NeedMet a (resultsAt com v.length es (callOf a)))
      (fun e => ¬ (classOf (listSize com)).Step5 v.length es (callOf a) ∧ e = .Cover ∨
        (classOf (listSize com)).Step5 v.length es (callOf a) ∧ e = .BelowNeed)
      fun out => Shows c (resultsAt com v.length es (callOf a)) out.val ⦄ := by
  have hcb := class_bits (listSize com)
  unfold Asked.covered
  cases a with
  | One m need =>
    simp only [bind_tc_ok]
    step with pairLists_below_spec v 1#usize as ⟨b, hb⟩
    rw [pairLists_named hv] at hb
    have hb' : b = true ↔ (classOf (listSize com)).Step5 v.length es (callOf (.One m need)) :=
      hb.trans (step5_one _ _ _ _).symm
    simp only [base.demand_eq, bind_tc_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
        WP.spec_ok]
      exact ⟨fun a => absurd (hb'.2 a.1) (by simp), .inl ⟨fun a => absurd (hb'.2 a) (by simp), rfl⟩⟩
    | true =>
      simp only [if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with union_spec h v none hv as ⟨bits, h1, h2⟩
      rw [unionTo_iff _ _ _ (fun _ => True) _ fun i _ => by simp [Takes]] at h2
      have hl : listed (pairList (classOf (listSize com)) v.length es (.one (msgOf m))) = bitSet 64 (u64s bits.val) := by
        rw [pairList_one, h2, listed, List.map_map]
        simp [Function.comp_def]
      have h3 : ∀ j ∈ bitSet 64 (u64s bits.deref.val), j < listSize com := by
        rw [deref_val_c, h2]
        exact unionTo_lt _ _ _ fun i hi => by rw [← (hv i hi).2]; exact (hv i hi).1.step4
      step with weight_met_spec h bits.deref need (by rw [Slice.length, deref_val_c]; exact h1) h3 as ⟨r1, hr1⟩
      rw [deref_val_c, ← hl] at hr1
      cases r1 with
      | Ok w =>
        simp only [get_id, get_total, Signers.new, api.message.Message.Insts.CoreConvertAsRefMessage.as_ref,
          formed_clone, bind_tc_ok, lift, WP.spec_ok]
        refine ⟨⟨hb'.1 rfl, fun s hs => ?_⟩, ?_⟩
        · obtain rfl := List.mem_singleton.1 hs
          exact hr1.1
        · have e := hr1.2
          simp only at e
          show Shows _ _ _
          rw [Shows, into_vec_one, List.map_singleton]
          refine ⟨?_, fun s hs => ?_⟩
          · simp only [shownOf, resultsAt, callOf, List.map_singleton, e, h.total, setBitsOf_eq, h2]
            rw [pairList_one]
          · obtain rfl := List.mem_singleton.1 hs
            exact ⟨rfl, by show bits.length ≤ 256; omega, ha⟩
      | Err x =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        exact ⟨fun a => hr1.1 (a.2 _ (List.mem_singleton.2 rfl)), .inr ⟨hb'.1 rfl, hr1.2⟩⟩
  | PairLists all =>
    simp only [bind_tc_ok]
    step with pairLists_below_spec v all.len as ⟨b, hb⟩
    rw [pairLists_named hv] at hb
    simp only [base.demand_eq, bind_tc_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
        WP.spec_ok]
      exact ⟨fun a => absurd (hb.2 (by simpa using a.1.1)) (by simp),
        .inl ⟨fun a => absurd (hb.2 (by simpa using a.1)) (by simp), rfl⟩⟩
    | true =>
      simp only [if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have hn : ∀ s ∈ all.val, ∀ x ∈ indicesIn s, x < listSize com := fun s hs x hx => by
        have := (hc.2.2 (pairsOf s) (List.mem_map_of_mem hs)).2.2
        rw [← (ha s hs).fst] at hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact this p hp
      refine WP.spec_mono (pairLists_covered_spec h v hv all ha hn) fun r hr => ?_
      have e : (∀ r < all.val.length, listed ((all.val.map pairsOf).getD r []) =
          unionTo (classOf (listSize com)) es (fun i => (es i).r = r) v.length) ↔
          (classOf (listSize com)).Step5 v.length es (callOf (.PairLists all)) ∧
            NeedMet (.PairLists all) (resultsAt com v.length es (callOf (.PairLists all))) := by
        simp only [callOf, Mod.Indices.Class.Step5, NeedMet, and_true, List.length_map, unionTo]
        exact (and_iff_right (by simpa using hb.1 rfl)).symm
      cases r with
      | Ok out => exact ⟨e.1 hr.1, hr.2⟩
      | Err x => exact ⟨fun a => hr.1 (e.2 a), .inl ⟨fun a => hr.1 (e.2 ⟨a, trivial⟩), hr.2⟩⟩

end Refine.Aggregate.Check.Mod
