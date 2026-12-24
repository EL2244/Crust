import Refine.Aggregate.Proof.Rounds.ClimbLists
import Refine.Aggregate.Proof.Rounds.Rounds
import Refine.Aggregate.Proof.Table.Lib
open Aggregate.Reader aggregate_verify aggregate_verify.aggregate_hash.frame aggregate_verify.outer.rounds

namespace Refine.Aggregate.Rounds
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter ControlFlow
open aggregate_verify.outer.rounds (Rounds)

variable [X : aggregate_verify.Ext] {g : Cell Srt → Val} {I : Implements X g} {bits : ℕ} {tr : outer.rounds.Rounds} {t : Tx}

theorem hint_four (h : Rep I bits tr t) (n : Usize) (hn : n.val = 4) : tr.hint n ⦃ r tr' => match r with
    | .Ok w => 4 ≤ t.rest.length ∧ wds w.val = t.rest.take 4 ∧ Rep I bits tr' { t with rest := t.rest.drop 4 }
    | .Err _ => ¬ 4 ≤ t.rest.length ⦄ := by
  refine WP.spec_mono (hint_spec h n) ?_
  rintro ⟨r, tr'⟩ hm
  simp only [hn, on_hint] at hm ⊢
  by_cases c : 4 ≤ t.rest.length <;> cases r <;> simp_all [Meets]

def Paired4 (I : Implements X g) (bits : ℕ) (t : Tx) (o : Option (List (ℕ × Dig × Dig) × List Word))
    (r : core.result.Result (alloc.vec.Vec U64 × alloc.vec.Vec U64) base.Error) (tr' : outer.rounds.Rounds) : Prop :=
  match r with
  | .Ok x => ∃ P rest, o = some (P, rest) ∧ Inputs x.1.val x.2.val P ∧ Rep I bits tr' { t with rest := rest }
  | .Err _ => o = none

omit X in
theorem low_bit (j i : U64) (h : i.val = (j &&& 1#u64).val) : i = 0#u64 ↔ j.val % 2 = 0 := by
  have : i.val = j.val % 2 := by rw [h, UScalar.val_and, ← Nat.and_one_is_mod]; rfl
  constructor <;> intro _ <;> scalar_tac

omit X in
theorem both_spec (ix : Slice U64) (i : Usize) (j i4 : U64) (hi : i.val < ix.val.length)
    (h4 : i4 = 0#u64 ↔ j.val % 2 = 0) :
    (if i4 = 0#u64 then do
        let i5 ← i + 1#usize
        if i5 < ix.len then do
          let i7 ← i + 1#usize
          let i8 ← ix.index_usize i7
          let i9 ← j + 1#u64
          ok (decide (i8 = i9))
        else ok false
      else ok false : Result Bool)
      ⦃ b => b = true ↔ j.val % 2 = 0 ∧ ∃ h : i.val + 1 < ix.val.length, ix.val[i.val + 1].val = j.val + 1 ⦄ := by
  split
  · rename_i e
    have e' := h4.1 e
    step as ⟨i5, hi5⟩
    split
    · rename_i c
      have c' : i.val + 1 < ix.val.length := by scalar_tac
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      have e8 : i8 = ix.val[i.val + 1] := by simp only [hi8, hi7]
      rw [decide_eq_true_iff, e8]
      exact ⟨fun x => ⟨e', c', by rw [x, hi9]⟩, fun ⟨_, _, x⟩ => by scalar_tac⟩
    · rename_i c
      rw [WP.spec_ok]
      exact iff_of_false (by simp) fun ⟨_, x, _⟩ => c (by scalar_tac)
  · rename_i e
    rw [WP.spec_ok]
    exact iff_of_false (by simp) fun x => e (h4.2 x.1)

omit X in
theorem order_spec (ds : Slice (Array U64 4#usize)) (i : Usize) (i7 : U64) (flat : alloc.vec.Vec U64) (other : Slice U64)
    (hi : i.val < ds.val.length) (ho : other.val.length = 4) (hf : flat.val.length ≤ 2 ^ 20) :
    (if i7 = 0#u64 then do
        let a1 ← ds.index_usize i
        let s2 ← lift a1.to_slice
        let pairs2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 flat s2
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 other
      else do
        let pairs2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 flat other
        let a1 ← ds.index_usize i
        let s2 ← lift a1.to_slice
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 s2 : Result (alloc.vec.Vec U64))
      ⦃ v => v.val = if i7 = 0#u64 then flat.val ++ ds.val[i.val].val ++ other.val
        else flat.val ++ other.val ++ ds.val[i.val].val ⦄ := by
  have hd : ds.val[i.val].val.length = 4 := by simp
  split
  · step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have e : s.val = ds.val[i.val].val := by simp [hs, ha]
    step with Table.extend_spec core.clone.CloneU64 flat s (fun _ => rfl) (by rw [e, hd]; scalar_tac) as ⟨p, hp⟩
    step with Table.extend_spec core.clone.CloneU64 p other (fun _ => rfl)
      (by rw [hp, List.length_append, e, hd, ho]; scalar_tac) as ⟨q, hq⟩
    rw [hq, hp, e]
  · step with Table.extend_spec core.clone.CloneU64 flat other (fun _ => rfl) (by rw [ho]; scalar_tac) as ⟨p, hp⟩
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have e : s.val = ds.val[i.val].val := by simp [hs, ha]
    step with Table.extend_spec core.clone.CloneU64 p s (fun _ => rfl)
      (by rw [hp, List.length_append, e, hd, ho]; scalar_tac) as ⟨q, hq⟩
    rw [hq, hp, e]

theorem paired_loop_spec (ix : Slice U64) (ds : Slice (Array U64 4#usize)) (hl : ds.length = ix.length)
    (hx : ix.length ≤ 2 ^ 16) (h : Rep I bits tr t) :
    Rounds.paired_loop tr.chain tr.block tr.block_bits tr.taken tr.rest ix ds (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
      ⦃ r tr' => Paired4 I bits t (pairs (known ix.val ds.val) t.rest) r tr' ⦄ := by
  unfold Rounds.paired_loop
  apply loop.spec_decr_nat (fun q => ix.length - q.2.2.2.2.2.2.2.val)
    (fun q => ∃ P rest, Rep I bits ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1⟩ { t with rest := rest } ∧
      Inputs q.2.2.2.2.2.1.val q.2.2.2.2.2.2.1.val P ∧ P.length ≤ q.2.2.2.2.2.2.2.val ∧ q.2.2.2.2.2.2.2.val ≤ ix.length ∧
      pairs (known ix.val ds.val) t.rest =
        (pairs ((known ix.val ds.val).drop q.2.2.2.2.2.2.2.val) rest).map fun x => (P ++ x.1, x.2))
  · rintro ⟨c, s, b, k, s1, above, flat, i⟩ ⟨P, rest, hr, hP, hi, hi', he⟩
    simp only at hr hP hi hi' he ⊢
    have hlen := hP.len
    have hk := known_length (ix := ix.val) (ds := ds.val) hl
    unfold Rounds.paired_loop.body
    simp only []
    split
    · rename_i hlt
      have hlt' : i.val < ix.val.length := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨i4, hi4⟩
      have hds : i.val < ds.val.length := by scalar_tac
      have hki := known_get (ix := ix.val) (ds := ds.val) i.val (by omega) hlt' hds
      step with both_spec ix i j i4 hlt' (low_bit j i4 hi4) as ⟨both, hb⟩
      split
      · rename_i e
        obtain ⟨h0, h1, h2⟩ := hb.1 e
        step as ⟨i5, hi5⟩
        step as ⟨a, ha⟩
        have hd1 : i.val + 1 < ds.val.length := by scalar_tac
        have ea : a = ds.val[i.val + 1] := by simp only [ha, hi5]
        have hk1 := known_get (ix := ix.val) (ds := ds.val) (i.val + 1) (by omega) h1 hd1
        simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
        step as ⟨i6, hi6⟩
        step as ⟨above1, hab⟩
        step as ⟨i7, hi7⟩
        step with order_spec ds i i7 flat a.to_slice hds (by simp) (by scalar_tac) as ⟨flat1, hf⟩
        step as ⟨i8, hi8⟩
        step as ⟨i9, hi9⟩
        step as ⟨i10, hi10⟩
        have e10 : i10.val = i.val + 2 := by simp at hi8; omega
        rw [if_pos ((low_bit j i7 hi7).2 h0)] at hf
        refine ⟨⟨P ++ [(j.val / 2, fn ds.val[i.val], fn ds.val[i.val + 1])], rest, hr, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [hab, hf]
          exact hP.push _ _ _ _ (by rw [hi6, Nat.shiftRight_one]) (ofFn_fn _).symm (by rw [ea, Array.val_to_slice]; exact (ofFn_fn _).symm)
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [e10]; exact h1
        · simp only [e10]
          rw [he, pairs_both _ _ i.val (by omega) (by rw [hki, ← hj]; exact h0) (by rw [hki, hk1, ← hj]; exact h2), hki, hk1,
            Option.map_map, ← hj]
          simp [Function.comp_def]
        · simp only [e10]; scalar_tac
      · rename_i e
        have hnb : ¬ Both (known ix.val ds.val) i.val (by omega) := fun ⟨h0, h1, h2⟩ => e (hb.2 (by
          rw [hki, ← hj] at h0
          rw [hki, ← hj, known_get (i.val + 1) h1 (by omega) (by scalar_tac)] at h2
          exact ⟨h0, by omega, h2⟩))
        rw [pairs_one _ _ _ _ hnb, hki, ← hj] at he
        step with hint_four hr OUTER_DIGEST (by unfold OUTER_DIGEST; rfl) as ⟨r, self, hh⟩
        cases r with
        | Err er =>
          simp only at hh
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Paired4, he, hh]
        | Ok w =>
          obtain ⟨h4, hw, hr'⟩ := hh
          replace h4 : 4 ≤ rest.length := h4
          replace hw : wds w.val = rest.take 4 := hw
          have hwl : w.val.length = 4 := by rw [← wds_length, hw, List.length_take]; omega
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          step as ⟨i6, hi6⟩
          step as ⟨above1, hab⟩
          step as ⟨i7, hi7⟩
          step with order_spec ds i i7 flat w hds hwl (by scalar_tac) as ⟨flat1, hf⟩
          step as ⟨i8, hi8⟩
          step as ⟨i9, hi9⟩
          step as ⟨i10, hi10⟩
          have e10 : i10.val = i.val + 1 := by simp at hi8; omega
          have hs : wds w.val = List.ofFn fun i : Fin 4 => rest.getD i 0 := by rw [hw, ofFn_getD _ h4]
          refine ⟨⟨P ++ [sib (j.val, fn ds.val[i.val]) rest], rest.drop 4, hr', ?_, ?_, ?_, ?_⟩, ?_⟩
          · simp only [hab, hf]
            by_cases c : j.val % 2 = 0
            · rw [if_pos ((low_bit j i7 hi7).2 c)]
              exact hP.push _ _ _ _ (by rw [hi6, Nat.shiftRight_one]; rfl)
                (by simp only [sib, if_pos c]; exact (ofFn_fn _).symm) (by simp only [sib, if_pos c]; exact hs)
            · rw [if_neg fun x => c ((low_bit j i7 hi7).1 x)]
              exact hP.push _ _ _ _ (by rw [hi6, Nat.shiftRight_one]; rfl)
                (by simp only [sib, if_neg c]; exact hs) (by simp only [sib, if_neg c]; exact (ofFn_fn _).symm)
          · simp only [List.length_append, List.length_singleton]; omega
          · simp only [e10]; exact hlt'
          · simp only [e10]
            rw [he, if_pos h4, Option.map_map]
            simp [Function.comp_def]
          · simp only [e10]; scalar_tac
    · rename_i hge
      rw [WP.spec_ok]
      refine ⟨P, rest, ?_, hP, hr⟩
      rw [he, pairs_end _ _ _ (by rw [hk]; scalar_tac)]
      simp
  · exact ⟨[], t.rest, h, Inputs.nil, by simp, by simp, by simp⟩

theorem paired_spec (ix : Slice U64) (ds : Slice (Array U64 4#usize)) (hl : ds.length = ix.length)
    (hx : ix.length ≤ 2 ^ 16) (h : Rep I bits tr t) :
    tr.paired ix ds ⦃ r tr' => Paired4 I bits t (pairs (known ix.val ds.val) t.rest) r tr' ⦄ := by
  have h4 : OUTER_DIGEST = 4#usize := by
    unfold OUTER_DIGEST; rfl
  unfold Rounds.paired
  simp only [h4]
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  simpa only [alloc.vec.Vec.with_capacity] using paired_loop_spec ix ds hl hx h

end Refine.Aggregate.Rounds
