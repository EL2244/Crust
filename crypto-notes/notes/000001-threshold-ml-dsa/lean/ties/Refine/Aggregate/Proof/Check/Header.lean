import Refine.Aggregate.Proof.Check.Abs
import Refine.Aggregate.Proof.Check.Address
import Refine.Aggregate.Proof.Check.Get
import Refine.Aggregate.Proof.Messages.Loop
import Rust.AggregateVerify.Funs.AggregateHashSrcFrame
import Rust.AggregateVerify.Funs.Bytes
import Rust.Std.SpecIter
open Aggregate.Reader Refine.Aggregate.Messages aggregate_verify.header

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

variable {c : Header}

theorem of_eights_spec (e : Slice (Std.Array U8 8#usize)) :
    base.of_eights e ⦃ v => v.val = e.val.map core.num.U64.from_le_bytes ⦄ := by
  unfold base.of_eights base.of_eights_loop
  refine range_loop _ _ (fun k (v : alloc.vec.Vec U64) => k ≤ e.val.length ∧
    v.val = (e.val.take k).map core.num.U64.from_le_bytes) _ ?_ ?_ _ _ ⟨by simp, by simp [alloc.vec.Vec.with_capacity]⟩
  · rintro i it it' v hi ⟨_, hv⟩ x
    simp only [base.of_eights_loop.body, x, bind_tc_ok, lift]
    have hi' : i.val < e.val.length := by simpa using hi
    have hl : v.val.length = i.val := by rw [hv]; simp; omega
    step as ⟨a, ha⟩
    step as ⟨w, hw⟩
    refine .inl ⟨_, rfl, by omega, ?_⟩
    rw [hw, hv, List.take_add_one, List.getElem?_eq_getElem hi', ha, List.map_append]
    rfl
  · rintro it it' v k hk ⟨h1, hv⟩ x
    simp only [base.of_eights_loop.body, x, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hv, List.take_of_length_le (by simpa using hk)]

@[step] theorem whole_words_spec (b : Slice U8) :
    base.whole_words b ⦃ v => wds v.val = (wordsOf (bytes b.val)).take (b.length / 8) ⦄ := by
  obtain ⟨e, r, he, hc⟩ := Rust.as_chunks_spec 8#usize (by simp) b
  unfold base.whole_words
  simp only [he, bind_tc_ok]
  step with of_eights_spec as ⟨v, hv⟩
  have hl : e.val.length = b.val.length / 8 := by simpa using congrArg List.length hc
  have hw := length_wordsOf (bytes b.val)
  rw [bytes_length] at hw
  apply List.ext_getElem
  · simp [hv, hl, hw]; omega
  · intro i h1 h2
    have hi : i < e.val.length := by simpa [hv] using h1
    have ea : e.val[i].val = (b.val.drop (8 * i)).take 8 := by
      have := congrArg (·[i]?) hc
      simpa [hi, hl ▸ hi] using this
    have := wd_from_le_bytes b.val i e.val[i] fun k hk => by
      rw [ea]; simp [hk, List.getD_eq_getElem?_getD]; rfl
    rw [List.getD_eq_getElem _ _ (by omega)] at this
    simp only [wds, hv, List.getElem_map, List.getElem_take, this]

@[step] theorem words_spec (b : Slice U8) :
    base.words b ⦃ r => Exact r (8 ∣ b.length) fun v => wds v.val = wordsOf (bytes b.val) ⦄ := by
  unfold base.words
  step*
  · have h8 : 8 ∣ b.length := by simp at b1_post; scalar_tac
    refine ⟨h8, ?_⟩
    show wds v.val = _
    rw [v_post, List.take_of_length_le]
    rw [length_wordsOf, bytes_length]
    simp only [Slice.length] at h8 ⊢
    omega
  · simp only [Exact]
    intro h8
    simp at b1_post
    scalar_tac

theorem com_from_fn {T F : Type} (inst : core.ops.function.FnMut F Usize T) (f : F) (g : ℕ → T) (N : ℕ)
    (hf : ∀ i : Usize, i.val < N → inst.call_mut f i ⦃ p => p = (g i.val, f) ⦄) (k i : ℕ) (h) (hk : i + k ≤ N) :
    core.array.fromFnFrom inst k i h f ⦃ l => l.val = (List.range' i k).map g ⦄ := by
  induction k generalizing i with
  | zero => simp [core.array.fromFnFrom]
  | succ k ih =>
    unfold core.array.fromFnFrom
    obtain ⟨p, hp, rfl⟩ := (WP.spec_equiv_exists _ _).1 (hf (Usize.ofNatCore i (by simp only [Usize.max, Usize.numBits] at h; omega))
      (by simp; omega))
    rw [hp]
    simp only [bind_tc_ok]
    step with ih (i + 1) (by omega) (by omega) as ⟨l, hl⟩
    simp [hl, List.range'_succ]

@[step] theorem met_spec (need : Need) (w t : U64) : Need.met need w t ⦃ r => r = true ↔ Met need w.val t.val ⦄ := by
  cases need with
  | MoreThan a b =>
    simp only [Need.met]
    by_cases h : a < b
    · simp only [h, if_true, lift, bind_tc_ok]
      have e1 := core.convert.num.FromU128U64.from_val_eq w
      have e2 := core.convert.num.FromU128U32.from_val_eq b
      have e3 := core.convert.num.FromU128U64.from_val_eq t
      have e4 := core.convert.num.FromU128U32.from_val_eq a
      step*
      simp only [Met]
      constructor
      · intro h'; refine ⟨by scalar_tac, ?_⟩; scalar_tac
      · intro h'; scalar_tac
    · simp only [h, if_false, WP.spec_ok, Met]
      scalar_tac
  | AtLeast x => simp [Need.met, base.number, Met]

@[step] theorem need_valid_spec (m) (need : Need) : Need.valid need ⦃ r => r = true ↔ NeedValid (.One m need) ⦄ := by
  cases need <;> simp [Need.valid, NeedValid]

theorem meets_spec (s : Signers) (need : Need) :
    s.meets need ⦃ r => r = true ↔ Met need s.weight.val s.total.val ⦄ := by
  unfold signers.Signers.meets
  step with met_spec
  assumption

@[step] theorem total_of_spec (w : Slice U64) : header.total_of w ⦃ r =>
    r.map (·.val) = if (u64s w.val).sum < 2 ^ 64 then some (u64s w.val).sum else none ⦄ := by
  unfold header.total_of total_of_loop
  refine range_loop _ _ (fun k (t : U64) => t.val = ((u64s w.val).take k).sum) _ ?_ ?_ _ _ (by simp)
  · rintro i it it' t hi ht x
    simp only [total_of_loop.body, x, bind_tc_ok, lift]
    have hi' : i.val < w.val.length := by simpa using hi
    step as ⟨a, ha⟩
    have e := sum_take_succ (u64s w.val) (i := i.val) (by simpa [u64s] using hi')
    have ea : (u64s w.val).getD i.val 0 = a.val := by simp [u64s, List.getD_eq_getElem?_getD, hi', ha]
    have le := sum_take_le (u64s w.val) (i.val + 1)
    have c := U64.checked_add_bv_spec t a
    cases o : U64.checked_add t a with
    | none =>
      rw [o] at c
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok]
      refine (WP.spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [if_neg (by scalar_tac)]; rfl
    | some z =>
      rw [o] at c
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      exact (WP.spec_ok _).2 (.inl ⟨_, rfl, by scalar_tac⟩)
  · rintro it it' t k hk ht x
    simp only [total_of_loop.body, x, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simpa [u64s] using hk)] at ht
    rw [if_pos (by scalar_tac), ← ht]; rfl

@[step] theorem all_one_spec (w : Slice U64) :
    all_one w ⦃ r => r = true ↔ ∀ x ∈ w.val, x.val = 1 ⦄ := by
  unfold all_one all_one_loop
  refine range_scan _ _ (fun k => ∀ j, (h : j < w.val.length) → j < k → w.val[j].val = 1) _ ?_ ?_ _ (by simp)
  · rintro i it it' hi h x
    simp only [all_one_loop.body, x, bind_tc_ok]
    have hi' : i.val < w.val.length := by simpa using hi
    step as ⟨a, ha⟩
    split
    · refine (WP.spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun c => ?_⟩)
      have := c a (ha ▸ List.getElem_mem hi')
      scalar_tac
    · refine (WP.spec_ok _).2 (.inl ⟨rfl, fun j a1 a2 => ?_⟩)
      by_cases c : j = i.val
      · subst c; rw [← ha]; scalar_tac
      · exact h j a1 (by omega)
  · rintro it it' k hk h x
    simp only [all_one_loop.body, x, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, iff_of_true rfl fun y hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact h j hj (by simp at hk; omega)

theorem trusted_spec (b : Slice U8) : Id.trusted b ⦃ r =>
    match r with
    | some id => b.length = 64 ∧ wds id.val = wordsOf (bytes b.val)
    | none => b.length ≠ 64 ⦄ := by
  unfold Id.trusted core.array.TryFromSharedArraySlice.try_from
  by_cases h : b.len = 64#usize
  · have h' : b.val.length = 64 := by scalar_tac
    simp only [dif_pos h, bind_tc_ok, core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift]
    step as ⟨r, hr⟩
    cases r with
    | Err e => exact absurd (by simp [h']) hr
    | Ok v =>
      have hv : wds v.val = wordsOf (bytes b.val) := by simpa using hr.2
      have hl : v.val.length = 8 := by simpa [length_wordsOf, h'] using congrArg List.length hv
      have hs : v.slice.val = v.val := rfl
      simp only [bind_tc_ok, alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index]
      step as ⟨q, hq⟩
      cases q with
      | Err e => exact absurd (by simp [hs, hl]) hq
      | Ok a =>
        simp only [bind_tc_ok, WP.spec_ok]
        exact ⟨h', by rw [hq.1, hs, hv]⟩
  · simp only [dif_neg h, bind_tc_ok, core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, WP.spec_ok]
    scalar_tac

end Refine.Aggregate.Check
