import Refine.Aggregate.Proof.Messages.Loop
import Refine.Aggregate.Proof.Rounds.Keccak
import Rust.AggregateVerify.Funs.Messages
open aggregate_verify.inner_hash

namespace Refine.Aggregate.Load.Shake
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Messages ControlFlow

@[step] theorem keccak_p_spec (s : Array U64 25#usize) (n : Usize) (h : n.val ≤ 24) :
    shake.keccak_p s n ⦃ _ => True ⦄ :=
  spec_mono (Rounds.permute_spec s n h) fun _ _ => trivial

@[step] theorem call_input_spec (y : Array U64 25#usize) (msg : Slice U64) (h : msg.length ≤ 16) :
    call_input y msg ⦃ _ => True ⦄ := by
  unfold call_input call_input_loop ZERO_LANE MSG
  step as ⟨s, back, hs⟩
  step as ⟨t, ht⟩
  refine spec_bind (range_loop _ 16#usize (fun _ _ => True) (fun _ => True) ?_ ?_ _ _ trivial) fun a _ => by step*
  · intro i it it' s hi _ e
    unfold call_input_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have : i.val < 16 := hi
    step*
  · intro it it' s k _ _ e
    unfold call_input_loop.body
    dsimp only; rw [e]; simp

@[step] theorem call_m_spec (y : Array U64 25#usize) (msg : Slice U64) (h : msg.length ≤ 16) :
    call y msg ⦃ _ => True ⦄ := by
  unfold call shake.keccak12
  step*

@[step] theorem feed_spec (x : Hasher 4#usize) (m : Slice U64) (h : x.n.val < 16) :
    Hasher.feed x m ⦃ (_, y) => y.n.val < 16 ⦄ := by
  unfold Hasher.feed Hasher.feed_loop
  dsimp only
  split
  · simpa using h
  step as ⟨i, hi⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  refine spec_bind (Rust.yields_loop _ m.val (fun _ st => st.2.2.val < 16) (fun st => st.2.2.val < 16) ?_ ?_
    (Rust.yields_slice_zero m) [] _ rfl h) fun ⟨a, b, c⟩ hc => by simpa using hc
  · rintro s s' ⟨a, b, c⟩ e hc
    unfold Hasher.feed_loop.body
    dsimp only; rw [e]; simpa using hc
  · rintro pre w rest s s' ⟨a, b, c⟩ - e hc
    unfold Hasher.feed_loop.body MSG
    dsimp only; rw [e]; simp only [bind_tc_ok]
    replace hc : c.val < 16 := hc
    step as ⟨u, back, hu⟩
    step as ⟨j, hj⟩
    split
    · step as ⟨t, ht⟩
      step as ⟨z⟩
      exact .inl ⟨_, rfl, by simp⟩
    · exact (spec_ok _).2 (.inl ⟨_, rfl, by scalar_tac⟩)

theorem fromFn_ok {T F : Type} (inst : core.ops.function.FnMut F Usize T) (f : F) (N : ℕ)
    (h : ∀ i : Usize, i.val < N → ∃ x, inst.call_mut f i = ok (x, f)) :
    ∀ n i hb, i + n ≤ N → core.array.fromFnFrom inst n i hb f ⦃ _ => True ⦄
  | 0, _, _, _ => by simp [core.array.fromFnFrom]
  | n + 1, i, hb, hn => by
    unfold core.array.fromFnFrom
    obtain ⟨x, e⟩ := h (Usize.ofNatCore i (by simp only [Usize.max, Usize.numBits] at hb; omega)) (by simp; omega)
    rw [e]
    simp only [bind_tc_ok]
    exact spec_bind (fromFn_ok inst f N h n (i + 1) _ (by omega)) fun _ _ => by simp

theorem hw_eq : shake.hw 4#usize = ok 7#usize := by simp [shake.hw]

@[step] theorem digest_new_spec (w : Slice U64) (h : 7 ≤ w.length) : shake.Digest.new 4#usize w ⦃ _ => True ⦄ := by
  unfold shake.Digest.new core.array.from_fn
  refine spec_bind (Pₘ := fun _ => True) (spec_bind (fromFn_ok _ w 8 (fun i _ => ?_) _ _ _ (by simp)) fun _ _ => (spec_ok _).2 trivial)
    fun _ _ => by simp
  simp only [shake.Digest.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut, hw_eq, bind_tc_ok]
  split
  · obtain ⟨x, e, -⟩ := spec_imp_exists (Slice.index_usize_spec w i (by scalar_tac))
    exact ⟨x, by rw [e]; simp⟩
  · exact ⟨_, rfl⟩

@[step] theorem finish_spec (x : Hasher 4#usize) (h : x.n.val < 16) : Hasher.finish x ⦃ _ => True ⦄ := by
  unfold Hasher.finish
  split
  · simp
  refine spec_bind (Pₘ := fun _ => True) ?_ fun s _ => ?_
  · step*
  · simp only [hw_eq, bind_tc_ok]
    step*

theorem iv_word_ok (tag dom : U64) (len : Usize) : iv_word tag dom len ⦃ _ => True ⦄ := by
  have e1 : TAG_BOUND = ok 65536#u64 := by unfold TAG_BOUND; rfl
  have e2 : DOM_BOUND = ok 16777216#u64 := by unfold DOM_BOUND; rfl
  have e3 : LEN_BOUND ⦃ x => x.val = 2 ^ 24 ⦄ := by
    unfold LEN_BOUND
    have hs : 2 ^ 32 ≤ Usize.size := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
    have hb : (24#i32).val < System.Platform.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    step as ⟨x, hx⟩
    rw [hx]
    exact Nat.mod_eq_of_lt (by omega)
  unfold iv_word
  simp only [e1, e2, bind_tc_ok]
  split
  · simp
  split
  · simp
  refine spec_bind e3 fun x hx => ?_
  split
  · simp
  step as ⟨a, ha⟩
  have : a.val ≤ dom.val * 2 ^ 16 := by rw [ha, Nat.shiftLeft_eq]; exact Nat.mod_le _ _
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  have : d.val ≤ c.val * 2 ^ 40 := by rw [hd, Nat.shiftLeft_eq]; exact Nat.mod_le _ _
  have : c.val ≤ len.val := by rw [hc]; scalar_tac
  step*

theorem iv_ok (tag dom : U64) (len : Usize) : iv tag dom len ⦃ _ => True ⦄ := by
  have key (d : U64) : (do
      let r ← iv_word tag d len
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ← Array.update (Array.repeat 25#usize 0#u64) IV_LANE val
        ok (core.result.Result.Ok s1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array Std.U64 25#usize) (core.convert.FromSame base.Error) residual) ⦃ _ => True ⦄ := by
    unfold IV_LANE
    refine spec_bind (iv_word_ok tag d len) fun r _ => ?_
    cases r
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step*
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  unfold iv
  split
  · exact (spec_ok _).2 trivial
  split
  · exact (spec_ok _).2 trivial
  exact key _

theorem new_m_spec (len : Usize) (dom tag : U64) :
    Hasher.new 4#usize len dom tag ⦃ r => ∀ x, r = .Ok x → x.n.val < 16 ⦄ := by
  unfold Hasher.new
  refine spec_bind (iv_ok tag dom len) fun r _ => ?_
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

@[step] theorem absorb_spec (s : Array U64 25#usize) (a : Usize) (b : Slice U8) (h : a.val < 136) :
    shake.absorb_bytes s a b ⦃ (_, a') => a'.val < 136 ⦄ := by
  unfold shake.absorb_bytes shake.absorb_bytes_loop
  refine loop.spec_decr_nat (fun x => b.length - x.2.2.val) (fun x => x.2.1.val < 136) _ _ _ ?_ h
  rintro ⟨s, a, i⟩ h
  replace h : a.val < 136 := h
  unfold shake.absorb_bytes_loop.body shake.RATE
  dsimp only
  split
  swap
  · simpa using h
  rename_i hi
  step as ⟨m, hm⟩
  refine spec_bind (Pₘ := fun x => x.2.1.val ≤ 136 ∧ i.val < x.2.2.val) ?_ ?_
  · step*
  · rintro ⟨s1, a1, i1⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    step* <;> constructor <;> scalar_tac

@[step] theorem squeeze_spec (s : Array U64 25#usize) (a : Usize) (out : Slice U64) (h : a.val < 136) :
    shake.squeeze s a out ⦃ r => r.length = out.length ⦄ := by
  unfold shake.squeeze shake.RATE
  step*
  unfold shake.squeeze_loop
  refine loop.spec_decr_nat (fun x => out.length - x.2.2.val) (fun x => x.2.1.length = out.length) _ _ _ ?_ rfl
  rintro ⟨s, o, i⟩ h
  replace h : o.length = out.length := h
  unfold shake.squeeze_loop.body shake.RATE
  dsimp only
  split
  swap
  · simpa using h
  step as ⟨j, hj⟩
  step as ⟨n, hn⟩
  have n1 : n.val = min j.val 17 := by simp [hn]
  step as ⟨k, hk⟩
  step as ⟨t, back, h1, h2, h3⟩
  step as ⟨u, hu, hu'⟩
  have : t.length = u.length := by scalar_tac
  step as ⟨v, hv⟩
  step as ⟨l, hl⟩
  have : (back v).length = out.length := by rw [h3, ← h]; simp
  split
  · step as ⟨z⟩
    exact ⟨this, by scalar_tac⟩
  · exact (spec_ok _).2 ⟨this, by scalar_tac⟩

end Refine.Aggregate.Load.Shake

namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Load.Shake

@[step] theorem hash_spec (m : Slice U64) (dom tag : U64) :
    inner_hash.hash 4#usize m dom tag ⦃ _ => True ⦄ := by
  unfold inner_hash.hash hash_words
  refine spec_bind (new_m_spec _ dom tag) fun r hr => ?_
  rcases r with x | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (feed_spec x m (hr x rfl)) ?_
  rintro ⟨r, y⟩ hy
  rcases r with u | e
  · exact spec_bind (Pₘ := fun c => c = .Continue u) ((spec_ok _).2 rfl) fun c hc => hc ▸ finish_spec y hy
  · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

@[step] theorem shake256_of_spec (input : Slice U8) (out : Slice U64) :
    shake.shake256_of input out ⦃ r => r.length = out.length ⦄ := by
  unfold shake.shake256_of
  refine spec_bind (absorb_spec _ _ input (by simp)) ?_
  rintro ⟨s, a⟩ ha
  exact squeeze_spec s a out ha

end Refine.Aggregate.Load
