import Refine.Stateless.Proof.RoundsWipe
import Refine.Stateless.Statement.Calls
import Refine.Stateless.Proof.StartBase
import Refine.Stateless.Proof.Code
import Refine.Stateless.Proof.LinkRead
import Refine.Nunatak.Proof.Tags
/-! # Small calls of the rounds return -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (H IsTag RustTag vec_read vec_write zeros clone64)

abbrev Res (α : Type) := core.result.Result α Abort
abbrev Buf := alloc.vec.Vec U8
/-- The operator ? on a value and on an abort. -/
theorem tried {α β : Type} {r : Res α} {P : β → Prop}
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result β}
    (hok : ∀ v, r = .Ok v → f (.Continue v) ⦃ P ⦄) (herr : ∀ a, r = .Err a → f (.Break (.Err a)) ⦃ P ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ P ⦄ := by
  cases r with
  | Ok v => simpa [core.result.Result.Insts.CoreOpsTry.branch] using hok v rfl
  | Err a => simpa [core.result.Result.Insts.CoreOpsTry.branch] using herr a rfl
theorem passes {U : Type} (a : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual U (core.convert.FromSame Abort)
      (.Err a : core.result.Result core.convert.Infallible Abort) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem Words64.max (h : Words64) : 2 ^ 62 ≤ Usize.max := by
  have := Usize.bounds_eq
  unfold Words64 at h
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits, h]
  norm_num
theorem to_vec8 (s : Slice U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
  unfold alloc.slice.Slice.to_vec
  rw [e]
  simp
theorem at_ret {T : Type} {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i ⦃ x => x ∈ a.val ⦄ := by
  have : a.val.length = N.val := a.property
  step as ⟨x, e⟩
  exact e ▸ List.getElem_mem _
theorem at_bang {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ := by
  have : a.val.length = N.val := a.property
  step as ⟨x, e⟩
  rw [e, getElem!_pos]
theorem read_ret (x : Slice U8) (a n : Usize) : link.read x a n ⦃ r a' =>
    ∀ s, r = .Ok s → s.val.length = n.val ∧ a.val + n.val ≤ x.val.length ⦄ := by
  refine spec_mono (read_spec x a n) ?_
  rintro ⟨r, a'⟩ h s rfl
  simp only [uncurry'_pair] at h
  split at h
  · obtain ⟨s', e, hs, -⟩ := h
    obtain rfl : s = s' := by injection e
    exact ⟨by rw [hs]; simp; omega, by assumption⟩
  · exact absurd h.1 (by simp)

theorem words_bytes_ret (w : Slice U64) (out : Buf) (h : out.val.length + 8 * w.val.length < 2 ^ 31) :
    link.words_bytes w out ⦃ r => r.val.length = out.val.length + 8 * w.val.length ⦄ := by
  have := usize_big
  unfold link.words_bytes link.words_bytes_loop
  refine index_loop _ (fun i (v : Buf) => v.val.length = out.val.length + 8 * i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi en hv
    have hi : i.val < w.val.length := by simpa using hi
    simp only [link.words_bytes_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨y, ey⟩
    step with extend_spec v (core.num.U64.to_le_bytes y).to_slice (by simp; omega) as ⟨v', ev⟩
    exact ⟨_, rfl, by rw [ev]; simp; omega⟩
  · intro it it' v en hv
    simp only [link.words_bytes_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
theorem words_from_ret (x : Slice U8) (n : Usize) (h : 8 * n.val ≤ x.val.length) :
    link.words_from x n ⦃ r => r.val.length = n.val ⦄ := by
  have := x.property
  unfold link.words_from link.words_from_loop
  step with zeros _ clone64 as ⟨o, eo⟩
  refine index_loop _ (fun _ (v : alloc.vec.Vec U64) => v.val.length = n.val) _ _ _ _ (by simp) (by simp [eo]) ?_ ?_
  · intro i it it' v hi en hv
    simp only [link.words_from_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, lift, Array.to_slice_mut]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    step as ⟨s, es, ls⟩
    step as ⟨s', es'⟩
    step with vec_write v i (by omega) as ⟨y, back, _, eb'⟩
    exact ⟨_, rfl, by rw [eb']; simpa using hv⟩
  · intro it it' v en hv
    simp only [link.words_from_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem read_words_ret (x : Slice U8) (a n : Usize) (h : 8 * n.val ≤ Usize.max) : link.read_words x a n ⦃ r _ =>
    ∀ v, r = .Ok v → v.val.length = n.val ∧ 8 * n.val ≤ x.val.length ⦄ := by
  unfold link.read_words
  step as ⟨m, em⟩
  step with read_ret as ⟨r, a', hr⟩
  refine tried (fun s es => ?_) fun e _ => by simp [passes]
  obtain ⟨l, b⟩ := hr s es
  step with words_from_ret s n (by omega) as ⟨v, ev⟩
  rintro _ ⟨⟩
  exact ⟨ev, by omega⟩
theorem words_of_ret (x : Slice U8) : party.words_of x ⦃ r => ∀ v, r = .Ok v → 8 * v.val.length ≤ x.val.length ⦄ := by
  have := x.property
  unfold party.words_of
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok]
  split
  · step as ⟨n, en⟩
    step with read_words_ret x 0#usize n (by rw [en]; simp; omega) as ⟨r, a, hr⟩
    intro v ev
    obtain ⟨l, b⟩ := hr v ev
    omega
  · exact (spec_ok _).2 (by simp)
theorem read_key_ret (x : Slice U8) (a : Usize) : link.read_key x a ⦃ _ => True ⦄ := by
  unfold link.read_key
  simp only [lift, Array.to_slice_mut, bind_tc_ok, Std.uncurry_apply_pair]
  step with read_ret as ⟨r, a', hr⟩
  refine tried (fun s es => ?_) fun e _ => by simp [passes]
  obtain ⟨l, b⟩ := hr s es
  step
theorem read_view_ret (x : Slice U8) (a : Usize) : link.read_view x a ⦃ _ => True ⦄ := by
  unfold link.read_view
  simp only [lift, Array.to_slice_mut, bind_tc_ok, Std.uncurry_apply_pair]
  step with read_ret as ⟨r, a', hr⟩
  refine tried (fun s es => ?_) fun e _ => by simp [passes]
  obtain ⟨l, b⟩ := hr s es
  step
theorem read_tag_ret (x : Slice U8) (a : Usize) : party.read_tag x a ⦃ r _ => ∀ t, r = .Ok t → ∃ τ, IsTag t τ ⦄ := by
  unfold party.read_tag
  refine spec_bind (Pₘ := fun n => n.val = 27) (by
    unfold nunatak.tags.TAG_BYTES nunatak.params.TAG_ROWS; step; scalar_tac) fun n en => ?_
  step with read_ret as ⟨r, a', hr⟩
  refine tried (fun s es => ?_) fun e _ => by simp [passes]
  obtain ⟨l, b⟩ := hr s es
  step with Nunatak.decode_spec s 0#usize (by simp; omega) as ⟨o, ho⟩
  cases o with
  | none => simp [core.option.Option.ok_or]
  | some t =>
    simp only [core.option.Option.ok_or, bind_tc_ok]
    refine (spec_ok _).2 ?_
    rintro _ ⟨⟩
    split at ho
    · rename_i e _; cases e; exact ⟨_, ho⟩
    · rename_i e _; cases e
    · exact ho.elim
theorem read_tag_into_ret (x : Slice U8) (a : Usize) (v : alloc.vec.Vec RustTag) (h : v.val.length < 2 ^ 31) :
    party.read_tag_into x a v ⦃ r _ v' => match r with
      | .Ok _ => ∃ t τ, v'.val = v.val ++ [t] ∧ IsTag t τ
      | .Err _ => v' = v ⦄ := by
  have := usize_big
  unfold party.read_tag_into
  step with read_tag_ret as ⟨r, p', hr⟩
  refine tried (fun t et => ?_) fun e _ => by simp [passes]
  step as ⟨v', ev⟩
  obtain ⟨τ, h⟩ := hr t et
  exact ⟨t, τ, ev, h⟩
theorem read_tags_ret (x : Slice U8) (a n : Usize) (h : n.val < 2 ^ 31) : party.read_tags x a n ⦃ r _ =>
    ∀ v, r = .Ok v → v.val.length = n.val ∧ ∀ t ∈ v.val, ∃ τ, IsTag t τ ⦄ := by
  have := usize_big
  unfold party.read_tags party.read_tags_loop
  refine spec_bind (index_loop _ (fun i (y : Usize × alloc.vec.Vec RustTag × Bool × Abort) => y.2.1.val.length ≤ i ∧
    (y.2.2.1 = true → y.2.1.val.length = i) ∧ ∀ t ∈ y.2.1.val, ∃ τ, IsTag t τ) (fun y => (y.2.2.1 = true →
      y.2.1.val.length = n.val) ∧ ∀ t ∈ y.2.1.val, ∃ τ, IsTag t τ) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨p, v, b, w⟩ hi en ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [party.read_tags_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i c
      step with read_tag_into_ret x p v (by omega) as ⟨r, p', v', hr⟩
      cases r with
      | Ok u =>
        obtain ⟨t, τ, ev, ht⟩ := hr
        refine (spec_ok _).2 ⟨_, rfl, by simp [ev]; omega, fun _ => by simp [ev, h2 c], fun y hy => ?_⟩
        rw [ev, List.mem_append, List.mem_singleton] at hy
        exact hy.elim (h3 y) fun e => e ▸ ⟨τ, ht⟩
      | Err e =>
        obtain rfl : v' = v := hr
        exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by simp, h3⟩
    · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by simp, h3⟩
  · rintro it it' ⟨p, v, b, w⟩ en ⟨h1, h2, h3⟩
    simp only [party.read_tags_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩
  rintro ⟨p, v, b, w⟩ ⟨h1, h2⟩
  simp only [Std.uncurry_apply_pair]
  split
  · rename_i c
    exact (spec_ok _).2 (by rintro _ ⟨⟩; exact ⟨h1 c, h2⟩)
  · rw [Round.wipe_vec]; exact (spec_ok _).2 (by simp)

theorem plane_bytes_ret (w : alloc.vec.Vec U64) (m : Usize) (h : 8 * w.val.length < 2 ^ 31) (hm : m.val ≤ 32) :
    party.plane_bytes w m ⦃ r => r.val.length = 8 * w.val.length ⦄ := by
  have := usize_big
  unfold party.plane_bytes
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
  refine spec_bind (words_bytes_ret _ _ (by simpa [alloc.vec.Vec.with_capacity] using h)) fun y ly => ?_
  rw [Round.wipe_vec]; exact (spec_ok _).2 (by simpa [alloc.vec.Vec.with_capacity] using ly)
theorem length_of {x : List U8} {y : Bytes} (h : bytes x = y) : x.length = y.length := by rw [← h, bytes_length]
theorem number_len (out : Buf) (x : U32) (h : out.val.length + 4 ≤ Usize.max) :
    code.number out x ⦃ r => r.val.length = out.val.length + 4 ⦄ :=
  spec_mono (code_number_spec out x h) fun _ e => by simpa using length_of e
theorem fixed_len (out : Buf) (d : Slice U8) (h : out.val.length + d.val.length ≤ Usize.max) :
    code.fixed out d ⦃ r => r.val.length = out.val.length + d.val.length ⦄ :=
  spec_mono (code_fixed_spec out d h) fun _ e => by simpa using length_of e
theorem string_len (out : Buf) (d : Slice U8) (h : out.val.length + 8 + d.val.length ≤ Usize.max) :
    code.string out d ⦃ r => r.val.length = out.val.length + 8 + d.val.length ⦄ :=
  spec_mono (code_string_spec out d h) fun _ e => by have := length_of e; simp at this; omega

variable [nunatak_stateless.Ext] {O : Oracles}
theorem coins_used_ret (R : Runs O) (kd : Std.Array U8 64#usize) (c : Slice U8) (h : c.val.length < 2 ^ 30) :
    party.coins_used kd c ⦃ _ => True ⦄ := by
  have := usize_big
  unfold party.coins_used
  simp only [lift, bind_tc_ok]
  refine spec_bind (fixed_len _ _ (by simp at *; omega)) fun a la => ?_
  refine spec_bind (string_len _ _ (by simp at *; omega)) fun b lb => ?_
  exact R.view _ _ (by simp [Brief]) (by simp [Brief] at *; omega)
theorem verdict_hash_ret (R : Runs O) (kd pv : Std.Array U8 64#usize) (c : Slice U8) (h : c.val.length < 2 ^ 30) :
    party.verdict_hash kd pv c ⦃ _ => True ⦄ := by
  have := usize_big
  unfold party.verdict_hash
  simp only [lift, bind_tc_ok]
  refine spec_bind (fixed_len _ _ (by simp at *; omega)) fun a la => ?_
  refine spec_bind (fixed_len _ _ (by simp at *; omega)) fun b lb => ?_
  refine spec_bind (string_len _ _ (by simp at *; omega)) fun d ld => ?_
  exact R.view _ _ (by simp [Brief]) (by simp [Brief] at *; omega)
theorem dealer_view_ret (R : Runs O) (v : Std.Array U8 64#usize) : party.dealer_prover_view v ⦃ _ => True ⦄ := by
  have := usize_big
  unfold party.dealer_prover_view
  simp only [lift, bind_tc_ok]
  refine spec_bind (number_len _ _ (by simp at *; omega)) fun a la => ?_
  refine spec_bind (fixed_len _ _ (by simp at *; omega)) fun b lb => ?_
  exact R.view _ _ (by simp [Brief]) (by simp [Brief] at *; omega)
theorem evaluator_view_ret (R : Runs O) (i : U32) (v : Std.Array U8 64#usize) (s : Std.Array U8 32#usize) (c : Slice U8)
    (h : c.val.length < 2 ^ 30) : party.evaluator_prover_view i v s c ⦃ _ => True ⦄ := by
  have := usize_big
  unfold party.evaluator_prover_view
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
  refine spec_bind (number_len _ _ (by simp [alloc.vec.Vec.with_capacity] at *; omega)) fun a la => ?_
  simp only [alloc.vec.Vec.with_capacity] at la
  refine spec_bind (fixed_len _ _ (by simp at *; omega)) fun b lb => ?_
  refine spec_bind (fixed_len _ _ (by simp at *; omega)) fun d ld => ?_
  refine spec_bind (string_len _ _ (by simp at *; omega)) fun f lf => ?_
  refine spec_bind (R.view _ _ (by simp [Brief]) (by simp [Brief] at *; omega)) fun _ _ => ?_
  rw [Round.wipe_vec]; exact (spec_ok _).2 trivial
theorem answers_ret (W : Words64) (R : Runs O) (kd : Std.Array U8 64#usize) (c : Slice U8) (h : c.val.length < 2 ^ 40) :
    link.answers kd c ⦃ _ => True ⦄ := by
  have := Words64.max W
  unfold link.answers
  simp only [lift, bind_tc_ok]
  refine spec_bind (fixed_len _ _ (by simp at *; omega)) fun a la => ?_
  refine spec_bind (string_len _ _ (by simp at *; omega)) fun b lb => ?_
  exact R.view _ _ (by simp [Brief]) (by simp [Brief] at *; omega)
theorem stop_notice_ret (W : Words64) (R : Runs O) (x : party.Party) (rq : Slice U8) (a : Abort) (h : rq.val.length < 2 ^ 40) :
    party.Party.stop_notice x rq a ⦃ _ => True ⦄ := by
  have := Words64.max W
  unfold party.Party.stop_notice party.Party.stop_notice_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (fixed_len _ _ (by simp at *; omega)) fun b lb => ?_
  refine spec_bind (string_len _ _ (by simp at *; omega)) fun c lc => ?_
  refine spec_bind (R.view _ _ (by simp [Brief]) (by simp [Brief] at *; omega)) fun d _ => ?_
  refine spec_bind (fixed_len _ _ (by simp at *; omega)) fun f lf => ?_
  refine spec_bind (number_len _ _ (by simp at *; omega)) fun g lg => ?_
  refine spec_bind (number_len _ _ (by simp at *; omega)) fun n ln => ?_
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' o hi en _
    have hi : i.val < 4 := by simpa [params.PARTIES] using hi
    simp only [party.Party.stop_notice_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, lift]
    split
    · step
      split
      · exact (spec_ok _).2 ⟨_, rfl⟩
      step
      refine spec_bind (R.mac _ _ _ (by simp [Brief]) (by simp [Brief] at *; omega)) fun m _ => ?_
      step
      exact ⟨_, rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  · intro it it' o en _
    simp only [party.Party.stop_notice_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩

end Refine.Stateless.Total
