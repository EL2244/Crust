import Rust.Proof.Code.Codec
import Rust.Proof.Code.Hash
import Rust.Proof.Code.Params
import Rust.Proof.Code.Rows
import Rust.Proof.Code.Schedule
import Rust.Proof.Code.Tail
import Rust.Proof.Code.Tiles
import Rust.Proof.Code.Sha3
import Rust.Proof.Code.Support
import Rust.Proof.Math.AtProduct
import Rust.Proof.Math.Tail
import Rust.Proof.Math.Params

/-! The functions of frodo::product meet their Verus contracts. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

theorem usize_max : 4294967295 ≤ Usize.max := by scalar_tac

/-- Arithmetic on lengths. -/
macro "so" : tactic => `(tactic| first
  | omega
  | (have := usize_max
     simp only [len_by8, len_by64, Slice.length, Slice.len_val, UScalar.ofNatCore_val_eq] at *; omega)
  | (simp only [Array.length, List.Vector.length_val, UScalar.ofNatCore_val_eq, Array.length_eq, len_by8, len_by64] at *; omega))

macro "sd" : tactic => `(tactic| all_goals (try first | assumption | rwa [len_by8] | so))

theorem set_shape (set : ParamSet) : valid_n (params set).n ∧ (rate set = 136 ∨ rate set = 168) ∧
    (params set).n ≤ 1344 ∧ (params set).n % 8 = 0 := by
  obtain ⟨l, g, e⟩ := set
  cases l <;> simp [params, column, rate, valid_n]

theorem iter_p_zero (s : Seq u64) : iter_p s 0 = s := by rw [iter_p]; rfl

theorem entries_aes {set : fastfrodo.frodo.params.ParamSet} {g : fastfrodo.frodo.product.Generator} (h : set.prg = .Aes)
    (w : Generator.wf g (vParamSet set)) : entries (vParamSet set) (by8 g.seed.val) = aes_matrix (by8 g.schedule.val) := by
  simp only [Generator.wf, vParamSet, h, vPrg, entries, if_true] at *; rw [w]

theorem entries_shake {set : fastfrodo.frodo.params.ParamSet} (seed : Seq u8) (h : set.prg = .Shake) :
    entries (vParamSet set) seed = shake_matrix seed (params (vParamSet set)).n := by
  simp only [vParamSet, h, vPrg, entries]

@[step] theorem frodo.product.Generator.new_spec (set : fastfrodo.frodo.params.ParamSet) (seed_a : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 seed_a.val) = 16) :
    fastfrodo.frodo.product.Generator.new set seed_a ⦃ r =>
      (by8 r.seed.val) = (by8 seed_a.val) ∧
      Generator.wf r (vParamSet set) ⦄ := by
  unfold fastfrodo.frodo.product.Generator.new
  obtain ⟨l, g, e⟩ := set
  step*
  sd
  all_goals
    have e : (to_slice_mut_back s1).val = seed_a.val := by
      rw [to_slice_mut_back_post, s1_post, Array.from_slice_val _ _ (by so)]
    refine ⟨by rw [e], ?_⟩
    simp only [Generator.wf, vParamSet, vPrg, reduceCtorEq, if_true, if_false]
  · assumption
  · rw [Array.repeat_val, by8_replicate]; rfl

@[step] theorem frodo.product.scratch_len_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.product.scratch_len form set ⦃ r =>
      r.val = product_spec_scratch_len form (vParamSet set) ∧
      r.val ≤ 131072 ⦄ := by
  unfold fastfrodo.frodo.product.scratch_len
  have hf := set_shape (vParamSet set)
  step
  rcases h : set.prg <;> rcases form <;> simp only [product_spec_scratch_len, vParamSet, h, vPrg] at * <;> step*
  sd
  all_goals simp_all

@[step] theorem frodo.product.add_sa_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet) (e : Aeneas.Std.Slice Std.U8) (product : Aeneas.Std.Slice Std.U8) (seed : Seq u8) (s : Seq u8)
    (h1 : Seq.len (by8 e.val) = 16 * (params (vParamSet set)).n)
    (h2 : Seq.len (by8 product.val) = 16 * (params (vParamSet set)).n)
    (h3 : is_sa (decide (tiled form)) (params (vParamSet set)).n (entries (vParamSet set) seed) s (by8 product.val)) :
    fastfrodo.frodo.product.add_sa form set e product ⦃ e' =>
      Seq.len (by8 e'.val) = Seq.len (by8 e.val) ∧
      adds_sa (params (vParamSet set)).n (entries (vParamSet set) seed) s (by8 e.val) (by8 e'.val) ⦄ := by
  unfold fastfrodo.frodo.product.add_sa
  have hf := set_shape (vParamSet set)
  rcases form with _ | _ <;> simp only [tiled, isArm, decide_true, Bool.false_eq_true, decide_false] at * 
  · step as ⟨x, x0, x_post1⟩
    sd
    refine ⟨by assumption, lemma_added_sa _ _ _ _ _ _ _ h3 fun k j h => ?_⟩
    have := sums_lemma_index k j 8 _ ⟨h.1, h.2.1⟩ h.2.2
    simp only [place, Bool.false_eq_true, if_false]
    exact x_post1 _ this.1 (by so)
  · step
    step as ⟨x, x0, x_post1⟩
    all_goals rw [i_post] at *
    sd
    exact ⟨by assumption, lemma_added_sa _ _ _ _ _ _ _ h3 fun k j h => x_post1 k j h.1 h.2.1 h.2.2.1 h.2.2.2⟩

theorem most_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet) :
    (match form with
      | .X86 _ _ _ _ b1 => do
        let i1 ← if b1 then fastfrodo.frodo.params.ParamSet.riding_blocks set else ok 0#usize
        ok (form, i1)
      | .Arm _ _ => ok (form, 0#usize) : Result (fastfrodo.kernels.frodo.Form × Usize)) ⦃ f most =>
      f = form ∧ most.val ≤ riding_blocks (params (vParamSet set)).n ⦄ := by
  rcases form with ⟨_, _, _, _, b⟩ | _
  · cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> step*
  · simp

theorem min_spec (a b : Usize) : (if a < b then ok a else ok b : Result Usize) ⦃ r => r.val ≤ a.val ∧ r.val ≤ b.val ⦄ := by
  split <;> simp <;> scalar_tac

theorem whole_len {x y : List U8} {s : Seq u64} {k : Nat} (h : by8 x = state_bytes s (Seq.len (by8 y))) (hk : y.length = k) :
    x.length = k := by
  have := congrArg Seq.len h
  simpa [state_bytes, Seq.len_new, hk] using this

theorem whole_lanes {x y z w : List U8} {s : List U64} {b : Aeneas.Std.Array U64 25#usize}
    (h : by8 x = state_bytes (by64 s) (Seq.len (by8 y))) (hs : s = b.val) (hy : y.length = 200) (hw : w = x ++ z) :
    lanes (by8 w) = by64 b.val := by
  have l := whole_len h hy
  refine lemma_lanes_of_bytes _ _ (by simp) (by rw [len_by8, hw, List.length_append]; omega) ?_
  have : by8 (w.take 200) = Seq.take (by8 w) (200 : Nat) := by8_take _ (by rw [hw, List.length_append]; omega)
  rw [len_by8, hy, hs] at h
  rw [← h]; refine this.symm.trans ?_; rw [hw, List.take_left' l]

theorem whole_stream {r : Nat} {x y x' y' w : List U8} {b b' : Seq u64} {k : Nat} (hr : r = 136 ∨ r = 168)
    (h1 : mod (x.length : Int) r = 0) (h2 : mod (y.length : Int) r = 0)
    (h3 : by8 x' = squeezed b r (Seq.len (by8 x))) (h4 : b' = iter_p b (asNat (div (Seq.len (by8 x) : Int) r)))
    (h5 : by8 y' = squeezed b' r y.length) (h6 : w = x' ++ y') (h7 : x.length + y.length = k) :
    by8 w = squeezed b r k ∧ (k = 0 → b' = b) := by
  rw [len_by8] at h3 h4
  refine ⟨by rw [h6, by8_append, h3, h5, h4, (lemma_squeezed_append b r _ _ hr h1 h2).1, h7], fun h => ?_⟩
  have : x.length = 0 := by omega
  rw [h4, this, div_ne (by omega)]; simp [asNat, iter_p_zero]

@[step] theorem frodo.product.whole_spec (engine : fastfrodo.frodo.hash.Engine) (form : fastfrodo.kernels.frodo.Runs fastfrodo.kernels.frodo.AesForm) (left_ : Bool) (set : fastfrodo.frodo.params.ParamSet) (out : Aeneas.Std.Slice Std.U8) (s : Aeneas.Std.Slice Std.U8) (rk : Aeneas.Std.Array Std.U8 176#usize) (scratch : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Array Std.U64 25#usize) (stream : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (hc2 : Chosen.aes form)
    (h1 : Seq.len (by8 out.val) = 16 * (params (vParamSet set)).n)
    (h2 : Seq.len (by8 s.val) = 16 * (params (vParamSet set)).n)
    (h3 : Seq.len (by8 scratch.val) = 30976 + 16 * (params (vParamSet set)).n)
    (h4 : mod (Seq.len (by8 stream.val) : Int) (rate (vParamSet set) : Int) = 0)
    (h5 : Seq.len (by8 stream.val) ≤ 65536) :
    fastfrodo.frodo.product.whole engine form left_ set out s rk scratch b stream ⦃ out' scratch' b' stream' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      Seq.len (by8 scratch'.val) = Seq.len (by8 scratch.val) ∧
      (left_ = true → is_sa false (params (vParamSet set)).n (aes_matrix (by8 rk.val)) (by8 s.val) (by8 out'.val)) ∧
      (¬(left_ = true) → is_as (params (vParamSet set)).n (aes_matrix (by8 rk.val)) 0 (params (vParamSet set)).n (by8 s.val) (by8 out'.val)) ∧
      Seq.len (by8 stream'.val) = Seq.len (by8 stream.val) ∧
      (by8 stream'.val) = squeezed (by64 b.val) (rate (vParamSet set)) (Seq.len (by8 stream.val)) ∧
      (Seq.len (by8 stream.val) = 0 → (by64 b'.val) = (by64 b.val)) ⦄ := by
  unfold fastfrodo.frodo.product.whole
  obtain ⟨fm, perm⟩ := engine
  have hf := set_shape (vParamSet set)
  step; step
  rw [← rate_post] at hf h4 ⊢
  rw [← n_post] at hf h1 h2 h3 ⊢
  have n_post' := n_post.symm
  clear rate_post n_post
  step
  sd
  simp only [len_by8] at h1 h2 h3 h4 h5
  step with most_spec as ⟨f, most, hf1, hm⟩
  subst hf1
  rw [n_post'] at hm
  clear n_post'
  step with min_spec as ⟨blocks, m1, m2⟩
  have e1 : (all.val : Int) * rate.val = stream.val.length := by
    have : (stream.len.val : Int) = stream.val.length := by simp
    rw [all_post1, this, h4]; simp
  obtain ⟨k1, k2, k3, k4⟩ := lemma_split_blocks _ all.val blocks.val rate.val (by omega) e1 (by omega)
  step
  have k5 : ((i1.val * rate.val : Nat) : Int) = ((all.val : Int) - blocks.val) * rate.val := by
    push_cast; congr 1; omega
  step
  sd
  rw [← i2_post] at k5
  rw [← k5] at k1 k2 k3
  step
  sd
  have l1 : before.val.length = i2.val := before_post
  have l2 : (inside.val.length : Int) = blocks.val * rate.val := by so
  clear k5 e1 all_post all_post1 i2_post i1_post
  have k6 : mod (Seq.len (by8 before.val) : Int) rate.val = 0 := by rw [len_by8, l1]; exact k3
  step
  sd
  have k8 : i2.val ≤ stream.val.length := by omega
  clear k6 k1 k2
  have k7 : (200#usize).val ≤ scratch.length := by so
  have H := PLift.up (And.intro k3 (And.intro k4 (And.intro l2 (And.intro b1_post1 b1_post2))))
  clear k3 k4 l2 b1_post1 b1_post2
  step
  step
  have l3 : s2.val.length = 25 := by simp [s2_post]
  have l4 : s2.val = b1.val := by simp [s2_post]
  have c1 : Seq.len (by8 state.val) % 8 = 0 := by so
  have c2 : (Seq.len (by8 state.val) : Int) ≤ 8 * (Seq.len (by64 s2.val) : Int) := by so
  clear s2_post
  step with sha3.store_lanes_spec s2 state c1 c2
  obtain ⟨v1, v2⟩ := state_post4 state1 s1 (whole_len state1_post (by so)) state_post1
  have hl := whole_lanes (b := b1) state1_post l4 (by so) v1
  have v3 : (split_at_mut_back1 (state1, s1)).val.length = scratch.val.length := v2
  clear v2
  split
  · step with Contracts.aes_sa form out s rk inside (split_at_mut_back1 (state1, s1)) n blocks rate hc2 (by
      simp only [aes_sa.requires, usz_toNat, len_by8]
      exact ⟨hf.1, by so, by so, by so, hf.2.1, by so, H.down.2.2.1⟩)
    obtain ⟨k3, k4, l2, b1_post1, b1_post2⟩ := H
    simp only [aes_sa.ensures, usz_toNat, len_by8, hl] at out1_post
    obtain ⟨o1, o2, o3, o4, o5⟩ := out1_post
    obtain ⟨u1, u2⟩ := before_post4 before1 inside1 (by so) (by so)
    obtain ⟨y1, y2⟩ := whole_stream hf.2.1 (l1 ▸ k3) (l2 ▸ k4) b1_post1 b1_post2 o5 u1 (show _ = stream.val.length by so)
    exact ⟨by so, by so, fun _ => o3, fun h => absurd ‹_› h, by so, by rw [len_by8]; exact y1, by rw [len_by8]; exact y2⟩
  · step with Contracts.aes_as form out s rk inside (split_at_mut_back1 (state1, s1)) n blocks rate hc2 (by
      simp only [aes_as.requires, usz_toNat, len_by8]
      exact ⟨hf.1, by so, by so, by so, hf.2.1, by so, H.down.2.2.1⟩)
    obtain ⟨k3, k4, l2, b1_post1, b1_post2⟩ := H
    simp only [aes_as.ensures, usz_toNat, len_by8, hl] at out1_post
    obtain ⟨o1, o2, o3, o4, o5⟩ := out1_post
    obtain ⟨u1, u2⟩ := before_post4 before1 inside1 (by so) (by so)
    obtain ⟨y1, y2⟩ := whole_stream hf.2.1 (l1 ▸ k3) (l2 ▸ k4) b1_post1 b1_post2 o5 u1 (show _ = stream.val.length by so)
    exact ⟨by so, by so, fun h => absurd h ‹_›, fun _ => o3, by so, by rw [len_by8]; exact y1, by rw [len_by8]; exact y2⟩

@[step] theorem frodo.product.prepare_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet) (scratch : Aeneas.Std.Slice Std.U8) (s : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form)
    (h1 : Seq.len (by8 s.val) = 16 * (params (vParamSet set)).n)
    (h2 : all_small (by8 s.val))
    (h3 : Seq.len (by8 scratch.val) = product_spec_scratch_len form (vParamSet set)) :
    fastfrodo.frodo.product.prepare form set scratch s ⦃ scratch' =>
      Seq.len (by8 scratch'.val) = Seq.len (by8 scratch.val) ∧
      ready form (by8 scratch'.val) (by8 s.val) (params (vParamSet set)).n ⦄ := by
  unfold fastfrodo.frodo.product.prepare
  have hf := set_shape (vParamSet set)
  rcases form with _ | ⟨l, q⟩
  · simp [ready]
  have hc : Chosen.layout l := ⟨q, hc1.symm⟩
  have : 32 * (params (vParamSet set)).n + 256 ≤ scratch.val.length := by
    rw [← len_by8, h3]; simp only [product_spec_scratch_len]
    cases (vParamSet set).prg <;> simp only [rows_spec_scratch_len, spec_lead] <;> omega
  simp only
  step*
  sd
  · simp only [prepare.requires, usz_toNat, i_post]
    exact ⟨hf.1, by so, by so, h2⟩
  · simp only [prepare.ensures, usz_toNat, i_post] at table1_post
    obtain ⟨u1, u2⟩ := table_post4 table1 s1 (by so) table_post1
    refine ⟨by so, ?_⟩
    rw [u1]
    exact table_ready fun l' q' h => by cases h; exact ⟨by so, table1_post.2.1⟩

@[step] theorem frodo.product.mul_sa_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (generator : fastfrodo.frodo.product.Generator) (out : Aeneas.Std.Slice Std.U8) (s : Aeneas.Std.Slice Std.U8) (scratch : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Array Std.U64 25#usize) (stream : Aeneas.Std.Slice Std.U8) (a : Aeneas.Std.Array Std.U64 25#usize) (input : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : Generator.wf generator (vParamSet set))
    (h2 : Seq.len (by8 out.val) = 16 * (params (vParamSet set)).n)
    (h3 : Seq.len (by8 s.val) = 16 * (params (vParamSet set)).n)
    (h4 : all_small (by8 s.val))
    (h5 : Seq.len (by8 scratch.val) = product_spec_scratch_len engine.form (vParamSet set))
    (h6 : mod (Seq.len (by8 stream.val) : Int) (rate (vParamSet set) : Int) = 0)
    (h7 : Seq.len (by8 stream.val) ≤ 65536)
    (h8 : mod (Seq.len (by8 input.val) : Int) (rate (vParamSet set) : Int) = 0)
    (h9 : Seq.len (by8 input.val) ≤ 65536) :
    fastfrodo.frodo.product.mul_sa engine set generator out s scratch b stream a input ⦃ out' scratch' b' stream' a' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      Seq.len (by8 scratch'.val) = Seq.len (by8 scratch.val) ∧
      is_sa (decide (tiled engine.form)) (params (vParamSet set)).n (entries (vParamSet set) (by8 generator.seed.val)) (by8 s.val) (by8 out'.val) ∧
      ready engine.form (by8 scratch'.val) (by8 s.val) (params (vParamSet set)).n ∧
      Seq.len (by8 stream'.val) = Seq.len (by8 stream.val) ∧
      (by8 stream'.val) = squeezed (by64 b.val) (rate (vParamSet set)) (Seq.len (by8 stream.val)) ∧
      (by64 a'.val) = absorb_blocks (by64 a.val) (by8 input.val) (rate (vParamSet set)) ∧
      (Seq.len (by8 stream.val) = 0 ∧ isX86 engine.form = true → (by64 b'.val) = (by64 b.val)) ⦄ := by
  unfold fastfrodo.frodo.product.mul_sa
  have hf := set_shape (vParamSet set)
  obtain ⟨form, perm⟩ := engine
  have hc0 : form = Outside.form := hc1.1
  rcases h : set.prg
  · rw [entries_aes h h1]
    simp only [product_spec_scratch_len, show (vParamSet set).prg = .Aes by simp [vParamSet, h, vPrg]] at h5
    rcases form with ⟨aes, r, sh, sp, ri⟩ | ⟨l, q⟩
    · have hc : Chosen.aes aes := ⟨r, sh, sp, ri, hc0.symm⟩
      simp only
      step*
      sd
      simp_all [tiled, isArm, ready]
    · have hc : Chosen.layout l := ⟨q, hc0.symm⟩
      simp only at h5 ⊢
      step as ⟨x0, x1, x2, x3, x4, y0, y1, y2, y3, y4, y5, y6⟩
      refine ⟨by assumption, by assumption, by simpa [tiled, isArm], ?_, by assumption, by assumption, by assumption, by simp [isX86]⟩
      have := table_ready (f := .Arm l q) (t := x1.val) (w := []) (s := by8 s.val) (n := (params (vParamSet set)).n)
        fun l' q' h => by cases h; exact ⟨by so, by assumption⟩
      simpa using this
  · rw [entries_shake _ h]
    have h5' := h5
    simp only [product_spec_scratch_len, show (vParamSet set).prg = .Shake by simp [vParamSet, h, vPrg]] at h5'
    simp only
    step*
    sd
    all_goals rw [i_post] at *
    all_goals try rw [i1_post] at *
    all_goals try assumption
    refine ⟨by assumption, by so, by assumption, by assumption, by assumption, by assumption, by assumption, fun hz _ => ?_⟩
    rw [b1_post2, hz, div_ne (by omega)]; simp [asNat, iter_p_zero]

@[step] theorem frodo.product.filled_before_tail_spec (form : fastfrodo.kernels.frodo.Form) (done_ : Std.Usize) (len : Std.Usize)  :
    fastfrodo.frodo.product.filled_before_tail form done_ len ⦃ r =>
      (r.val = len.val ∨ r.val = done_.val ∧ isX86 form = true) ⦄ := by
  unfold fastfrodo.frodo.product.filled_before_tail
  rcases form with ⟨_, _, _, _ | _, _⟩ | _ <;> simp [isX86]

theorem window_mod {r len d e k : Nat} (hr : r = 136 ∨ r = 168) (hd : d ≤ len) (h : mod ((len : Int) - d) r = 0)
    (he : e = len ∨ e = d) (hk : k = e - d) : mod (k : Int) r = 0 := by
  rcases he with rfl | rfl
  · rw [← h]; congr 1; omega
  · rw [hk, mod_ne (by omega)]; simp

/-- What the part of `rest` from `d` to `e` holds after it was squeezed into. -/
theorem filled {r d e k : Nat} {rest x w : List U8} {b b' : Seq u64} (hr : r = 136 ∨ r = 168) (hd : d ≤ e) (he : e ≤ rest.length)
    (hk : k = e - d) (h : mod ((rest.length : Int) - d) r = 0) (hl : x.length = k) (hx : by8 x = squeezed b r k)
    (hw : w = rest.take d ++ (x ++ rest.drop (d + k))) (hb : e = rest.length ∨ e = d ∧ b' = b) :
    w.length = rest.length ∧ mod ((w.length : Int) - e) r = 0 ∧
    Seq.add (Seq.take (by8 w) e) (squeezed b' r (asNat ((w.length : Int) - e))) =
      Seq.add (Seq.take (by8 rest) d) (squeezed b r (asNat ((rest.length : Int) - d))) := by
  obtain ⟨w1, w2, -⟩ := window8 (by omega) hl hw
  have := lemma_filled r (by8 rest) (by8 w) d e b b' (by8 x) hr (by rw [len_by8]; omega) (by rwa [len_by8])
    (by rw [hx]; congr 1; rw [asNat_of_nonneg (by omega)]; omega) (by rw [w2]; congr 2; omega)
    (by rw [len_by8]; rcases hb with h | h; exacts [.inl (by omega), .inr ⟨by omega, h.2⟩])
  rw [len_by8] at this
  rw [w1]; exact ⟨rfl, this⟩

theorem split_add (x y : Seq u8) {k : Int} (h : (Seq.len x : Int) = k) :
    Seq.take (Seq.add x y) k = x ∧ Seq.skip (Seq.add x y) k = y := by
  constructor <;> apply Seq.ext <;> grind

theorem len_raw {r d : Nat} {rest : Seq u8} {b : Seq u64} {wide : Int} (hd : d ≤ Seq.len rest) (h : 0 ≤ wide ∧ wide ≤ Seq.len rest) :
    Seq.len (Seq.add (Seq.take rest d) (squeezed b r (asNat ((Seq.len rest : Int) - d)))) = Seq.len rest ∧
    (Seq.len (Seq.take (Seq.add (Seq.take rest d) (squeezed b r (asNat ((Seq.len rest : Int) - d)))) wide) : Int) = wide := by
  have := lemma_squeezed_len b r (asNat ((Seq.len rest : Int) - d))
  grind

@[step] theorem frodo.product.cipher_matrix_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (generator : fastfrodo.frodo.product.Generator) (c1 : Aeneas.Std.Slice Std.U8) (s : Aeneas.Std.Slice Std.U8) (cdf : Aeneas.Std.Array Std.U8 24#usize) (scratch : Aeneas.Std.Slice Std.U8) (product : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Array Std.U64 25#usize) (rest : Aeneas.Std.Slice Std.U8) (done_ : Std.Usize) (a : Aeneas.Std.Array Std.U64 25#usize)
    (hc1 : Engine.chosen engine)
    (h1 : Generator.wf generator (vParamSet set))
    (h2 : Seq.len (by8 c1.val) = packed_len (params (vParamSet set)))
    (h3 : Seq.len (by8 s.val) = 16 * (params (vParamSet set)).n)
    (h4 : all_small (by8 s.val))
    (h5 : is_table (vParamSet set) (by8 cdf.val))
    (h6 : Seq.len (by8 scratch.val) = product_spec_scratch_len engine.form (vParamSet set))
    (h7 : Seq.len (by8 product.val) = 16 * (params (vParamSet set)).n)
    (h8 : 16 * (params (vParamSet set)).n ≤ Seq.len (by8 rest.val) ∧ Seq.len (by8 rest.val) ≤ 65536)
    (h9 : done_.val ≤ Seq.len (by8 rest.val))
    (h10 : mod ((Seq.len (by8 rest.val) : Int) - (done_.val : Int)) (rate (vParamSet set) : Int) = 0)
    (h11 : (by64 a.val) = zero_lanes) :
    fastfrodo.frodo.product.cipher_matrix engine set generator c1 s cdf scratch product b rest done_ a ⦃ r c1' scratch' product' b' rest' a' =>
      Seq.len (by8 c1'.val) = Seq.len (by8 c1.val) ∧
      Seq.len (by8 rest'.val) = Seq.len (by8 rest.val) ∧
      ready engine.form (by8 scratch'.val) (by8 s.val) (params (vParamSet set)).n ∧
      (
      let raw : Seq u8 := Seq.add (Seq.take (by8 rest.val) (done_.val : Int)) (squeezed (by64 b.val) (rate (vParamSet set)) (asNat ((Seq.len (by8 rest.val) : Int) - (done_.val : Int))))
      let wide : Int := 16 * ((params (vParamSet set)).n : Int)
      adds_sa (params (vParamSet set)).n (entries (vParamSet set) (by8 generator.seed.val)) (by8 s.val) (samples_of (by8 cdf.val) (Seq.take raw wide)) (Seq.take (by8 rest'.val) wide) ∧ (by8 c1'.val) = pack (params (vParamSet set)) (mat (params (vParamSet set)) (Seq.take (by8 rest'.val) wide) 8 (params (vParamSet set)).n) 8 (params (vParamSet set)).n ∧ Seq.skip (by8 rest'.val) wide = Seq.skip raw wide) ∧
      r.val ≤ Seq.len (by8 c1'.val) ∧
      mod (r.val : Int) (rate (vParamSet set) : Int) = 0 ∧
      (by64 a'.val) = absorb_blocks zero_lanes (Seq.take (by8 c1'.val) (r.val : Int)) (rate (vParamSet set)) ⦄ := by
  unfold fastfrodo.frodo.product.cipher_matrix
  have hf := set_shape (vParamSet set)
  obtain ⟨z1, z2, -⟩ := lemma_sizes (vParamSet set)
  have hraw := len_raw (r := rate (vParamSet set)) (b := by64 b.val) (wide := 16 * ((params (vParamSet set)).n : Int)) h9 (by omega)
  simp only [len_by8] at h8 h9 h10
  step* 5
  sd
  have hk := window_mod hf.2.1 h9 h10 (e := «end».val) (k := stream1.val.length) (by so) (by so)
  have n1 : none1.val = [] := by rw [none1_post]; rfl
  have n2 : mod (Seq.len (by8 none1.val) : Int) (rate (vParamSet set)) = 0 := by rw [n1, mod_ne (by omega)]; simp
  have n3 : Seq.len (by8 none1.val) ≤ 65536 := by simp [n1]
  step
  sd
  have l2 : stream2.length = i1.val := by so
  have hv := window_val (x := stream2) (by so) s1_post2 s1_post3 s1_post4 stream1_post3 stream1_post4 l2
  have ea : by64 a1.val = zero_lanes := by rw [product1_post6, n1, h11, absorb_blocks]; simp [by8, Seq.len]
  obtain ⟨f1, f2, f3⟩ := filled (b' := by64 b1.val) (e := «end».val) hf.2.1 (by so) (by so) i1_post h10 l2
    (by rw [product1_post5, len_by8]; congr 1) hv (by
      rcases end_post with h | h
      · left; so
      · right; exact ⟨h.1, product1_post7 (by so) h.2⟩)
  clear s1_post4 stream1_post4
  generalize split_at_mut_back (s1, split_at_mut_back1 (stream2, s2)) = rest1 at *
  obtain ⟨form, perm⟩ := engine
  rcases form with _ | _
  · simp only [tiled, isArm, Bool.false_eq_true, decide_false] at product1_post2 ⊢
    step
    sd
    simp only [len_by8, f3] at *
    have := lemma_packed_all _ _ _ 0 8 _ (by simp) rfl (by rw [len_by8, ← z1]; so) r_post4
    refine ⟨by so, by so, by assumption, lemma_sums_sa _ _ _ _ _ _ product1_post2 r_post3, ?_, r_post5,
      by assumption, by assumption, by assumption⟩
    rw [← this]; apply Seq.ext <;> grind
  · have g1 : «end».val = rest.val.length := by
      rcases end_post with h | h
      · so
      · simp [isX86] at h
    have g2 : by8 rest1.val = _ := Eq.trans (by rw [g1, f1]; apply Seq.ext <;> grind [lemma_squeezed_len]) f3
    simp only
    step* 2
    sd
    have e3 : by8 e.val = Seq.take (by8 rest1.val) (16 * ((params (vParamSet set)).n : Int)) := by
      rw [e_post2, by8_take _ (by so), i2_post]; push_cast; rfl
    step
    · simp only [sample.requires]; exact ⟨by so, by so, h5.2.2⟩
    simp only [sample.ensures] at e1_post
    have e4 := lemma_samples_unique _ _ _ (by so) e1_post.2
    step with frodo.product.add_sa_spec (seed := by8 generator.seed.val) (s := by8 s.val)
    sd
    step with frodo.codec.pack_spec (n1 := 8) (n2 := (params (vParamSet set)).n)
    sd
    obtain ⟨u1, u2⟩ := e_post4 e2 s3 (by so) e_post1
    have t1 : Seq.take (by8 (split_at_mut_back2 (e2, s3)).val) (16 * ((params (vParamSet set)).n : Int)) = by8 e2.val := by
      have l : e2.val.length = 16 * (params (vParamSet set)).n := by so
      rw [u1, by8_append]; exact (split_add _ _ (by rw [len_by8, l]; push_cast; rfl)).1
    have t2 : Seq.skip (by8 (split_at_mut_back2 (e2, s3)).val) (16 * ((params (vParamSet set)).n : Int)) =
        Seq.skip (by8 rest1.val) (16 * ((params (vParamSet set)).n : Int)) := by
      have l : e2.val.length = 16 * (params (vParamSet set)).n := by so
      rw [u1, by8_append, e_post3, by8_drop _ (by so), i2_post]; push_cast
      exact (split_add _ _ (by rw [len_by8, l]; push_cast; rfl)).2
    simp only [len_by8] at *
    rw [t1, t2, ← g2, ← e3, ← e4]
    refine ⟨by so, by so, by assumption, by assumption, by assumption, rfl, by simp, by rw [mod_ne (by omega)]; simp, ?_⟩
    rw [ea, absorb_blocks, if_pos]; right
    have := Seq.len_subrange (by8 c11.val) 0 0 (by omega) (by omega) (by omega)
    have := hf.2.1
    change Seq.len (Seq.subrange _ 0 0) < _; omega

@[step] theorem frodo.product.dot8_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet) (out : Aeneas.Std.Slice Std.U8) (x : Aeneas.Std.Slice Std.U8) (s : Aeneas.Std.Slice Std.U8) (scratch : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form)
    (h1 : Seq.len (by8 out.val) = 128)
    (h2 : Seq.len (by8 x.val) = 16 * (params (vParamSet set)).n)
    (h3 : Seq.len (by8 s.val) = 16 * (params (vParamSet set)).n)
    (h4 : all_small (by8 s.val))
    (h5 : ready form (by8 scratch.val) (by8 s.val) (params (vParamSet set)).n) :
    fastfrodo.frodo.product.dot8 form set out x s scratch ⦃ out' =>
      Seq.len (by8 out'.val) = 128 ∧
      is_dot8 (params (vParamSet set)).n (by8 x.val) (by8 s.val) (by8 out'.val) ⦄ := by
  unfold fastfrodo.frodo.product.dot8
  have hf := set_shape (vParamSet set)
  step
  rw [← n_post] at hf h2 h3 h5 ⊢
  clear n_post
  rcases form with ⟨a, r, sh, sp, ri⟩ | ⟨l, q⟩
  · have hc : Chosen.rows r := ⟨a, sh, sp, ri, hc1.symm⟩
    simp only
    step
    sd
    step as ⟨y, x_post⟩
    · simp only [rows_as.requires, usz_toNat]
      exact ⟨hf.1, by simp, by so, by so, by so, by so⟩
    · simp only [rows_as.ensures, usz_toNat, i_post] at x_post
      exact ⟨by so, lemma_dot8 _ _ _ _ _ _ 8 (by8 x.val) [] hf.1 h2 (fun _ => ⟨rfl, rfl⟩) nofun nofun nofun (.inr rfl) x_post.2⟩
  · have hc : Chosen.layout l := ⟨q, hc1.symm⟩
    simp only
    have h5' : 32 * n.val + 256 ≤ scratch.val.length := by simpa using h5.1
    step* 7
    sd
    obtain ⟨t1, t2⟩ := ready_table (k := i1.val) (by simp only [spec_lead]; so) h5 table_post2 l q rfl
    step with Contracts.table_rows_as (s := by8 s.val)
    · simp only [table_rows_as.requires, usz_toNat]
      exact ⟨hf.1, by so, by so, h4, t2, by so, by so, by so⟩
    step with Contracts.table_rows_as (s := by8 s.val)
    · simp only [table_rows_as.requires, usz_toNat]
      exact ⟨hf.1, by so, by so, h4, t2, by so, by so, by so⟩
    simp only [table_rows_as.ensures, usz_toNat, i3_post] at upper1_post lower1_post
    obtain ⟨u1, u2⟩ := upper_post4 upper1 lower1 (by so) (by so)
    refine ⟨by so, lemma_dot8 _ _ _ _ (by8 front.val) (by8 upper1.val) 4 (by8 back.val) (by8 lower1.val) hf.1 h2 nofun
      (fun _ => ?_) (fun _ => ⟨upper1_post.1, lower1_post.1, by rw [u1, by8_append]⟩) (fun _ => lower1_post.2) (.inl rfl) upper1_post.2⟩
    rw [front_post2, front_post3, by8_take _ (by so), by8_drop _ (by so), i2_post, Seq.take, Seq.skip, h2]
    push_cast; exact ⟨rfl, rfl⟩

@[step] theorem frodo.product.public_matrix_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (generator : fastfrodo.frodo.product.Generator) (pk : Aeneas.Std.Slice Std.U8) (st : Aeneas.Std.Slice Std.U8) (cdf : Aeneas.Std.Array Std.U8 24#usize) (scratch : Aeneas.Std.Slice Std.U8) (product : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Array Std.U64 25#usize) (rest : Aeneas.Std.Slice Std.U8) (done_ : Std.Usize) (a : Aeneas.Std.Array Std.U64 25#usize)
    (hc1 : Engine.chosen engine)
    (h1 : Generator.wf generator (vParamSet set))
    (h2 : Seq.len (by8 pk.val) = pk_len (params (vParamSet set)))
    (h3 : Seq.len (by8 st.val) = 16 * (params (vParamSet set)).n)
    (h4 : all_small (by8 st.val))
    (h5 : is_table (vParamSet set) (by8 cdf.val))
    (h6 : Seq.len (by8 scratch.val) = product_spec_scratch_len engine.form (vParamSet set))
    (h7 : Seq.len (by8 product.val) = spec_product_len engine.form (vParamSet set))
    (h8 : 16 * (params (vParamSet set)).n ≤ Seq.len (by8 rest.val) ∧ Seq.len (by8 rest.val) ≤ 65536)
    (h9 : done_.val ≤ Seq.len (by8 rest.val))
    (h10 : mod ((Seq.len (by8 rest.val) : Int) - (done_.val : Int)) (rate (vParamSet set) : Int) = 0)
    (h11 : (by64 a.val) = zero_lanes) :
    fastfrodo.frodo.product.public_matrix engine set generator pk st cdf scratch product b rest done_ a ⦃ r pk' scratch' product' b' rest' a' =>
      Seq.len (by8 pk'.val) = Seq.len (by8 pk.val) ∧
      Seq.len (by8 rest'.val) = Seq.len (by8 rest.val) ∧
      Seq.take (by8 pk'.val) 16 = Seq.take (by8 pk.val) 16 ∧
      adds_as (params (vParamSet set)).n (entries (vParamSet set) (by8 generator.seed.val)) (by8 st.val) (samples_of (by8 cdf.val) (Seq.take (Seq.add (Seq.take (by8 rest.val) (done_.val : Int)) (squeezed (by64 b.val) (rate (vParamSet set)) (asNat ((Seq.len (by8 rest.val) : Int) - (done_.val : Int))))) (16 * ((params (vParamSet set)).n : Int)))) (Seq.take (by8 rest'.val) (16 * ((params (vParamSet set)).n : Int))) ∧
      Seq.skip (by8 pk'.val) 16 = pack (params (vParamSet set)) (mat (params (vParamSet set)) (Seq.take (by8 rest'.val) (16 * ((params (vParamSet set)).n : Int))) (params (vParamSet set)).n 8) (params (vParamSet set)).n 8 ∧
      r.val ≤ Seq.len (by8 pk'.val) ∧
      mod (r.val : Int) (rate (vParamSet set) : Int) = 0 ∧
      (by64 a'.val) = absorb_blocks zero_lanes (Seq.take (by8 pk'.val) (r.val : Int)) (rate (vParamSet set)) ⦄ := by
  unfold fastfrodo.frodo.product.public_matrix
  have hf := set_shape (vParamSet set)
  obtain ⟨z1, z2, -⟩ := lemma_sizes (vParamSet set)
  have hraw := len_raw (r := rate (vParamSet set)) (b := by64 b.val) (wide := 16 * ((params (vParamSet set)).n : Int)) h9 (by omega)
  simp only [len_by8] at h8 h9 h10
  have h16 : fastfrodo.frodo.params.SEED_A_LEN.val = 16 := by simp [global_simps]
  have hpk : pk.val.length = 16 + packed_len (params (vParamSet set)) := by
    rw [← len_by8, h2]; simp only [pk_len, params, column]; split <;> rfl
  obtain ⟨form, perm⟩ := engine
  have hc0 : form = Outside.form := hc1.1
  rcases h : set.prg
  · rw [entries_aes h h1]
    simp only [product_spec_scratch_len, spec_product_len, show (vParamSet set).prg = .Aes by simp [vParamSet, h, vPrg]] at h6 h7
    rcases form with ⟨aes, r, sh, sp, ri⟩ | ⟨l, q⟩
    swap
    · have hc : Chosen.layout l := ⟨q, hc0.symm⟩
      simp only [isArm, and_self, if_true] at h6 h7 ⊢
      step
      sd
      exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩
    have hc : Chosen.aes aes := ⟨r, sh, sp, ri, hc0.symm⟩
    simp only [isArm, Bool.false_eq_true, and_false, if_false] at h6 h7 ⊢
    step* 4
    sd
    have hk := window_mod hf.2.1 h9 h10 (e := «end».val) (k := stream1.val.length) (by so) (by so)
    step
    sd
    have l2 : stream2.length = i1.val := by so
    have hv := window_val (x := stream2) (by so) s_post2 s_post3 s_post4 stream1_post3 stream1_post4 l2
    obtain ⟨f1, f2, f3⟩ := filled (b' := by64 b1.val) (e := «end».val) hf.2.1 (by so) (by so) i1_post h10 l2
      (by rw [product1_post5, len_by8]; congr 1) hv (by
        rcases end_post with h | h
        · left; so
        · right; exact ⟨h.1, product1_post6 (by so)⟩)
    clear s_post4 stream1_post4
    generalize split_at_mut_back (s, split_at_mut_back1 (stream2, s1)) = rest1 at *
    step
    sd
    simp only [len_by8, f3, h16] at *
    have hs := lemma_samples_of (by8 cdf.val) (Seq.take (Seq.add (Seq.take (by8 rest.val) done_.val) (squeezed (by64 b.val) (rate (vParamSet set)) (asNat ((rest.val.length : Int) - done_.val)))) (16 * ((params (vParamSet set)).n : Int)))
    exact ⟨by so, by so, r_post2,
      lemma_added_as _ _ _ _ _ _ _ _ _ (by omega) (product1_post3 (by simp)) hs.1 hs.1 (fun i hi => r_post3 i (by omega)),
      lemma_packed_all _ _ _ 16 _ 8 (by rw [len_by8]; so) (by omega) (by rw [len_by8]; so) r_post4,
      by assumption, by assumption, by assumption⟩
  · rw [entries_shake _ h]
    have h6' := h6
    simp only [product_spec_scratch_len, spec_product_len, show (vParamSet set).prg = .Shake by simp [vParamSet, h, vPrg],
      reduceCtorEq, false_and, if_false] at h6' h7
    simp only
    step* 5
    sd
    have hk := window_mod hf.2.1 h9 h10 (e := «end».val) (k := stream1.val.length) (by so) (by so)
    rw [← i2_post] at hk
    step
    sd
    rw [i2_post] at hk b1_post1 b1_post2
    step* 2
    step
    all_goals rw [i3_post] at *
    sd
    all_goals try assumption
    have l2 : stream2.length = i1.val := by so
    have hv := window_val (x := stream2) (by so) s_post2 s_post3 s_post4 stream1_post3 stream1_post4 l2
    obtain ⟨f1, f2, f3⟩ := filled (b' := by64 b1.val) (e := «end».val) hf.2.1 (by so) (by so) i1_post h10 l2
      (by rw [b1_post1, len_by8]; congr 1) hv (by
        rcases end_post with h | h
        · left; so
        · right; refine ⟨h.1, ?_⟩
          have : Seq.len (by8 stream1.val) = 0 := by so
          rw [b1_post2, this, div_ne (by omega)]; simp [asNat, iter_p_zero])
    clear s_post4 stream1_post4
    generalize split_at_mut_back (s, split_at_mut_back1 (stream2, s1)) = rest1 at *
    step
    sd
    simp only [len_by8, f3, h16] at *
    have hs := lemma_samples_of (by8 cdf.val) (Seq.take (Seq.add (Seq.take (by8 rest.val) done_.val) (squeezed (by64 b.val) (rate (vParamSet set)) (asNat ((rest.val.length : Int) - done_.val)))) (16 * ((params (vParamSet set)).n : Int)))
    exact ⟨by so, by so, r_post2,
      lemma_added_as _ _ _ _ _ _ _ _ _ (by omega) product1_post2 hs.1 hs.1 (fun i hi => r_post3 i (by omega)),
      lemma_packed_all _ _ _ 16 _ 8 (by rw [len_by8]; so) (by omega) (by rw [len_by8]; so) r_post4,
      by assumption, by assumption, by assumption⟩

@[step] theorem frodo.product.absorbs_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.product.absorbs form set ⦃ r =>
      (r = true ↔ (vParamSet set).prg = Prg.Aes ∧ isArm form = true) ⦄ := by
  unfold fastfrodo.frodo.product.absorbs
  rcases h : set.prg <;> cases form <;> simp [vParamSet, h, vPrg, isArm]

@[step] theorem frodo.product.product_len_spec (form : fastfrodo.kernels.frodo.Form) (set : fastfrodo.frodo.params.ParamSet)  :
    fastfrodo.frodo.product.product_len form set ⦃ r =>
      r.val = spec_product_len form (vParamSet set) ⦄ := by
  unfold fastfrodo.frodo.product.product_len spec_product_len
  have : fastfrodo.frodo.params.SMALL_LEN.val = 128 := by simp [global_simps]
  step*
  all_goals simp_all

@[step] theorem frodo.product.Generator.wipe_spec (self : fastfrodo.frodo.product.Generator)  :
    fastfrodo.frodo.product.Generator.wipe self ⦃ self' =>
      (by8 self'.seed.val) = zero_bytes 16 ∧
      (by8 self'.schedule.val) = zero_bytes 176 ⦄ := by
  unfold fastfrodo.frodo.product.Generator.wipe
  step*
  have l1 : s1.val.length = 16 := by scalar_tac
  have l3 : s3.val.length = 176 := by scalar_tac
  rw [to_slice_mut_back_post, to_slice_mut_back1_post, Array.from_slice_val _ _ l1, Array.from_slice_val _ _ l3]
  constructor <;> unfold zero_bytes <;> apply Seq.ext <;> grind

end FrodoAsm.Verus.Kem
