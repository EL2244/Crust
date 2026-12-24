import Refine.Ogive.Proof.Bytes
import Refine.Ogive.Proof.Nonce.Tools
/-! # The noise of a score -/
noncomputable section
namespace Refine.Ogive.Score
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar ogive ControlFlow
open Common hiding fixed part
open Fips204 (part)
open Rime.Tie (vec_index slice_index array_index)
open Rime.Lemmas.Sampler (blk bound)
open Fx
local instance : Rime.Tie.Form := { mode := .plain }
variable [X : ogive.Ext] {φ : Fns}

omit X in
theorem add_small (x y : Usize) (h : x.val + y.val < 2 ^ 32) : x + y ⦃ z => z.val = x.val + y.val ⦄ := by
  have := usize_big
  step as ⟨z, hz⟩
  exact hz
omit X in
theorem mul_small (x y : Usize) (h : x.val * y.val < 2 ^ 32) : x * y ⦃ z => z.val = x.val * y.val ⦄ := by
  have := usize_big
  step as ⟨z, hz⟩
  exact hz
omit X in
theorem bmod_small {x : ℤ} (h : |x| < 2 ^ 63) : x.bmod (2 ^ 64) = x := by
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
theorem word_spec (b : Slice U8) (a : Usize) (h : a.val + 8 ≤ b.val.length) (hb : a.val < 2 ^ 31) :
    score.word b a ⦃ r => r.val = num (bytes b.val) a.val 8 ⦄ := by
  unfold score.word
  refine spec_bind (slice_index _ _ (by omega)) fun x0 e0 =>
    spec_bind (add_small _ _ (by simp; omega)) fun i1 h1 => spec_bind (slice_index _ _ (by simp at h1; omega)) fun x1 e1 =>
    spec_bind (add_small _ _ (by simp; omega)) fun i2 h2 => spec_bind (slice_index _ _ (by simp at h2; omega)) fun x2 e2 =>
    spec_bind (add_small _ _ (by simp; omega)) fun i3 h3 => spec_bind (slice_index _ _ (by simp at h3; omega)) fun x3 e3 =>
    spec_bind (add_small _ _ (by simp; omega)) fun i4 h4 => spec_bind (slice_index _ _ (by simp at h4; omega)) fun x4 e4 =>
    spec_bind (add_small _ _ (by simp; omega)) fun i5 h5 => spec_bind (slice_index _ _ (by simp at h5; omega)) fun x5 e5 =>
    spec_bind (add_small _ _ (by simp; omega)) fun i6 h6 => spec_bind (slice_index _ _ (by simp at h6; omega)) fun x6 e6 =>
    spec_bind (add_small _ _ (by simp; omega)) fun i7 h7 => spec_bind (slice_index _ _ (by simp at h7; omega)) fun x7 e7 =>
    (spec_ok _).2 ?_
  rw [u64_from_le, num, ← bytes_part]
  congr 2
  rw [e0, e1, e2, e3, e4, e5, e6, e7, h1, h2, h3, h4, h5, h6, h7]
  refine Rime.Tie.ext_get (by rw [part_length _ h]; rfl) fun j hj => ?_
  have hj : j < 8 := hj
  have get : (part b.val a.val 8)[j]! = b.val[a.val + j]! := by
    simp [part, List.getElem!_eq_getElem?_getD, hj]
  rw [get]
  interval_cases j <;> rfl
theorem pad_value_spec (x : Array I32 256#usize) (a : Usize) (ha : a.val ≤ 4) (h : ∀ c < 256, |(x.val[c]!).val| ≤ 573526) :
    score.pad_value x a ⦃ r => r.val = (x.val[a.val]!).val + 2 ^ 14 * (x.val[a.val + 1]!).val + 2 ^ 28 * (x.val[a.val + 2]!).val +
      2 ^ 42 * (x.val[a.val + 3]!).val ∧ |r.val| < 2 ^ 62 ⦄ := by
  unfold score.pad_value score.pad_value_loop
  refine index_loop _ (fun k (s : I64) => s.val = ∑ m ∈ Finset.range k, 2 ^ (14 * m) * (x.val[a.val + m]!).val ∧
    |s.val| ≤ ∑ m ∈ Finset.range k, 2 ^ (14 * m) * 573526) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro m it it' s hm e ⟨h1, h2⟩
    have hm : m.val < 4 := hm
    unfold score.pad_value_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (add_small _ _ (by omega)) fun i hi => spec_bind (array_index _ _ (by simp; omega)) fun y hy =>
      spec_bind (mul_small _ _ (by simp; omega)) fun k hk => ?_
    replace hk : k.val = 14 * m.val := by simpa using hk
    refine spec_bind (IScalar.ShiftLeft_spec _ k (by simp [IScalarTy.numBits]; omega)) fun z ⟨hz, _⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have hb := h (a.val + m.val) (by omega)
    have big : |2 ^ (14 * m.val) * (x.val[a.val + m.val]!).val| ≤ 2 ^ (14 * m.val) * 573526 := by
      rw [abs_mul, abs_of_pos (by positivity)]; gcongr
    have cap : ∑ j ∈ Finset.range m.val, (2 : ℤ) ^ (14 * j) * 573526 + 2 ^ (14 * m.val) * 573526 < 2 ^ 62 := by
      interval_cases m.val <;> decide
    have pos : 0 ≤ ∑ j ∈ Finset.range m.val, (2 : ℤ) ^ (14 * j) * 573526 := by positivity
    rw [core.convert.num.FromI64I32.from_val_eq, hy, hi, hk, Int.shiftLeft_eq, mul_comm] at hz
    replace hz : z.val = 2 ^ (14 * m.val) * (x.val[a.val + m.val]!).val := hz.trans (bmod_small (by omega))
    have tri := abs_add_le s.val z.val
    rw [core.num.I64.wrapping_add_val_eq, bmod_small (by rw [hz] at tri ⊢; omega), Finset.sum_range_succ, Finset.sum_range_succ, ← h1, ← hz]
    exact ⟨rfl, by rw [hz] at tri ⊢; omega⟩
  · rintro it it' s e ⟨h1, h2⟩
    unfold score.pad_value_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h2.trans_lt (by decide)⟩
    rw [h1]; simp [Finset.sum_range_succ]
theorem pad_words : Gauss.words (2 ^ 31, 1) 1 = 665 ∧ bound (2 ^ 31) 1 = 573526 := by decide +kernel
theorem shaped_spec {s : score.Scale} {v : ℕ} (hv : Gauss.words (v, 1) 1 = 665 ∧ bound v 1 = 573526) (hp : Gauss.IsPlanes s.planes (v, 1) 1) (b d : Slice U8) (hb : b.val.length = 5320)
    (hd : d.val.length = 8) : score.shaped s b d ⦃ r => Option.Rel IsNoise r ((planes v 1 (bytes b.val)).map fun x =>
      ⟨x 0 + 2 ^ 14 * x 1 + 2 ^ 28 * x 2 + 2 ^ 42 * x 3, x 4 + 2 ^ 14 * x 5 + 2 ^ 28 * x 6 + 2 ^ 42 * x 7, number (bytes d.val)⟩) ⦄ := by
  unfold score.shaped
  refine spec_bind (Gauss.planes_words_spec hp) fun i ei => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun w ⟨_, lw⟩ => ?_
  simp only [wiped_new, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  replace lw : w.val.length = 665 := by rw [← hv.1, ← ei]; exact lw
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U64 => o.val.length = 665 ∧ ∀ i < 665, (o.val[i]!).val = num (bytes b.val) (8 * i) 8) ?_
    fun o ⟨l2, e3⟩ => ?_
  · unfold score.shaped_loop
    refine index_loop _ (fun k (o : alloc.vec.Vec U64) => o.val.length = 665 ∧ ∀ i < k, (o.val[i]!).val = num (bytes b.val) (8 * i) 8)
      _ _ _ _ (by simp) ⟨lw, by simp⟩ ?_ ?_
    · rintro i it it' o hi e ⟨a1, a2⟩
      have hi : i.val < 665 := by simpa [lw] using hi
      simp only [score.shaped_loop.body, e, bind_tc_ok]
      refine spec_bind (mul_small _ _ (by simp; omega)) fun k hk => ?_
      replace hk : k.val = 8 * i.val := by simpa using hk
      refine spec_bind (word_spec b k (by omega) (by omega)) fun u hu => spec_bind (vec_write o i (by omega)) ?_
      rintro ⟨a, bk⟩ ⟨-, hbk⟩
      refine (spec_ok _).2 ⟨_, rfl, by simp [hbk, a1], fun j hj => ?_⟩
      rw [hbk, list_set _ _ _ _ (by omega)]
      split_ifs with c
      · rw [hu, hk, c]
      · exact a2 j (by omega)
    · rintro it it' o e ⟨a1, a2⟩
      simp only [score.shaped_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a1, by simpa [lw] using a2⟩
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun y ly =>
    spec_bind (Gauss.planes_sample_spec hp _ _ (by rw [deref_val, hv.1]; exact l2.ge) ly) ?_
  rintro ⟨g, y1⟩ ⟨a1, a2, a3⟩
  dsimp only at a1 a2 a3
  rw [deref_val] at a2 a3
  have e : Gauss.column (Gauss.words (v, 1) 1) o.val = fun i p => decide (p < Gauss.words (v, 1) 1) &&
      (num (bytes b.val) (8 * p) 8).testBit i := by
    funext i p
    unfold Gauss.column
    by_cases c : p < Gauss.words (v, 1) 1
    · rw [e3 p (hv.1 ▸ c)]
    · simp [c]
  rw [e] at a2 a3
  rw [hv.2] at a3
  obtain ⟨Z, val, eZ⟩ : ∃ Z : ℕ → ℤ, (∀ c < 256, ((y1.val[0]!).val[c]!).val = Z c) ∧
      planes v 1 (bytes b.val) = if g then some Z else none := by
    refine ⟨fun p => Gauss.first 1 0 (fun i p => decide (p < Gauss.words (v, 1) 1) && (num (bytes b.val) (8 * p) 8).testBit i) (blk v 1) (p / 256) (p % 256), fun c hc => ?_, ?_⟩
    · beta_reduce
      rw [Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]; exact (a3 0 (by decide) c hc).1
    · rw [a2, planes]
      cases Gauss.fails 1 0 _ (blk v 1) (blk v 1) <;> rfl
  have small (c : ℕ) (hc : c < 256) : |((y1.val[0]!).val[c]!).val| ≤ 573526 := (a3 0 (by decide) c hc).2
  clear a2 a3 e
  refine spec_bind (ct.open_spec _ _) fun t ht => ?_
  rw [ht, eZ]
  cases g
  · exact (spec_ok _).2 .none
  simp only [if_true, Option.map_some]
  refine spec_bind (vec_index ⟨y1⟩ 0#usize (by simp [a1])) fun u hu => spec_bind (pad_value_spec u _ (by simp) (hu ▸ small)) fun g1 h1 => ?_
  step as ⟨o1, k1⟩
  rw [← alloc.vec.Vec.index_slice_index]
  refine spec_bind (vec_index ⟨y1⟩ 0#usize (by simp [a1])) fun u' hu' => spec_bind (pad_value_spec u' _ (by simp) (hu' ▸ small)) fun g2 h2 => ?_
  step as ⟨o2, k2⟩
  refine spec_bind (word_spec d _ (by simp [hd]) (by simp)) fun k hk => ?_
  step as ⟨o3, k3⟩
  have eo : o3.val = [g1, g2, UScalar.hcast .I64 k] := by simp [k3, k2, k1, List.replicate]
  simp only [hu, hu', vec_mk_val, show (0#usize).val = 0 from rfl, show (4#usize).val = 4 from rfl, Nat.zero_add, Nat.reduceAdd] at h1 h2
  rw [val _ (by decide), val _ (by decide), val _ (by decide), val _ (by decide)] at h1 h2
  refine .some ⟨by rw [eo]; exact h1.1, by rw [eo]; exact h2.1, ?_, h1.1 ▸ h1.2, h2.1 ▸ h2.2⟩
  have : (IScalar.hcast .U64 (UScalar.hcast .I64 k)).val = k.val := by
    have : k.val < 2 ^ 64 := k.hBounds
    rw [IScalar.hcast_val_eq, UScalar.hcast_val_eq]
    show ((k.val : ℤ).bmod (2 ^ 64) % ((2 ^ 64 : ℕ) : ℤ)).toNat = _
    rw [Int.bmod_emod, Int.emod_eq_of_lt (by omega) (by exact_mod_cast this)]; rfl
  rw [eo]
  show (IScalar.hcast .U64 (UScalar.hcast .I64 k)).val = _
  rw [this, hk, num, part, List.take_of_length_le (by simp [hd])]; rfl
theorem noise_full (hX : Computes φ) {x : group.Group} (hp : Gauss.IsPlanes x.scale.planes (2 ^ 31, 1) 1) {l : link.Link} {G : Link}
    (hl : IsLink l G) (toss : Array U8 64#usize) (j : U16) :
    score.noise x l toss j ⦃ r => Option.Rel IsNoise r (noise φ G (bytes toss.val) j.val) ⦄ := by
  unfold score.noise
  simp only [lift, bind_tc_ok]
  refine spec_bind (stream_lit hX hl "score-pad") fun f h => spec_bind (part_spec hX h _) fun f h => spec_bind (Ogive.word_spec hX h _)
    fun f h => spec_bind (Gauss.planes_words_spec hp) fun i ei => spec_bind (mul_small _ _ (by rw [ei, pad_words.1]; simp)) fun n en =>
    spec_bind (stream_spec hX h _) fun b eb => spec_bind (stream_lit hX hl "dither") fun f h => spec_bind (part_spec hX h _) fun f h =>
    spec_bind (Ogive.word_spec hX h _) fun f h => spec_bind (secret_spec hX h _) fun d ed => ?_
  replace en : n.val = 5320 := by rw [en, ei, pad_words.1]; rfl
  rw [en, to_slice_val] at eb
  rw [to_slice_val] at ed
  refine spec_bind (Pₘ := fun s => s = d.to_slice) ((spec_ok _).2 rfl) fun s hs => ?_
  subst hs
  refine spec_mono (shaped_spec pad_words hp _ d.to_slice (by rw [deref_val, ← bytes_length, eb, read_length]) (by simp)) fun r hr => ?_
  rwa [deref_val, eb, to_slice_val, ed] at hr
end Refine.Ogive.Score
