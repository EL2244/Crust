import Refine.AllLive.Proof.Pack
import Refine.Mldsa.Proof.RingShift
import Fips204.Proof.Model
/-! # Pieces: their draws, their test, their encoding, their image and their shift -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix rq ri si vq centre1 norm1 read_spec set_get slice_set_get)
open Refine.Gauss (flat)
open AllLive (Row Kind rows V₀ keyOf drawPiece)
open Refine.Mldsa (wrap_add wrap_sub)

/-! ## Signed words -/
theorem wrap_mul (x y : I32) (h : |x.val * y.val| < 2 ^ 31) : (core.num.I32.wrapping_mul x y).val = x.val * y.val := by
  simp only [core.num.I32.wrapping_mul, IScalar.wrapping_mul_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wrap_add64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  simp only [core.num.I64.wrapping_add, IScalar.wrapping_add_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wrap_sub64 (x y : I64) (h : |x.val - y.val| < 2 ^ 63) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  simp only [core.num.I64.wrapping_sub, IScalar.wrapping_sub_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wrap_mul64 (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  simp only [core.num.I64.wrapping_mul, IScalar.wrapping_mul_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wrap_sub128 (x y : I128) (h : |x.val - y.val| < 2 ^ 127) : (core.num.I128.wrapping_sub x y).val = x.val - y.val := by
  simp only [core.num.I128.wrapping_sub, IScalar.wrapping_sub_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wrap_mul128 (x y : I128) (h : |x.val * y.val| < 2 ^ 127) : (core.num.I128.wrapping_mul x y).val = x.val * y.val := by
  simp only [core.num.I128.wrapping_mul, IScalar.wrapping_mul_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem neg_spec (x : I32) : core.num.I32.wrapping_neg x ⦃ y => -2 ^ 31 < x.val → y.val = -x.val ⦄ := by
  refine (spec_ok _).2 fun h => ?_
  have := x.hBounds
  show (-x.bv).toInt = _
  rw [BitVec.toInt_neg, IScalar.bv_toInt_eq]
  simp only [IScalarTy.numBits] at *
  exact Int.bmod_eq_of_le (by omega) (by omega)
/-- The or of two words has no sign exactly if neither has one. -/
theorem or_nonneg {ty : IScalarTy} (x y : IScalar ty) : 0 ≤ (x ||| y).val ↔ 0 ≤ x.val ∧ 0 ≤ y.val := by
  have e := @BitVec.msb_or _ x.bv y.bv
  simp only [BitVec.msb_eq_toInt, ← Bool.decide_or, decide_eq_decide] at e
  show 0 ≤ (x.bv ||| y.bv).toInt ↔ 0 ≤ x.bv.toInt ∧ 0 ≤ y.bv.toInt
  omega
theorem or_halves (a b : I32) (x y : ℕ) (ha : a.val = x) (hb : b.val = 16 * y) (hx : x < 16) (hy : y < 16) :
    (a ||| b).val = x + 16 * y := by
  have nat (c : I32) (n : ℕ) (h : c.val = n) : c.bv.toNat = n := by
    have h' : c.bv.toInt = n := h
    have : c.bv.toNat < 2 ^ 32 := c.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have e : (a.bv ||| b.bv).toNat = 2 ^ 4 * y + x := by
    rw [BitVec.toNat_or, nat a x ha, nat b (2 ^ 4 * y) (by rw [hb]; push_cast; rfl), Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt (i := 4) hx]
  show (a.bv ||| b.bv).toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [e]; show _ < 2 ^ 32; omega), e]
  push_cast; ring
theorem up_spec (x : U8) : lift (UScalar.hcast .I32 x) ⦃ y => y.val = x.val ⦄ :=
  UScalar.hcast_inBounds_spec _ x (by scalar_tac)

/-! ## Loops on vectors -/
/-- A loop on 0..n that writes place i of a list at turn i. It keeps J, and ends with out of its state. -/
theorem fill_held {T σ β : Type} [Inhabited T] (v : σ → List T) (J : σ → Prop) (out : σ → β)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (P : ℕ → T → Prop) (n : Usize) (s : σ) (hn : n.val = (v s).length) (h0 : J s)
    (hs : ∀ (i : Usize) it it' (x : σ), i.val < n.val → nextOf it = ok (some i, it') → (v x).length = n.val → J x →
      (v x)[i.val]! = (v s)[i.val]! → body (it, x) ⦃ r => ∃ y u, P i.val u ∧ v y = (v x).set i.val u ∧ J y ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done (out x) ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => ∃ y, r = out y ∧ J y ∧ (v y).length = n.val ∧ ∀ j < n.val, P j (v y)[j]! ⦄ := by
  refine index_loop body (fun k x => J x ∧ (v x).length = n.val ∧ (∀ j < k, P j (v x)[j]!) ∧ ∀ j, k ≤ j → (v x)[j]! = (v s)[j]!)
    _ _ _ s (by simp) ⟨h0, hn.symm, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨hJ, hl, h1, h2⟩
    refine spec_mono (hs i it it' x hi e hl hJ (h2 _ le_rfl)) ?_
    rintro _ ⟨y, u, hu, hy, hJ', rfl⟩
    refine ⟨_, rfl, hJ', by rw [hy, List.length_set, hl], fun j hj => ?_, fun j hj => ?_⟩
    · rw [hy, get_set _ _ _ _ (by omega)]
      split_ifs with c
      exacts [c ▸ hu, h1 j (by omega)]
    · rw [hy, get_set _ _ _ _ (by omega), if_neg (by omega), h2 j (by omega)]
  · rintro it it' x e ⟨hJ, hl, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨_, h, x, rfl, hJ, hl, h1⟩
/-- A loop on 0..n whose turn p gives word p of a run of polynomials the value F p. -/
theorem cell_loop {σ β : Type} (v : σ → List SignedPoly) (J : σ → Prop) (out : σ → β)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (F : ℕ → ℤ) (n : Usize) (s : σ) (h0 : J s)
    (hs : ∀ (p : Usize) it it' (x : σ), p.val < n.val → nextOf it = ok (some p, it') → J x → int (v x) p.val = int (v s) p.val →
      body (it, x) ⦃ r => ∃ y, r = cont (it', y) ∧ J y ∧ ∀ j, int (v y) j = if j = p.val then F j else int (v x) j ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done (out x) ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => ∃ y, r = out y ∧ J y ∧ ∀ j < n.val, int (v y) j = F j ⦄ := by
  refine index_loop body (fun k x => J x ∧ (∀ j < k, int (v x) j = F j) ∧ ∀ j, k ≤ j → int (v x) j = int (v s) j)
    _ _ _ s (by simp) ⟨h0, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨hJ, h1, h2⟩
    refine spec_mono (hs i it it' x hi e hJ (h2 _ le_rfl)) ?_
    rintro _ ⟨y, rfl, hJ', hy⟩
    refine ⟨_, rfl, hJ', fun j hj => ?_, fun j hj => ?_⟩
    · rw [hy]
      split_ifs with c
      exacts [rfl, h1 j (by omega)]
    · rw [hy, if_neg (by omega), h2 j (by omega)]
  · rintro it it' x e ⟨hJ, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨_, h, x, rfl, hJ, h1⟩

@[step] theorem zero_spec : piece.zero ⦃ x => IsPair x 0 ⦄ := by
  have z (n : ℕ) : flat n (List.replicate n (Array.repeat 256#usize 0#i32)) = 0 := flat_eq fun p hp => by
    rw [int, replicate_get _ _ _ (by omega), Refine.Mldsa.repeat_get _ _ _ (by simp; omega)]; rfl
  unfold piece.zero
  rw [L_val, K_val]
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun a ha => spec_bind (copies_spec _ (fun _ => rfl) _ _) fun b hb => ?_
  refine spec_mono (wiped_new_spec _ _) fun x hx => ?_
  subst hx
  exact ⟨by simp [ha], by simp [hb], ha ▸ z 5, hb ▸ z 6⟩

/-! ## Narrow draws and windows -/
theorem signs_eq (l : List ℕ) (hl : l.length ≤ 5) (he : l.sum % 2 = 0) (c : ℕ → Bool) :
    (∑ e : Fin l.length, if c e then (l[e] : ℤ) else -l[e]) / 2 =
      -(l.sum / 2 : ℕ) + ∑ e ∈ Finset.range 5, if c e then (l.getD e 0 : ℤ) else 0 := by
  have e : (∑ e : Fin l.length, if c e then (l[e] : ℤ) else -l[e]) =
      ∑ e ∈ Finset.range 5, if c e then (l.getD e 0 : ℤ) else -l.getD e 0 := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hl) fun e _ he => by
      rw [List.getD_eq_default _ _ (by simpa using he)]; simp, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun e _ => by simp
  have s := sum_five l hl
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  split_ifs <;> omega
theorem ladder_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) (half : I32) (hh : half.val = (r.weights.sum / 2 : ℕ))
    (b : U8) : piece.ladder x.weights half b ⦃ v => v.val =
      (∑ e : Fin r.weights.length, if b.val.testBit e then (r.weights[e] : ℤ) else -r.weights[e]) / 2 ⦄ := by
  obtain ⟨w1, w2, w3⟩ := (tame hr).weights
  have s := sum_five r.weights w1
  rw [signs_eq _ w1 w3 b.val.testBit]
  unfold piece.ladder piece.ladder_loop
  step as ⟨x0, h0⟩
  refine index_loop _ (fun k (y : I32) => |y.val| ≤ 7 + 14 * k ∧ y.val = -(r.weights.sum / 2 : ℕ) +
    ∑ e ∈ Finset.range k, if b.val.testBit e then (r.weights.getD e 0 : ℤ) else 0) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨by rw [abs_le]; omega, by simp [h0, hh]⟩
  · rintro e it it' y he en ⟨y1, y2⟩
    have he' : e.val < 5 := by simpa using he
    have we := h.weight e.val he'
    have : r.weights.getD e.val 0 ≤ 14 := by
      generalize e.val = n at he'
      interval_cases n <;> omega
    unfold piece.ladder_loop.body
    simp only [en, bind_tc_ok]
    step with read_spec as ⟨w, hw⟩
    rw [← hw] at we
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with up_spec as ⟨i3, hi3⟩
    have bit : i3.val = if b.val.testBit e.val then 1 else 0 := by
      rw [hi3, hi2, UScalar.val_and, hi1, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
      show ((_ &&& 1 : ℕ) : ℤ) = _
      rw [Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (b.val / 2 ^ e.val) with c | c <;> simp [c]
    step with neg_spec as ⟨i4, hi4⟩
    have m : i4.val = if b.val.testBit e.val then -1 else 0 := by
      rw [hi4 (by rw [bit]; split_ifs <;> norm_num), bit]; split_ifs <;> rfl
    have k := (sign_and m w).2
    simp only [lift, bind_tc_ok]
    rw [abs_le] at y1
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [wrap_add _ _ (by rw [k]; split_ifs <;> omega) (by rw [k]; split_ifs <;> omega), k, Finset.sum_range_succ, we, abs_le]
    refine ⟨?_, by rw [y2, add_assoc]⟩
    split_ifs <;> omega
  · rintro it it' y en ⟨-, y2⟩
    simp only [piece.ladder_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, y2⟩
@[step] theorem sparse_spec (dense : I32) (b : U8) (h : 0 ≤ dense.val) :
    piece.sparse dense b ⦃ v => v.val = if ((b.val % 128 : ℕ) : ℤ) < dense.val then 1 - 2 * ((b.val / 128 : ℕ) : ℤ) else 0 ⦄ := by
  have hb : b.val < 256 := by scalar_tac
  have hd : dense.val < 2 ^ 31 := by scalar_tac
  unfold piece.sparse
  step as ⟨i, hi⟩
  rw [and_low (k := 7) (by rfl)] at hi
  step with up_spec as ⟨i1, hi1⟩
  simp only [lift, bind_tc_ok]
  have e2 := wrap_sub i1 dense (by omega) (by omega)
  step as ⟨i3, hi3⟩
  rw [shr_sign _ (by rfl), e2] at hi3
  step as ⟨k, hk⟩
  step as ⟨i4, hi4⟩
  rw [Nat.shiftRight_eq_div_pow] at hi4
  step as ⟨i6, hi6⟩
  have e5 : (UScalar.hcast .I32 i4).val = i4.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by show -(((2 ^ 32 : ℕ) : ℤ) / 2) ≤ _; omega) (by show _ < (((2 ^ 32 : ℕ) : ℤ) + 1) / 2; omega)
  have e6 : i6.val = 2 * i4.val := by
    rw [hi6, e5, Int.shiftLeft_eq, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits]]
    exact (Int.bmod_eq_of_le (by omega) (by omega)).trans (by ring)
  rw [hk, (sign_and hi3 _).1, wrap_sub _ _ (by simp; omega) (by simp; omega), e6, hi1, hi, hi4]
  refine if_congr (by omega) (by simp) rfl
theorem narrow_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) (hk : r.kind = .narrow) (b : Slice U8)
    (hb : 2816 ≤ b.val.length) (out : piece.Pair) (p : Pair) (ho : IsPair out p) :
    piece.narrow x b out ⦃ y => IsPair y
      (r.narrow (fun j => (bytes b.val).getD j.val 0, fun j => (bytes b.val).getD (1280 + j.val) 0)) ⦄ := by
  unfold piece.narrow piece.narrow_loop0 piece.narrow_loop1
  rw [L_val, K_val]
  step with range_spec h hr as ⟨half, _, hh, _⟩
  rw [rangeOf, if_pos hk] at hh
  step as ⟨n, hn⟩
  refine spec_bind (cell_loop (·.one.val) (fun y => y.one.val.length = 5 ∧ y.two = out.two) (x, ·) _ (fun j =>
    (∑ e : Fin r.weights.length, if (b.val[j]!).val.testBit e then (r.weights[e] : ℤ) else -r.weights[e]) / 2) n out
    ⟨ho.one, rfl⟩ ?_ ?_) ?_
  · rintro j it it' y hj e ⟨l1, l2⟩ -
    unfold piece.narrow_loop0.body
    simp only [e, bind_tc_ok]
    step with slice_index as ⟨u, hu⟩
    step with ladder_spec h hr half hh as ⟨v, hv⟩
    step as ⟨i2, hi2⟩
    step as ⟨a, back, ha, hback⟩
    step as ⟨i3, hi3⟩
    step as ⟨a1, ha1⟩
    refine ⟨_, rfl, by rw [hback]; simpa using l1, l2, fun k => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, ha1, ha, ← getElem!_pos, int_set _ _ _ _ (by omega) (by omega),
      show 256 * i2.val + i3.val = j.val by omega, hv, hu]
    split_ifs with c <;> simp only [c]
  · intro it it' y e
    simp [piece.narrow_loop0.body, e]
  rintro _ ⟨y, rfl, ⟨l1, l2⟩, hy⟩
  simp only [uncurry_apply_pair]
  step as ⟨m, hm⟩
  refine spec_mono (cell_loop (·.two.val) (fun z => z.two.val.length = 6 ∧ z.one = y.one) id _ (fun j =>
    if (b.val[1280 + j]!).val % 128 < r.dense then 1 - 2 * (((b.val[1280 + j]!).val / 128 : ℕ) : ℤ) else 0) m y
    ⟨l2 ▸ ho.two, rfl⟩ ?_ ?_) ?_
  · rintro j it it' z hj e ⟨l1, l2⟩ -
    unfold piece.narrow_loop1.body
    simp only [e, bind_tc_ok, L_val]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with slice_index as ⟨u, hu⟩
    step with sparse_spec _ _ (by rw [h.dense]; omega) as ⟨v, hv⟩
    step as ⟨i2, hi2⟩
    step as ⟨a, back, ha, hback⟩
    step as ⟨i3, hi3⟩
    step as ⟨a1, ha1⟩
    refine ⟨_, rfl, by rw [hback]; simpa using l1, l2, fun k => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, ha1, ha, ← getElem!_pos, int_set _ _ _ _ (by omega) (by omega),
      show 256 * i2.val + i3.val = j.val by omega, hv, hu, h.dense, show i1.val = 1280 + j.val by omega]
    by_cases c : k = j.val
    · simp only [c, if_true, Nat.cast_lt]
    · simp only [c, if_false]
  · intro it it' y e
    simp [piece.narrow_loop1.body, e]
  rintro _ ⟨z, rfl, ⟨l3, l4⟩, hz⟩
  refine ⟨l4 ▸ l1, l3, flat_eq fun j hj => ?_, flat_eq fun j hj => ?_⟩
  · rw [l4, hy j (by omega)]
    simp only [Row.narrow, bytes_getD, byte_val]
  · rw [hz j (by omega)]
    simp only [Row.narrow, bytes_getD, byte_val]
/-- A narrow piece has coefficients of size 7 at most in its first part, and 1 in its second. -/
theorem size_narrow {r : Row} (hr : r ∈ rows) (b : Vec 5 (Fin 256) × Vec 6 (Fin 256)) :
    size (r.narrow b).1 ≤ 7 ∧ size (r.narrow b).2 ≤ 1 := by
  obtain ⟨w1, w2, w3⟩ := (tame hr).weights
  have s := sum_five r.weights w1
  refine ⟨size_le_iff.2 fun j => ?_, size_le_iff.2 fun j => ?_⟩
  · simp only [Row.narrow]
    rw [signs_eq _ w1 w3 (b.1 j).val.testBit]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    split_ifs <;> omega
  · have := (b.2 j).isLt
    simp only [Row.narrow]
    split_ifs <;> omega
theorem draws_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) (i : U16) (j : r.Party) (hi : i.val = j.val + 1)
    (p : Usize) (hp : p.val < 2816) : piece.draws x i p ⦃ b => b = true ↔ r.Draws j p.val ⦄ := by
  have := (tame hr).sizes
  have := h.n
  have := j.isLt
  have wide (u : U16) : (core.convert.num.FromUsizeU16.from u).val = u.val := by simp
  have e1 := wide i
  unfold piece.draws
  simp only [lift, bind_tc_ok]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  rw [decide_eq_true_iff, Row.Draws, ← h.t, ← wide, show j.val + 1 + p.val = i2.val by omega,
    show i2.val % r.N = i4.val by rw [hi4, hi3, h.n]]
  rfl
theorem window_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) (i : U16) (j : r.Party) (hi : i.val = j.val + 1)
    (first : Usize) (src : Slice Poly) (out : Slice SignedPoly) (hf : first.val + 256 * out.val.length ≤ 2816)
    (hs : AllRed src.val out.val.length) :
    piece.window x i first src out ⦃ y => y.val.length = out.val.length ∧ ∀ p < 256 * out.val.length,
      int y.val p = if r.Draws j (first.val + p) then modpm (word src.val p) q else int out.val p ⦄ := by
  unfold piece.window piece.window_loop
  step as ⟨n, hn⟩
  have hn' : n.val = 256 * out.val.length := by simpa using hn
  refine spec_mono (cell_loop (·.val) (fun y => y.val.length = out.val.length) id _
    (fun p => if r.Draws j (first.val + p) then modpm (word src.val p) q else int out.val p) n out rfl ?_ ?_) ?_
  · rintro p it it' y hp e l same
    have := hs.1
    unfold piece.window_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step with draws_spec h hr i j hi as ⟨b, hb⟩
    rw [hi1] at hb
    split
    · rename_i c
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with slice_index as ⟨a, ha⟩
      step with read_spec as ⟨u, hu⟩
      have eu : u.val = word src.val p.val := by rw [hu, ha, hi2, hi3, word]
      have : u.val < q := eu ▸ word_lt hs (by omega)
      step as ⟨v, hv⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨a1, back, ha1, hback⟩
      step as ⟨a2, ha2⟩
      refine ⟨_, rfl, by rw [hback]; simpa using l, fun k => ?_⟩
      rw [hback, Slice.set_val_eq, ha2, ha1, ← getElem!_pos, int_set _ _ _ _ (by omega) (by omega),
        show 256 * i6.val + i7.val = p.val by omega, hv, eu]
      by_cases d : k = p.val
      · simp only [d, if_true, hb.1 c]
      · simp only [d, if_false]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, l, fun k => ?_⟩
      by_cases d : k = p.val
      · simp only [d, if_true, same, if_neg (mt hb.2 c)]
      · simp only [d, if_false]
  · intro it it' y e
    simp [piece.window_loop.body, e]
  · rintro _ ⟨y, rfl, l, hy⟩
    exact ⟨l, fun p hp => hy p (by omega)⟩

/-! ## The test of a piece -/
/-- The polynomial that an array holds. -/
def coeffs (x : SignedPoly) : Fin 256 → ℤ := fun k => (x.val[k.val]!).val
/-- The coefficients of an array have size 8 at most. -/
def Within8 {N : Usize} (x : Array I32 N) : Prop := ∀ j < N.val, |(x.val[j]!).val| ≤ 8
/-- Coefficient d of x x*. -/
abbrev corr (x : Fin 256 → ℤ) (d : Fin 256) : ℤ := Rime.times x (Rime.conj x) d
theorem lagged_spec (x : SignedPoly) (turned : Array I32 512#usize) (a : Usize) (ha : a.val ≤ 256) :
    piece.lagged x turned a ⦃ s => Within8 x → Within8 turned → |s.val| ≤ 16384 ∧
      s.val = ∑ j ∈ Finset.range 256, (x.val[j]!).val * (turned.val[a.val + j]!).val ⦄ := by
  unfold piece.lagged piece.lagged_loop
  refine spec_bind (index_loop _ (fun k (s : I32) => Within8 x → Within8 turned → |s.val| ≤ 64 * k ∧
    s.val = ∑ j ∈ Finset.range k, (x.val[j]!).val * (turned.val[a.val + j]!).val)
    (fun s : I32 => Within8 x → Within8 turned → |s.val| ≤ 16384 ∧
      s.val = ∑ j ∈ Finset.range 256, (x.val[j]!).val * (turned.val[a.val + j]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro j it it' s hj e hs
    have hj' : j.val < 256 := by simpa using hj
    unfold piece.lagged_loop.body
    simp only [e, bind_tc_ok, lift]
    step with read_spec as ⟨u, hu⟩
    step as ⟨i, hi⟩
    step with read_spec as ⟨w, hw⟩
    refine ⟨_, rfl, fun h1 h2 => ?_⟩
    obtain ⟨s1, s2⟩ := hs h1 h2
    have b1 : |u.val| ≤ 8 := hu ▸ h1 _ hj'
    have b2 : |w.val| ≤ 8 := hw ▸ h2 _ (by simp; omega)
    have b3 : |u.val * w.val| ≤ 64 := by rw [abs_mul]; nlinarith [abs_nonneg u.val, abs_nonneg w.val]
    have e1 := wrap_mul u w (by omega)
    rw [abs_le] at s1 b3
    rw [wrap_add _ _ (by omega) (by omega), e1, Finset.sum_range_succ, ← s2, ← hu, ← hi, ← hw, abs_le]
    exact ⟨by push_cast; omega, rfl⟩
  · rintro it it' s e hs
    simp only [piece.lagged_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hs⟩
  · intro s hs
    refine (spec_ok _).2 fun h1 h2 => ?_
    have e : (IScalar.cast .I64 s).val = s.val := by
      have := abs_le.1 (hs h1 h2).1
      rw [IScalar.cast_val_eq]
      exact Int.bmod_eq_of_le (by show -(((2 ^ 32 : ℕ) : ℤ) / 2) ≤ _; omega) (by show _ < (((2 ^ 32 : ℕ) : ℤ) + 1) / 2; omega)
    rw [e]; exact hs h1 h2
/-- The product of x with the slice of (-x, x) from place 256 - d on is coefficient d of x x*. -/
theorem corr_eq (x : Fin 256 → ℤ) (y t : ℕ → ℤ) (hy : ∀ j : Fin 256, y j = x j) (ht : ∀ j < 256, t j = -y j ∧ t (256 + j) = y j)
    (d : Fin 256) : ∑ j ∈ Finset.range 256, y j * t (256 - d + j) = corr x d := by
  rw [corr, Rime.times, ← (Equiv.subLeft d).sum_comp, ← Fin.sum_univ_eq_sum_range (fun j => y j * t (256 - d + j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd := d.isLt; have hj := j.isLt
  have v1 : (d - j).val = (256 - j.val + d.val) % 256 := Fin.val_sub ..
  have v2 : (j - d).val = (256 - d.val + j.val) % 256 := Fin.val_sub ..
  simp only [Equiv.subLeft_apply, sub_sub_cancel, Rime.conj, neg_sub, sub_eq_zero, Fin.le_def, ← hy, Fin.ext_iff, Fin.val_zero]
  rcases lt_trichotomy j.val d.val with c | c | c
  · rw [if_pos (by omega), if_neg (by omega), (ht _ (by omega)).1, show (j - d).val = 256 - d.val + j.val by omega]
  · rw [if_pos (by omega), if_pos (by omega), show 256 - d.val + j.val = 256 + 0 by omega, (ht 0 (by omega)).2]
  · rw [if_neg (by omega), if_neg (by omega), show 256 - d.val + j.val = 256 + (j - d).val by omega, (ht _ (by omega)).2]
    ring
theorem add_correlation_spec (w : I64) (x : SignedPoly) (a : Array I64 128#usize) :
    piece.add_correlation w x a ⦃ r => |w.val| ≤ 32 → Within8 x → (∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 40) → ∀ d : Fin 256, d.val < 128 →
      |corr (coeffs x) d| ≤ 16384 ∧ (r.val[d.val]!).val = (a.val[d.val]!).val + w.val * corr (coeffs x) d ⦄ := by
  unfold piece.add_correlation piece.add_correlation_loop0 piece.add_correlation_loop1
  step as ⟨t0, _⟩
  refine spec_bind (index_loop _ (fun k (t : Array I32 512#usize) => Within8 x → ∀ j < k,
      (t.val[j]!).val = -(x.val[j]!).val ∧ (t.val[256 + j]!).val = (x.val[j]!).val)
    (fun t : Array I32 512#usize => Within8 x → ∀ j < 256, (t.val[j]!).val = -(x.val[j]!).val ∧ (t.val[256 + j]!).val = (x.val[j]!).val)
    _ _ _ (by simp) (by simp) ?_ ?_) fun t ht => ?_
  · rintro j it it' t hj e ht
    have hj' : j.val < 256 := by simpa using hj
    unfold piece.add_correlation_loop0.body
    simp only [e, bind_tc_ok]
    step with read_spec as ⟨u, hu⟩
    step with neg_spec as ⟨n, hn⟩
    step as ⟨a1, h1⟩
    step with read_spec as ⟨u', hu'⟩
    step as ⟨i, hi⟩
    step as ⟨a2, h2⟩
    refine ⟨_, rfl, fun hx k hk => ?_⟩
    have := abs_le.1 (hx _ hj')
    rw [h2, h1, set_get _ _ _ _ (by simp; omega), set_get _ _ _ _ (by simp; omega), set_get _ _ _ _ (by simp; omega),
      set_get _ _ _ _ (by simp; omega), if_neg (by omega), if_neg (show ¬ 256 + k = j.val by omega)]
    by_cases c : k = j.val
    · rw [if_pos c, if_pos (by omega), c, hn (by rw [hu]; omega), hu, hu']; exact ⟨rfl, rfl⟩
    · rw [if_neg c, if_neg (by omega)]; exact ht hx k (by omega)
  · rintro it it' t e ht
    simp only [piece.add_correlation_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, ht⟩
  have short (hx : Within8 x) : Within8 t := fun j hj => by
    by_cases c : j < 256
    · rw [(ht hx j c).1, abs_neg]; exact hx j c
    · have := (ht hx (j - 256) (by simp at hj; omega)).2
      rw [show 256 + (j - 256) = j by omega] at this
      rw [this]; exact hx _ (by simp at hj ⊢; omega)
  refine index_loop _ (fun k (s : Array I64 128#usize × Array I32 512#usize) => s.2 = t ∧ (∀ d, k ≤ d → s.1.val[d]! = a.val[d]!) ∧
    (|w.val| ≤ 32 → Within8 x → (∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 40) → ∀ d : Fin 256, d.val < k →
      |corr (coeffs x) d| ≤ 16384 ∧ (s.1.val[d.val]!).val = (a.val[d.val]!).val + w.val * corr (coeffs x) d))
    _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro d it it' ⟨s, _⟩ hd e ⟨rfl, h1, h2⟩
    have hd' : d.val < 128 := by simpa using hd
    dsimp only at h1 h2
    unfold piece.add_correlation_loop1.body
    simp only [e, bind_tc_ok, lift]
    step with read_spec as ⟨u, hu⟩
    step as ⟨i, hi⟩
    step with lagged_spec as ⟨l, hl⟩
    step as ⟨a1, ha1⟩
    refine ⟨_, rfl, rfl, fun k hk => ?_, fun hw hx ha k hk => ?_⟩
    all_goals dsimp only
    · rw [ha1, set_get _ _ _ _ hd, if_neg (by omega), h1 k (by omega)]
    · rw [ha1, set_get _ _ _ _ hd]
      split_ifs with c
      · obtain ⟨l1, l2⟩ := hl hx (short hx)
        rw [hi, ← c, corr_eq (coeffs x) (fun j => (x.val[j]!).val) _ (fun _ => rfl) (ht hx) k] at l2
        have b3 : |w.val * l.val| ≤ 32 * 16384 := by rw [abs_mul]; nlinarith [abs_nonneg w.val, abs_nonneg l.val]
        have e1 := wrap_mul64 w l (by omega)
        have := ha _ hd'
        rw [h1 _ le_rfl] at hu
        rw [← hu] at this
        rw [wrap_add64 _ _ (by rw [e1, abs_lt]; rw [abs_le] at this b3; omega), e1, ← l2, c, hu]
        exact ⟨l1, rfl⟩
      · exact h2 hw hx ha k (by omega)
  · rintro it it' ⟨s, _⟩ e ⟨-, -, h2⟩
    simp only [piece.add_correlation_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, h2⟩
theorem beyond_spec (v : Slice SignedPoly) (bound : I32) (hl : v.val.length ≤ 6) (hb : |bound.val| ≤ 8)
    (hv : ∀ p < 256 * v.val.length, |int v.val p| ≤ 2 ^ 23) :
    piece.beyond v bound ⦃ y => 0 ≤ y.val ↔ ∀ p < 256 * v.val.length, |int v.val p| ≤ bound.val ⦄ := by
  unfold piece.beyond piece.beyond_loop
  step as ⟨n, hn⟩
  have hn' : n.val = 256 * v.val.length := by simpa using hn
  refine index_loop _ (fun k (y : I32) => 0 ≤ y.val ↔ ∀ p < k, |int v.val p| ≤ bound.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' y hp e hy
    unfold piece.beyond_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with slice_index as ⟨a, ha⟩
    step with read_spec as ⟨u, hu⟩
    have eu : u.val = int v.val p.val := by rw [hu, ha, hi, hj, int]
    have := abs_le.1 (hv p.val (by omega))
    rw [abs_le] at hb
    refine ⟨_, rfl, ?_⟩
    rw [or_nonneg, or_nonneg, hy, wrap_sub _ _ (by omega) (by omega), wrap_add _ _ (by omega) (by omega),
      Nat.forall_lt_succ_right, eu, abs_le (a := int v.val p.val)]
    exact and_congr_right fun _ => by omega
  · rintro it it' y e hy
    simp only [piece.beyond_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, hn' ▸ hy⟩
/-- Coefficient d of the sum of x x* over the first k polynomials of v. -/
def corrs (v : List SignedPoly) (k : ℕ) (d : Fin 256) : ℤ := ∑ l ∈ Finset.range k, corr (coeffs v[l]!) d
theorem corrs_eq {n : ℕ} (v : List SignedPoly) (d : Fin 256) :
    corrs v n d = ∑ l, Rime.times (Common.part (flat n v) l) (Rime.conj (Common.part (flat n v) l)) d := by
  rw [corrs, ← Fin.sum_univ_eq_sum_range (fun l => corr (coeffs v[l]!) d)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : Common.part (flat n v) l = coeffs v[l.val]! := funext fun k => by
    rw [Common.part, flat_apply, show (finProdFinEquiv (l, k)).val = 256 * l.val + k.val by simp [finProdFinEquiv, add_comm],
      int_at _ _ _ k.isLt, coeffs]
  rw [this]
/-- A loop that adds w times x x* to a, for each of the first n polynomials x of v. -/
theorem correlate_loop {β : Type} (body : Span × Array I64 128#usize → Result (ControlFlow (Span × Array I64 128#usize) β))
    (out : Array I64 128#usize → β) (w : I64) (hw : |w.val| ≤ 32) (v : alloc.vec.Vec SignedPoly) (n : Usize) (hn : v.val.length = n.val)
    (h6 : n.val ≤ 6) (a : Array I64 128#usize)
    (hs : ∀ (l : Usize) it it' s, nextOf it = ok (some l, it') → body (it, s) = do
      let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice SignedPoly) v l
      let s' ← piece.add_correlation w x s
      ok (cont (it', s')))
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done (out s))) :
    loop body (⟨0#usize, n⟩, a) ⦃ r => ∃ s, r = out s ∧ ((∀ p < n.val * 256, |int v.val p| ≤ 8) →
      (∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 20) → ∀ d : Fin 256, d.val < 128 →
      |corrs v.val n.val d| ≤ 16384 * n.val ∧ (s.val[d.val]!).val = (a.val[d.val]!).val + w.val * corrs v.val n.val d) ⦄ := by
  refine index_loop _ (fun k (s : Array I64 128#usize) => (∀ p < n.val * 256, |int v.val p| ≤ 8) →
      (∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 20) → ∀ d : Fin 256, d.val < 128 →
      |corrs v.val k d| ≤ 16384 * k ∧ (s.val[d.val]!).val = (a.val[d.val]!).val + w.val * corrs v.val k d)
    _ _ _ _ (by simp) (by simp [corrs]) ?_ ?_
  · intro l it it' s hl e h
    rw [hs l it it' s e]
    refine spec_bind (vec_index v l (by omega)) fun x hx => ?_
    step with add_correlation_spec as ⟨s', hs'⟩
    refine ⟨_, rfl, fun h1 h2 d hd => ?_⟩
    have sx : Within8 x := fun j hj => by
      have hj' : j < 256 := by simpa using hj
      rw [hx, ← int_at _ _ _ hj']; exact h1 _ (by omega)
    obtain ⟨c1, c2⟩ := hs' hw sx (fun e he => by
      obtain ⟨b1, b2⟩ := h h1 h2 ⟨e, by omega⟩ he
      have := h2 e he
      have : |w.val * corrs v.val l.val ⟨e, by omega⟩| ≤ 32 * (16384 * 6) := by
        rw [abs_mul]; exact mul_le_mul hw (b1.trans (by omega)) (abs_nonneg _) (by norm_num)
      rw [b2]; exact (abs_add_le _ _).trans (by dsimp only; omega)) d hd
    obtain ⟨b1, b2⟩ := h h1 h2 d hd
    rw [corrs, Finset.sum_range_succ, ← corrs, ← hx, c2, b2]
    exact ⟨(abs_add_le _ _).trans (by push_cast; omega), by ring⟩
  · intro it it' s e h
    rw [hd it it' s e]
    exact (spec_ok _).2 ⟨_, rfl, s, rfl, h⟩
theorem squares_spec (a : Array I64 128#usize) : piece.passes_loop2 ⟨1#usize, 128#usize⟩ a 0#i64 ⦃ b off => b = a ∧
    ((∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 22) → off.val = ∑ d ∈ Finset.Ico 1 128, (a.val[d]!).val ^ 2 ∧ |off.val| ≤ 2 ^ 51) ⦄ := by
  unfold piece.passes_loop2
  refine index_loop _ (fun k (s : Array I64 128#usize × I64) => 1 ≤ k ∧ s.1 = a ∧ ((∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 22) →
    s.2.val = ∑ d ∈ Finset.Ico 1 k, (a.val[d]!).val ^ 2 ∧ |s.2.val| ≤ 2 ^ 44 * k)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro d it it' ⟨_, off⟩ hd e ⟨h0, rfl, h⟩
    have hd' : d.val < 128 := by simpa using hd
    dsimp only at h
    unfold piece.passes_loop2.body
    simp only [e, bind_tc_ok, lift]
    step with read_spec as ⟨u, hu⟩
    step with read_spec as ⟨u', hu'⟩
    refine ⟨_, rfl, by omega, rfl, fun ha => ?_⟩
    obtain ⟨h1, h2⟩ := h ha
    have b := ha _ hd'
    rw [← hu] at b hu'
    have b3 : |u.val * u.val| ≤ 2 ^ 22 * 2 ^ 22 := by rw [abs_mul]; exact mul_le_mul b b (abs_nonneg _) (by norm_num)
    have e1 := wrap_mul64 u u (by omega)
    dsimp only
    rw [hu', wrap_add64 _ _ (by rw [e1]; exact (abs_add_le _ _).trans_lt (by omega)), e1, Finset.sum_Ico_succ_top h0, ← h1, ← hu]
    exact ⟨by ring, (abs_add_le _ _).trans (by push_cast; omega)⟩
  · rintro it it' ⟨_, off⟩ e ⟨-, rfl, h⟩
    simp only [piece.passes_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, fun ha => ⟨(h ha).1, (h ha).2.trans (by simp)⟩⟩
theorem passes_range {r : Row} {p : Pair} (h : r.Passes p) : size p.1 ≤ (rangeOf r).1 ∧ size p.2 ≤ (rangeOf r).2 := by
  have := h.2.2
  unfold rangeOf
  cases k : r.kind <;> simpa [k] using this
theorem range_le {r : Row} (hr : r ∈ rows) : (rangeOf r).1 ≤ 7 ∧ (rangeOf r).2 ≤ 7 := by
  have := (tame hr).weights
  unfold rangeOf
  split_ifs <;> dsimp only <;> omega
/-- A piece that passes has coefficients of size 7 at most. -/
theorem size_of_passes {r : Row} (hr : r ∈ rows) {p : Pair} (h : r.Passes p) : size p.1 ≤ 7 ∧ size p.2 ≤ 7 :=
  ⟨(passes_range h).1.trans (range_le hr).1, (passes_range h).2.trans (range_le hr).2⟩
theorem size_iff {n B : ℕ} {v : List SignedPoly} {x : Vec n ℤ} (e : flat n v = x) : size x ≤ B ↔ ∀ p < 256 * n, |int v p| ≤ B :=
  ⟨fun h p hp => int_le e h (by omega), fun h => size_le_iff.2 fun i => by
    have := h i.val (by have := i.isLt; omega)
    rw [← e, flat_apply]; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
theorem passes_iff (r : Row) (p : Pair) (a : ℕ → ℤ)
    (ha : ∀ d : Fin 256, d.val < 128 → a d = ∑ l, Rime.times (Common.part p.1 l) (Rime.conj (Common.part p.1 l)) d +
      32 * ∑ l, Rime.times (Common.part p.2 l) (Rime.conj (Common.part p.2 l)) d) :
    r.Passes p ↔ 0 ≤ 32 * (r.bnd : ℤ) ^ 2 * (r.V - 2798978) - 4900000000 * a 0 ∧
      4 * 1250 * 10 ^ 16 * ∑ d ∈ Finset.Ico 1 128, a d ^ 2 ≤ (32 * (r.bnd : ℤ) ^ 2 * (r.V - 2798978) - 4900000000 * a 0) ^ 2 ∧
      size p.1 ≤ (rangeOf r).1 ∧ size p.2 ≤ (rangeOf r).2 := by
  have e (f : Fin 256 → ℤ) (hf : ∀ d : Fin 256, d.val < 128 → a d = f d) :
      ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127, f d ^ 2 = ∑ d ∈ Finset.Ico 1 128, a d ^ 2 := by
    rw [Finset.sum_congr rfl fun d hd => by rw [← hf d (by have := (Finset.mem_filter.1 hd).2; omega)], Finset.sum_filter,
      Fin.sum_univ_eq_sum_range (fun d => if 1 ≤ d ∧ d ≤ 127 then a d ^ 2 else 0), ← Finset.sum_filter]
    exact Finset.sum_congr (Finset.ext fun d => by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega) fun _ _ => rfl
  unfold Row.Passes rangeOf
  dsimp only
  rw [e _ ha, ← ha 0 (by simp), show ((V₀ : ℕ) : ℤ) = 2798978 from rfl, show (49 * 10 ^ 8 : ℤ) = 4900000000 by norm_num]
  cases r.kind <;> simp
/-- The first four steps on the row's numbers give 32 bnd² (V - V₀). -/
theorem most_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) {β : Type} {k : U64 → Result β} {P : β → Prop}
    (hk : ∀ most : U64, (most.val : ℤ) = 32 * (r.bnd : ℤ) ^ 2 * (r.V - 2798978) → most.val < 2 ^ 53 → k most ⦃ y => P y ⦄) :
    (do let i ← 32#u64 * x.bound
        let i1 ← i * x.bound
        let i2 ← x.variance - 2798978#u64
        let most ← i1 * i2
        k most) ⦃ y => P y ⦄ := by
  obtain ⟨v1, v2⟩ := (tame hr).V
  obtain ⟨n1, n2⟩ := (tame hr).bnd
  have ev := h.variance
  have eb := h.bound
  have big : 2 ^ 53 ≤ U64.max := by scalar_tac
  step as ⟨i, hi⟩
  have b1 : i.val * x.bound.val ≤ 32000 * 1000 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have b2 : i1.val * i2.val ≤ 32000 * 1000 * 2 ^ 27 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (U64.mul_spec (b2.trans (le_trans (by norm_num) big))) fun most hm => hk most ?_ ?_
  · rw [hm, hi1, hi, hi2, eb, ev]; push_cast [Nat.cast_sub v1.le]; ring
  · rw [hm]; exact b2.trans_lt (by norm_num)
theorem passes_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) (y : piece.Pair) (p : Pair) (hy : IsPair y p)
    (h1 : size p.1 ≤ 2 ^ 23) (h2 : size p.2 ≤ 2 ^ 23) : piece.passes x y ⦃ b => b = true ↔ r.Passes p ⦄ := by
  obtain ⟨g1, g2⟩ := range_le hr
  unfold piece.passes piece.passes_loop0 piece.passes_loop1
  rw [L_val, K_val, show params.RESERVE = 2798978#u64 by unfold params.RESERVE; rfl,
    show params.DENOMINATOR = 10000#i64 by unfold params.DENOMINATOR; rfl, show params.TAU = 49#i64 by unfold params.TAU; rfl,
    show params.FILTER = 1250#i64 by unfold params.FILTER; rfl]
  step as ⟨a1, e1⟩
  refine spec_bind (correlate_loop _ (y, ·) 1#i64 (by simp) y.one 5#usize hy.one (by simp) a1
    (fun l it it' s e => by simp only [piece.passes_loop0.body, e, bind_tc_ok]; rfl)
    fun it it' s e => by simp only [piece.passes_loop0.body, e, bind_tc_ok]; rfl) ?_
  rintro _ ⟨a2, rfl, e2⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (correlate_loop _ (y, ·) 32#i64 (by simp) y.two 6#usize hy.two (by simp) a2
    (fun l it it' s e => by simp only [piece.passes_loop1.body, e, bind_tc_ok]; rfl)
    fun it it' s e => by simp only [piece.passes_loop1.body, e, bind_tc_ok]; rfl) ?_
  rintro _ ⟨a3, rfl, e3⟩
  simp only [uncurry_apply_pair]
  step with squares_spec as ⟨a4, off, e4, e5⟩
  subst e4
  refine most_spec h hr fun most hm top => ?_
  step as ⟨unit, hu⟩
  step with UScalar.hcast_inBounds_spec as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with read_spec as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step with IScalar.cast_inBounds_spec as ⟨room, hroom⟩
  step with IScalar.cast_inBounds_spec as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step with IScalar.cast_inBounds_spec as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step with IScalar.cast_inBounds_spec as ⟨i12, hi12⟩
  have e13 : i11.val * i12.val = 4 * 1250 * 10 ^ 16 := by rw [hi11, hi9, hi8, hi10, hi12, hu]; norm_num
  step as ⟨i13, hi13⟩
  step with IScalar.cast_inBounds_spec as ⟨i14, hi14⟩
  step as ⟨spread, hspread⟩
  step as ⟨i15, hi15⟩
  step as ⟨left, hleft⟩
  step with range_spec h hr as ⟨one, two, r1, r2⟩
  refine spec_bind (beyond_spec y.one.deref one (by simp [hy.one]) (by rw [r1, abs_le]; omega)
    (by simpa [hy.one] using (size_iff hy.fst).1 h1)) fun i16 b1 => ?_
  refine spec_bind (beyond_spec y.two.deref two (by simp [hy.two]) (by rw [r2, abs_le]; omega)
    (by simpa [hy.two] using (size_iff hy.snd).1 h2)) fun i17 b2 => ?_
  simp only [deref_val, hy.one, hy.two, r1, r2, ← size_iff hy.fst, ← size_iff hy.snd] at b1 b2
  simp only [lift, bind_tc_ok]
  step as ⟨i21, hi21⟩
  step as ⟨i22, hi22⟩
  step as ⟨b, hb⟩
  have wide : 0 ≤ (IScalar.cast .I128 (i16 ||| i17)).val ↔ size p.1 ≤ (rangeOf r).1 ∧ size p.2 ≤ (rangeOf r).2 := by
    rw [← b1, ← b2, ← or_nonneg, IScalar.cast_val_eq]
    have := (i16 ||| i17).hBounds
    rw [Int.bmod_eq_of_le (by show -(((2 ^ 32 : ℕ) : ℤ) / 2) ≤ _; scalar_tac) (by show _ < (((2 ^ 32 : ℕ) : ℤ) + 1) / 2; scalar_tac)]
  have all : b = true ↔ (0 ≤ room.val ∧ 0 ≤ left.val) ∧ size p.1 ≤ (rangeOf r).1 ∧ size p.2 ≤ (rangeOf r).2 := by
    rw [hb, hi22, decide_eq_true_iff, IScalar.eq_equiv, hi21, shr_sign _ (by rfl), ← wide, ← or_nonneg, ← or_nonneg]
    split_ifs with c
    · exact ⟨fun k => by simp at k, fun k => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩
  rw [all]
  by_cases c : size p.1 ≤ (rangeOf r).1 ∧ size p.2 ≤ (rangeOf r).2
  swap
  · exact ⟨fun k => absurd k.2 c, fun k => absurd (passes_range k) c⟩
  have z (d : ℕ) (hd : d < 128) : (a1.val[d]!).val = 0 := by rw [e1, Refine.Mldsa.repeat_get _ _ _ (by simpa using hd)]; rfl
  have s2 := e2 (fun k hk => int_le hy.fst (show _ ≤ 8 by omega) hk) fun d hd => by rw [z d hd]; simp
  have s3 := e3 (fun k hk => int_le hy.snd (show _ ≤ 8 by omega) hk) fun d hd => by
    obtain ⟨t1, t2⟩ := s2 ⟨d, by omega⟩ hd
    rw [t2, z d hd]; simp at t1 ⊢; omega
  have s4 (d : Fin 256) (hd : d.val < 128) : (a4.val[d.val]!).val = corrs y.one.val 5 d + 32 * corrs y.two.val 6 d ∧
      |(a4.val[d.val]!).val| ≤ 2 ^ 22 := by
    obtain ⟨t1, t2⟩ := s2 d hd
    obtain ⟨t3, t4⟩ := s3 d hd
    rw [z _ hd] at t2
    have u1 : |corrs y.one.val 5 d| ≤ 16384 * 5 := t1
    have u2 : (a2.val[d.val]!).val = 0 + 1 * corrs y.one.val 5 d := t2
    have u3 : |corrs y.two.val 6 d| ≤ 16384 * 6 := t3
    have u4 : (a4.val[d.val]!).val = (a2.val[d.val]!).val + 32 * corrs y.two.val 6 d := t4
    rw [abs_le] at u1 u3 ⊢
    omega
  obtain ⟨o1, o2⟩ := e5 fun d hd => (s4 ⟨d, by omega⟩ hd).2
  rw [passes_iff r p (fun d => (a4.val[d]!).val) fun d hd => by rw [(s4 d hd).1, corrs_eq, corrs_eq, hy.fst, hy.snd], ← o1, ← hi5]
  have t5 := abs_le.1 (s4 0 (by simp)).2
  rw [show ((0 : Fin 256) : ℕ) = 0 from rfl, ← hi5] at t5
  have k4 : i4.val = 4900000000 := by rw [hi4, hu]; norm_num
  have k3 : i3.val = 32 * (r.bnd : ℤ) ^ 2 * (r.V - 2798978) := by rw [hi3, hm]
  have t3 : 0 ≤ i3.val ∧ i3.val < 2 ^ 53 := by rw [hi3]; omega
  have k6 : i6.val = 4900000000 * i5.val := by rw [hi6, wrap_mul64 _ _ (by rw [k4, abs_lt]; omega), k4]
  have k7 : room.val = i3.val - 4900000000 * i5.val := by rw [hroom, hi7, wrap_sub64 _ _ (by rw [k6, abs_lt]; omega), k6]
  have t7 : |room.val| ≤ 2 ^ 55 := by rw [k7, abs_le]; omega
  have t15 : |room.val * room.val| ≤ 2 ^ 55 * 2 ^ 55 := by rw [abs_mul]; exact mul_le_mul t7 t7 (abs_nonneg _) (by norm_num)
  have k15 : i15.val = room.val * room.val := by rw [hi15, wrap_mul128 _ _ (by omega)]
  rw [abs_le] at o2 t15
  have ks : spread.val = 4 * 1250 * 10 ^ 16 * off.val := by
    rw [hspread, wrap_mul128 _ _ (by rw [hi13, e13, hi14, abs_lt]; omega), hi13, e13, hi14]
  have kl : left.val = room.val * room.val - spread.val := by
    rw [hleft, wrap_sub128 _ _ (by rw [k15, ks, abs_lt]; omega), k15]
  rw [← k3, ← k7, kl, ks, sq room.val, sub_nonneg, and_assoc]

/-! ## Four bits a coefficient -/
/-- The byte that holds words 2 p and 2 p + 1 of a run, each plus 7. -/
def halves (f : ℕ → ℤ) (p : ℕ) : Fin 256 := .ofNat _ (((f (2 * p) + 7) % 16).toNat + 16 * ((f (2 * p + 1) + 7) % 16).toNat)
theorem put_part_spec (v : Slice SignedPoly) (out : Slice U8) (a : Usize) (hl : v.val.length ≤ 6)
    (hv : ∀ p < 256 * v.val.length, |int v.val p| ≤ 7) (ho : a.val + 128 * v.val.length ≤ out.val.length) :
    piece.put_part v out a ⦃ r => Written r.val out.val a.val ((List.range (128 * v.val.length)).map (halves (int v.val))) ⦄ := by
  unfold piece.put_part piece.put_part_loop
  step as ⟨n, hn⟩
  have hn' : n.val = 128 * v.val.length := by simpa using hn
  refine index_loop _ (fun k (s : Slice U8) => Written s.val out.val a.val ((List.range k).map (halves (int v.val))))
    _ _ _ _ (by simp) (Refine.Mldsa.Written.nil _ (by omega)) ?_ ?_
  · intro p it it' s hp e hs
    have := hs.length
    have := out.property
    unfold piece.put_part_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with slice_index as ⟨c, hc⟩
    step with read_spec as ⟨x, hx⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step with slice_index as ⟨c1, hc1⟩
    step with read_spec as ⟨y, hy⟩
    have ex : x.val = int v.val (2 * p.val) := by
      rw [hx, hc, ← int_at _ _ _ (by omega)]; exact congrArg _ (by omega)
    have ey : y.val = int v.val (2 * p.val + 1) := by
      rw [hy, hc1, ← int_at _ _ _ (by omega)]; exact congrArg _ (by omega)
    have bx := abs_le.1 (ex ▸ hv (2 * p.val) (by omega))
    have by' := abs_le.1 (ey ▸ hv (2 * p.val + 1) (by omega))
    have s7 : (7#i32).val = 7 := rfl
    have e7 := wrap_add x 7#i32 (by omega) (by omega)
    have e8 := wrap_add y 7#i32 (by omega) (by omega)
    step as ⟨i9, hi9⟩
    rw [e8, Int.shiftLeft_eq, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits],
      Int.bmod_eq_of_le (by omega) (by omega)] at hi9
    step as ⟨i11, hi11⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append]
    refine hs.append (j := i11.val) ?_ (by simp [hi11])
    rw [hs']
    convert Refine.Mldsa.written_set s i11 _ (by omega) using 2
    refine congrArg (· :: []) (Fin.ext ?_)
    have k := or_halves _ i9 (x.val + 7).toNat (y.val + 7).toNat (by rw [e7]; omega) (by omega) (by omega) (by omega)
    rw [byte_val, IScalar.hcast_val_eq, k, halves, Fin.val_ofNat, ← ex, ← ey]
    show _ = (_ % 256 : ℤ).toNat
    omega
  · intro it it' s e hs
    simp only [piece.put_part_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hn' ▸ hs⟩
theorem piece_put_spec (y : piece.Pair) (p : Pair) (hy : IsPair y p) (h1 : size p.1 ≤ 7) (h2 : size p.2 ≤ 7) (out : Slice U8)
    (ho : 1408 ≤ out.val.length) : piece.put y out ⦃ r => Written r.val out.val 0 (bs (AllLive.pack p)) ⦄ := by
  unfold piece.put
  rw [L_val]
  refine spec_bind (put_part_spec y.one.deref out _ (by simp [hy.one]) (by simpa [hy.one] using (size_iff hy.fst).1 h1)
    (by simp [hy.one]; omega)) fun o1 w1 => ?_
  step as ⟨i, hi⟩
  have := w1.length
  refine spec_mono (put_part_spec y.two.deref o1 _ (by simp [hy.two]) (by simpa [hy.two] using (size_iff hy.snd).1 h2)
    (by simp [hy.two]; omega)) fun o2 w2 => ?_
  rw [deref_val, hy.one] at w1
  rw [deref_val, hy.two] at w2
  refine (?_ : bs (AllLive.pack p) = _) ▸ w1.append w2 (by simp [hi])
  have c1 (j : ℕ) (hj : j < 1280) : AllLive.coef p j = int y.one.val j := by
    rw [AllLive.coef, dif_pos (by omega), ← hy.fst, flat_apply]
  have c2 (j : ℕ) (hj : j < 1536) : AllLive.coef p (1280 + j) = int y.two.val j := by
    rw [AllLive.coef, dif_neg (by omega), dif_pos (by omega), ← hy.snd, flat_apply]; exact congrArg _ (by simp)
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append, List.length_map, List.length_range])
    fun j l1 l2 => ?_
  have hj : j < 1408 := l1.trans_eq List.length_ofFn
  rw [List.getElem_ofFn, List.getElem_append]
  split_ifs with c
  · have : j < 640 := by rwa [List.length_map, List.length_range] at c
    simp only [List.getElem_map, List.getElem_range, AllLive.pack, halves]
    rw [c1 _ (by omega), c1 _ (by omega)]
  · have : ¬ j < 640 := by rwa [List.length_map, List.length_range] at c
    simp only [List.getElem_map, List.getElem_range, AllLive.pack, halves, List.length_map, List.length_range]
    rw [← c2 _ (by omega), ← c2 _ (by omega), show 1280 + 2 * (j - 128 * 5) = 2 * j by omega,
      show 1280 + (2 * (j - 128 * 5) + 1) = 2 * j + 1 by omega]
theorem size_unpack (b : Rime.B 1408) : size (AllLive.unpack b).1 ≤ 8 ∧ size (AllLive.unpack b).2 ≤ 8 :=
  ⟨size_le_iff.2 fun j => by simp only [AllLive.unpack]; omega,
    size_le_iff.2 fun j => by simp only [AllLive.unpack]; omega⟩
theorem take_part_spec (b : Slice U8) (a : Usize) (v : Slice SignedPoly) (hl : v.val.length ≤ 6)
    (hb : a.val + 128 * v.val.length ≤ b.val.length) :
    piece.take_part b a v ⦃ r => r.val.length = v.val.length ∧ ∀ p < 256 * v.val.length,
      int r.val p = (((b.val[a.val + p / 2]!).val / 16 ^ (p % 2) % 16 : ℕ) : ℤ) - 7 ⦄ := by
  unfold piece.take_part piece.take_part_loop
  step as ⟨n, hn⟩
  have hn' : n.val = 128 * v.val.length := by simpa using hn
  refine index_loop _ (fun k (s : Slice SignedPoly) => s.val.length = v.val.length ∧ ∀ p < 2 * k,
    int s.val p = (((b.val[a.val + p / 2]!).val / 16 ^ (p % 2) % 16 : ℕ) : ℤ) - 7) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' s hp e ⟨l, hs⟩
    have := b.property
    have s7 : (7#i32).val = 7 := rfl
    unfold piece.take_part_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step with slice_index as ⟨u, hu⟩
    have bu : u.val < 256 := by scalar_tac
    step as ⟨i2, hi2⟩
    rw [and_low (k := 4) (by rfl)] at hi2
    step with up_spec as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have e4 : i4.val = (u.val % 16 : ℕ) - 7 := by rw [hi4, wrap_sub _ _ (by omega) (by omega)]; omega
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨c, back, hc, hback⟩
    step as ⟨c1, hc1⟩
    step as ⟨i8, hi8⟩
    step with slice_index as ⟨u', hu'⟩
    rw [show i8.val = i.val by omega, ← hu] at hu'
    subst hu'
    step as ⟨i10, hi10⟩
    rw [Nat.shiftRight_eq_div_pow] at hi10
    step with up_spec as ⟨i11, hi11⟩
    step as ⟨i12, hi12⟩
    have e12 : i12.val = (u'.val / 16 : ℕ) - 7 := by rw [hi12, wrap_sub _ _ (by omega) (by omega)]; omega
    step as ⟨i13, hi13⟩
    step as ⟨i14, hi14⟩
    step as ⟨i15, hi15⟩
    step as ⟨i16, hi16⟩
    have l1 : (back c1).val.length = v.val.length := by rw [hback]; simpa using l
    step as ⟨c2, back1, hc2, hback1⟩
    step as ⟨c3, hc3⟩
    refine ⟨_, rfl, by rw [hback1]; simpa using l1, fun k hk => ?_⟩
    rw [hback1, Slice.set_val_eq, hc3, hc2, ← getElem!_pos, int_set _ _ _ _ (by omega) (by omega), hback, Slice.set_val_eq, hc1, hc,
      ← getElem!_pos, int_set _ _ _ _ (by omega) (by omega)]
    split_ifs with d1 d2
    · rw [e12, show k / 2 = p.val by omega, show k % 2 = 1 by omega, ← hi, ← hu]; omega
    · rw [e4, show k / 2 = p.val by omega, show k % 2 = 0 by omega, ← hi, ← hu]; omega
    · exact hs k (by omega)
  · rintro it it' s e ⟨l, hs⟩
    simp only [piece.take_part_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, l, fun p hp => hs p (by omega)⟩
@[step] theorem piece_take_spec (b : Slice U8) (hb : 1408 ≤ b.val.length) :
    piece.take b ⦃ y => IsPair y (AllLive.unpack (part (bytes b.val) 0 1408)) ⦄ := by
  unfold piece.take
  rw [L_val]
  step as ⟨z, hz⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have l1 : z.one.slice.val.length = 5 := hz.one
  have l2 : z.two.slice.val.length = 6 := hz.two
  refine spec_bind (take_part_spec b _ _ (by omega) (by simp [l1]; omega)) fun s1 ⟨m1, e1⟩ => ?_
  step as ⟨i, hi⟩
  refine spec_bind (take_part_spec b _ _ (by omega) (by omega)) fun s2 ⟨m2, e2⟩ => (spec_ok _).2 ?_
  refine ⟨m1.trans l1, m2.trans l2, flat_eq fun j hj => (e1 j (by omega)).trans ?_, flat_eq fun j hj => (e2 j (by omega)).trans ?_⟩
  · simp only [AllLive.unpack, part_apply, bytes_getD, byte_val, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (show j / 2 < 1408 by omega)]; rfl
  · simp only [AllLive.unpack, part_apply, bytes_getD, byte_val, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (show (1280 + j) / 2 < 1408 by omega), show 0 + (1280 + j) / 2 = i.val + j / 2 by omega,
      show (1280 + j) % 2 = j % 2 by omega]

/-! ## Image and shift -/
theorem norm_si {n B : ℕ} {v : List SignedPoly} {x : Vec n ℤ} (e : flat n v = x) (h : size x ≤ B) {l : ℕ} (hl : l < n) :
    norm1 (si v[l]!) ≤ B := (Refine.Mldsa.norm1_le _ _).2 fun j => by
  have := int_le e h (p := 256 * l + j.val) (by have := j.isLt; omega)
  rw [int_at _ _ _ j.isLt, Int.abs_eq_natAbs] at this
  rw [Fin.getElem_fin, Refine.Mldsa.si_getElem]; exact_mod_cast this
theorem fqs_apply {n : ℕ} (v : List Poly) (i : Fin (n * 256)) : fqs n v i = (rq v[i.val / 256]!)[i.val % 256] := by
  simp only [rq, Vector.getElem_ofFn]; rfl
theorem toRq_si {n : ℕ} (v : List SignedPoly) (i : Fin (n * 256)) :
    (Fips204.toRq (si v[i.val / 256]!))[i.val % 256] = modq (flat n v) i := by
  simp only [Fips204.toRq, si, Vector.getElem_map, Vector.getElem_ofFn]; rfl
theorem image_spec (a : mldsa.ring.Matrix) (A : Vector (Vector Fips204.Rq 5) 6) (ha : IsMatrix a A) (y : piece.Pair) (p : Pair)
    (hy : IsPair y p) (h1 : size p.1 < q) (h2 : size p.2 < q) :
    piece.image a y ⦃ w => w.val.length = 6 ∧ AllRed w.val 6 ∧ fqs 6 w.val = image (Fips204.toMat A) p ⦄ := by
  unfold piece.image piece.image_loop0 piece.image_loop1
  rw [L_val, K_val]
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun v hv => ?_
  step as ⟨one, e1⟩
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun v1 hv1 => ?_
  step as ⟨out, e2⟩
  refine spec_bind (fill_held (fun s : alloc.vec.Vec Poly => s.val) (fun _ => True) (y, ·) _ (fun l (u : Poly) => Red u ∧ rq u = Fips204.toRq (si y.one.val[l]!))
    5#usize one (by simp [e1, hv]) trivial ?_ ?_) ?_
  · intro l it it' s hl e ls _ _
    have hl' : l.val < 5 := hl
    unfold piece.image_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (vec_index y.one l (by rw [hy.one]; exact hl')) fun c hc => ?_
    have : norm1 (si c) < q := hc ▸ (norm_si hy.fst le_rfl hl').trans_lt h1
    step as ⟨u, u1, u2⟩
    step as ⟨_, back, _, hback⟩
    exact ⟨_, u, u1, hc ▸ u2, by rw [hback]; simp, rfl⟩
  · intro it it' s e
    simp [piece.image_loop0.body, e]
  rintro _ ⟨o1, rfl, -, l1, k1⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have lo : out.slice.val.length = 6 := by rw [show out.slice.val = out.val from rfl, e2, hv1]; simp
  refine spec_bind (Refine.Mldsa.times_spec a A o1.deref out.slice ha
    ⟨by rw [deref_val]; exact l1.ge, fun l hl => by rw [deref_val]; exact (k1 l hl).1⟩ lo.ge) fun t ⟨t1, t2, t3, _⟩ => ?_
  refine spec_bind (fill_held (fun s : alloc.vec.Vec Poly => s.val) (fun _ => True) id _ (fun l (u : Poly) => Red u ∧
    rq u = Vector.zipWith (· + ·) (rq t.val[l]!) (Fips204.toRq (si y.two.val[l]!))) 6#usize (⟨t⟩ : alloc.vec.Vec Poly)
    (t3.trans lo).symm trivial ?_ ?_) ?_
  · intro l it it' s hl e ls _ same
    have hl' : l.val < 6 := hl
    unfold piece.image_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨b, back, hb, hback⟩
    rw [← getElem!_pos, same] at hb
    refine spec_bind (vec_index y.two l (by rw [hy.two]; exact hl')) fun c hc => ?_
    have : norm1 (si c) < q := hc ▸ (norm_si hy.snd le_rfl hl').trans_lt h2
    have : Red b := hb ▸ t1.2 _ hl'
    step as ⟨u, u1, u2⟩
    step as ⟨w, w1, w2⟩
    exact ⟨_, w, w1, by rw [w2, u2, hc, hb]; rfl, by rw [hback]; simp, rfl⟩
  · intro it it' s e
    simp [piece.image_loop1.body, e]
  rintro _ ⟨w, rfl, -, l2, k2⟩
  refine (spec_ok _).2 ⟨l2, ⟨l2.ge, fun l hl => (k2 l hl).1⟩, funext fun i => ?_⟩
  have hi := i.isLt
  have e5 : Fips204.flat (vq o1.val 5) = modq p.1 := by
    rw [← Fips204.toVec_eq, toVec_vq, ← hy.fst]
    exact funext fun j => by have := j.isLt; rw [fqs_apply, (k1 _ (by show _ < 5; omega)).2, toRq_si]
  have e6 : fqs 6 t.val = (Fips204.toMat A).app (modq p.1) := by
    rw [← toVec_vq, t2, deref_val, Fips204.toVec_eq, Fips204.applied, e5]
    exact funext fun c => Finset.sum_congr rfl fun j _ => by rw [← Fips204.intt_get]; rfl
  rw [fqs_apply, (k2 _ (by show _ < 6; omega)).2, Vector.getElem_zipWith, toRq_si, ← fqs_apply, e6, hy.snd]
  rfl
theorem times_flat {n : ℕ} (c : Poly) (hc : Red c) {u v : List SignedPoly}
    (h : ∀ l < n, si u[l]! = Refine.Mldsa.intProduct (centre1 (rq c)) (si v[l]!)) : flat n u = scale (chal c) (flat n v) := by
  funext i
  have hi := i.isLt
  have e := congrArg (·[i.val % 256]) (h (i.val / 256) (by omega))
  simp only [Refine.Mldsa.si_getElem, Refine.Mldsa.intProduct, Vector.getElem_ofFn] at e
  refine e.trans ?_
  unfold scale ringMul
  refine Finset.sum_congr rfl fun k _ => ?_
  have get (j : Fin 256) : (centre1 (rq c))[j] = chal c j := congrFun (chal_get c hc) j
  rw [get, flat_apply, show (finProdFinEquiv (i.divNat, k)).val = 256 * (i.val / 256) + k.val by simp [finProdFinEquiv, add_comm],
    int_at _ _ _ k.isLt, Fin.getElem_fin, Refine.Mldsa.si_getElem]
  rfl
theorem weight_le {w : Fips204.R} (h : norm1 w ≤ 1) : ∑ j : Fin 256, w[j].natAbs ≤ 256 :=
  (Finset.sum_le_card_nsmul _ _ 1 fun j _ => (Refine.Mldsa.norm1_le _ _).1 h j).trans
    (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]))
theorem shift_spec (c : Poly) (hc : Red c) (hc1 : norm1 (centre1 (rq c)) ≤ 1) (y : piece.Pair) (p : Pair) (hy : IsPair y p)
    (h1 : size p.1 ≤ 8) (h2 : size p.2 ≤ 8) : piece.shift c y ⦃ v => IsPair v (AllLive.shift (chal c) p) ⦄ := by
  have sum := weight_le hc1
  unfold piece.shift piece.shift_loop0 piece.shift_loop1
  rw [L_val, K_val]
  step as ⟨z, hz⟩
  refine spec_bind (fill_held (fun s : piece.Pair => s.one.val) (fun s => s.two = z.two) (y, ·) _
    (fun l (u : SignedPoly) => si u = Refine.Mldsa.intProduct (centre1 (rq c)) (si y.one.val[l]!)) 5#usize z hz.one.symm rfl ?_ ?_) ?_
  · intro l it it' s hl e ls hs _
    have hl' : l.val < 5 := hl
    unfold piece.shift_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (vec_index y.one l (by rw [hy.one]; exact hl')) fun a ha => ?_
    refine spec_bind (Refine.Mldsa.challenge_times_spec c a hc hc1
      ((Nat.mul_le_mul sum (ha ▸ norm_si hy.fst h1 hl')).trans_lt (by norm_num))) fun u hu => ?_
    step as ⟨_, back, _, hback⟩
    refine ⟨_, u, ha ▸ hu, ?_, ?_, rfl⟩
    exacts [by rw [hback]; simp, hs]
  · intro it it' s e
    simp [piece.shift_loop0.body, e]
  rintro _ ⟨o1, rfl, s1, l1, k1⟩
  simp only [uncurry_apply_pair]
  refine spec_mono (fill_held (fun s : piece.Pair => s.two.val) (fun s => s.one = o1.one) id _
    (fun l (u : SignedPoly) => si u = Refine.Mldsa.intProduct (centre1 (rq c)) (si y.two.val[l]!)) 6#usize o1
    (by rw [s1]; exact hz.two.symm) rfl ?_ ?_) ?_
  · intro l it it' s hl e ls hs _
    have hl' : l.val < 6 := hl
    unfold piece.shift_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (vec_index y.two l (by rw [hy.two]; exact hl')) fun a ha => ?_
    refine spec_bind (Refine.Mldsa.challenge_times_spec c a hc hc1
      ((Nat.mul_le_mul sum (ha ▸ norm_si hy.snd h2 hl')).trans_lt (by norm_num))) fun u hu => ?_
    step as ⟨_, back, _, hback⟩
    refine ⟨_, u, ha ▸ hu, ?_, ?_, rfl⟩
    exacts [by rw [hback]; simp, hs]
  · intro it it' s e
    simp [piece.shift_loop1.body, e]
  rintro _ ⟨o2, rfl, s2, l2, k2⟩
  exact ⟨s2 ▸ l1, l2, by rw [s2, times_flat (n := 5) c hc k1, hy.fst]; rfl, by rw [times_flat (n := 6) c hc k2, hy.snd]; rfl⟩
/-- A shift is at most the weight of the challenge times the size of the piece. -/
theorem size_scale {n : ℕ} (c : Rime.Challenge) (v : Vec n ℤ) : size (scale c v) ≤ (∑ k, (c k).natAbs) * size v := by
  refine size_le_iff.2 fun i => ?_
  unfold scale ringMul
  refine (Int.natAbs_sum_le ..).trans ?_
  rw [← (Equiv.subLeft i.modNat).sum_comp fun k => (c k).natAbs, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Int.natAbs_mul]
  refine Nat.mul_le_mul (le_of_eq ?_) (size_le_iff.1 le_rfl _)
  split_ifs <;> simp
theorem image_mat_spec (a : mldsa.ring.Matrix) (A : Mat) (ha : IsMat a A) (y : piece.Pair) (p : Pair)
    (hy : IsPair y p) (h1 : size p.1 < q) (h2 : size p.2 < q) :
    piece.image a y ⦃ w => w.val.length = 6 ∧ AllRed w.val 6 ∧ fqs 6 w.val = image A p ⦄ := by
  obtain ⟨B, hB, rfl⟩ := ha
  exact image_spec a B hB y p hy h1 h2

/-! ## Stock pieces, and the draw of a piece -/
theorem Centred.size {n : ℕ} {v : List Poly} {x : Vec n ℤ} (h : Centred n v x) : size x ≤ (q - 1) / 2 :=
  size_le_iff.2 fun i => by
    rw [← h.2.2 i]
    exact Refine.Mldsa.modpm_small _ (word_lt h.2.1 i.isLt)
theorem size_window (r : Row) (j : r.Party) (s : Pair) : size (r.window j s).1 ≤ size s.1 ∧ size (r.window j s).2 ≤ size s.2 :=
  ⟨size_le_iff.2 fun i => by simp only [Row.window]; split_ifs; exacts [size_le_iff.1 le_rfl i, Nat.zero_le _],
    size_le_iff.2 fun i => by simp only [Row.window]; split_ifs; exacts [size_le_iff.1 le_rfl i, Nat.zero_le _]⟩
theorem drawPiece_narrow {r : Row} (hk : r.kind = .narrow) (φ : Fns) (O : Oracles) (s : Dig) (j : r.Party) (n : Fin 32) :
    run (κ := φ) O (drawPiece (dealt φ r s) j n) =
      r.narrow (useRead (.bytes j n) (O.h "deal" (bs s ++ useInput (.bytes j n)))) := by
  unfold drawPiece
  split
  · exact value_map ..
  · rename_i c; rw [hk] at c; cases c
theorem drawPiece_stock {r : Row} (hk : r.kind = .stock) (φ : Fns) (O : Oracles) (s : Dig) (j : r.Party) (n : Fin 32) :
    run (κ := φ) O (drawPiece (dealt φ r s) j n) =
      r.window j (keyOf (O.key ((O.h "deal" (bs s ++ useInput (.seed j n))).cut 0 64))) := by
  unfold drawPiece
  split
  · rename_i c; rw [hk] at c; cases c
  · exact (value_bind ..).trans (value_map ..)
variable [all_live.Ext] {φ : Fns} {O : Oracles} (hX : Computes φ O)
include hX
theorem size_key (s : Dig) : size (keyOf (O.key s)).1 ≤ (q - 1) / 2 ∧ size (keyOf (O.key s)).2 ≤ (q - 1) / 2 := by
  obtain ⟨⟨a, b⟩, -, h1, h2⟩ := spec_imp_exists (hX.secret (arr 64#usize s) (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).to_slice
    (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice (by simp) (by simp))
  rw [show dig (arr 64#usize s) = s from fixed_arr 64#usize s] at h1 h2
  exact ⟨h1.size, h2.size⟩
/-- A drawn piece has coefficients of size (q - 1) / 2 at most. -/
theorem size_drawPiece {r : Row} (hr : r ∈ rows) (s : Dig) (j : r.Party) (n : Fin 32) :
    size (run (κ := φ) O (drawPiece (dealt φ r s) j n)).1 ≤ (q - 1) / 2 ∧
      size (run (κ := φ) O (drawPiece (dealt φ r s) j n)).2 ≤ (q - 1) / 2 := by
  cases hk : r.kind
  · rw [drawPiece_narrow hk]
    exact ⟨(size_narrow hr _).1.trans (by decide), (size_narrow hr _).2.trans (by decide)⟩
  · rw [drawPiece_stock hk]
    exact ⟨(size_window ..).1.trans (size_key hX _).1, (size_window ..).2.trans (size_key hX _).2⟩
theorem stock_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) (i : U16) (j : r.Party) (hi : i.val = j.val + 1)
    (s : Array U8 64#usize) (out : piece.Pair) (ho : IsPair out 0) :
    piece.stock x i s out ⦃ y => IsPair y (r.window j (keyOf (O.key (dig s)))) ⦄ := by
  unfold piece.stock
  rw [L_val, K_val]
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun v hv => ?_
  step as ⟨one, e1⟩
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun v1 hv1 => ?_
  step as ⟨two, e2⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (hX.secret s one.slice two.slice (by rw [e1]; exact (congrArg List.length hv).trans (by simp))
    (by rw [e2]; exact (congrArg List.length hv1).trans (by simp))) ?_
  rintro ⟨a, b⟩ ⟨c1, c2⟩
  simp only [uncurry_apply_pair]
  have l1 : out.one.slice.val.length = 5 := ho.one
  have l2 : out.two.slice.val.length = 6 := ho.two
  refine spec_bind (window_spec h hr i j hi _ _ _ (by simp [l1]) (by rw [l1, deref_val]; exact c1.2.1)) fun s6 ⟨m1, k1⟩ => ?_
  step as ⟨f, hf⟩
  refine spec_bind (window_spec h hr i j hi _ _ _ (by omega) (by rw [l2, deref_val]; exact c2.2.1)) fun s9 ⟨m2, k2⟩ =>
    (spec_ok _).2 ⟨m1.trans l1, m2.trans l2, flat_eq fun p hp => (k1 p (by omega)).trans ?_,
      flat_eq fun p hp => (k2 p (by omega)).trans ?_⟩
  · rw [deref_val, show (0#usize).val + p = p from zero_add p]
    exact if_congr Iff.rfl (c1.2.2 ⟨p, hp⟩) (congrFun ho.fst ⟨p, hp⟩)
  · rw [deref_val, hf]
    exact if_congr Iff.rfl (c2.2.2 ⟨p, hp⟩) (congrFun ho.snd ⟨p, hp⟩)
theorem draw_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) (s : Array U8 64#usize) (i : U16) (j : r.Party)
    (hi : i.val = j.val + 1) (count : U16) (n : Fin 32) (hn : count.val = n.val) :
    piece.draw x s i count ⦃ y => IsPair y (run (κ := φ) O (drawPiece (dealt φ r (dig s)) j n)) ⦄ := by
  have e : bytes s.val ++ [byte 1#u8] ++ le16 i.val ++ le16 count.val = bs (dig s) ++ ([1] ++ num j ++ le16 n.val) := by
    rw [show bs (dig s) = bytes s.val from ofFn_fixed 64 _ s.property, num, hi, hn]
    simp only [List.append_assoc]; rfl
  unfold piece.draw
  rw [L_val, K_val]
  step as ⟨z, hz⟩
  step as ⟨b, hb⟩
  rw [h.kind] at hb
  split
  · rename_i c
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    refine spec_bind (hX.deal s _ i count i2 (by omega)) fun w hw => ?_
    rw [e] at hw
    have lw : w.val.length = 2816 := by have := congrArg List.length hw; rw [bytes_length, first, List.length_ofFn] at this; omega
    refine spec_bind (narrow_spec h hr (hb.1 c) _ (by rw [deref_val, lw]) z _ hz) fun y hy => (spec_ok _).2 ?_
    rw [drawPiece_narrow (hb.1 c)]
    rw [deref_val, hw] at hy
    convert hy using 2
    exact Prod.ext (funext fun k => (first_getD _ (by have := k.isLt; omega)).symm)
      (funext fun k => (first_getD _ (by have := k.isLt; omega)).symm)
  · rename_i c
    have hk : r.kind = .stock := by cases k : r.kind; exacts [absurd (hb.2 k) c, rfl]
    refine spec_bind (hX.deal s _ i count _ (by simp)) fun w hw => ?_
    rw [e] at hw
    have lw : w.val.length = 64 := by have := congrArg List.length hw; rwa [bytes_length, first, List.length_ofFn] at this
    refine spec_bind (cut_spec 64#usize _ _ (by rw [deref_val, lw]; rfl)) fun w1 ⟨_, h1⟩ => ?_
    refine spec_bind (stock_spec hX h hr i j hi w1 z hz) fun y hy => (spec_ok _).2 ?_
    rw [deref_val, hw] at h1
    rw [drawPiece_stock hk]
    rwa [show dig w1 = _ from h1.trans (part_first _ le_rfl)] at hy
end AllLive.Tie
