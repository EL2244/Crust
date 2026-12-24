import Refine.Rime87.Abs
import Refine.Rime87.Proof.Base
import Refine.Rime87.Proof.PackMath
import Refine.Rime87.Proof.Wire
import Refine.Rime87.Proof.PackPoly
import Refine.Rime87.Proof.Wipe
/-! # Packed vectors, and the reader of incoming bytes -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
open Rust.Scalar

/-! ## Numbers and bytes -/
theorem bitPack_congr {b n m : ℕ} (h : n = m) {v : Fin (n * 256) → ℕ} {w : Fin (m * 256) → ℕ}
    (e : ∀ i : Fin (m * 256), v (i.cast (by rw [h])) = w i) : bitPack b v = bitPack b w := by
  subst h; congr 1; funext i; exact e i
theorem le_number {n : ℕ} (x : B n) : Rime.le x = Rust.number x.bytes := by
  induction n with
  | zero => simp [Rime.le, B.bytes]
  | succ n ih =>
    rw [B.bytes, List.ofFn_succ, number_cons, ← B.bytes, ← ih, Rime.le, Fin.sum_univ_succ, Rime.le, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
theorem slice_fixed {n : ℕ} (l : List U8) (hl : l.length = n) {a m : ℕ} (h : a + m ≤ n) :
    (B.slice a m (fixed n l)).bytes = ((bytes l).drop a).take m := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < m := by simpa using h1
  simp only [B.bytes, List.getElem_ofFn, B.slice, dif_pos (show a + i < n by omega), Rust.fixed, fix, List.getElem_take,
    List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
theorem take_fixed {n : ℕ} (l : List U8) (hl : l.length = n) {m : ℕ} (h : m ≤ n) :
    (B.take m (fixed n l)).bytes = (bytes l).take m := slice_fixed l hl (a := 0) (by omega)

/-! ## The reader: each read that does not fit gives the reader's refusal and leaves the reader as it was -/
@[step] theorem reader_new_spec (e : Abort) : pack.Reader.new e ⦃ r => r.at.val = 0 ∧ r.refusal = e ⦄ := by simp [pack.Reader.new]
@[step] theorem reader_skip_spec (r : pack.Reader) (b : Slice U8) (n : Usize) (h : r.at.val ≤ b.length) :
    pack.Reader.skip r b n ⦃ res r' => r'.refusal = r.refusal ∧
      if n.val ≤ b.length - r.at.val then res = .Ok r.at ∧ r'.at.val = r.at.val + n.val else res = .Err r.refusal ∧ r'.at = r.at ⦄ := by
  unfold pack.Reader.skip
  step as ⟨i, hi⟩
  split
  · exact (spec_ok _).2 ⟨rfl, by rw [if_neg (by scalar_tac)]; exact ⟨rfl, rfl⟩⟩
  · step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    rw [if_pos (by scalar_tac)]
    exact ⟨congrArg _ (UScalar.eq_of_val_eq (by omega)), hj⟩
@[step] theorem reader_take_spec (r : pack.Reader) (b : Slice U8) (n : Usize) (h : r.at.val ≤ b.length) :
    pack.Reader.take r b n ⦃ res r' => r'.refusal = r.refusal ∧
      if n.val ≤ b.length - r.at.val then (∃ v, res = .Ok v ∧ v.val = (b.val.drop r.at.val).take n.val) ∧ r'.at.val = r.at.val + n.val
      else res = .Err r.refusal ∧ r'.at = r.at ⦄ := by
  unfold pack.Reader.take
  step as ⟨res, r', h1, h2⟩
  split_ifs at h2 ⊢ with c
  · obtain ⟨rfl, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    step*
    exact ⟨h1, ⟨_, rfl, by rw [v_post, s_post, i_post, List.slice]; simp⟩, h3⟩
  · obtain ⟨rfl, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 ⟨h1, rfl, h3⟩
@[step] theorem reader_array_spec (N : Usize) (r : pack.Reader) (b : Slice U8) (h : r.at.val ≤ b.length) :
    pack.Reader.array N r b ⦃ res r' => r'.refusal = r.refusal ∧
      if N.val ≤ b.length - r.at.val then (∃ v, res = .Ok v ∧ v.val = (b.val.drop r.at.val).take N.val) ∧ r'.at.val = r.at.val + N.val
      else res = .Err r.refusal ∧ r'.at = r.at ⦄ := by
  unfold pack.Reader.array
  step as ⟨res, r', h1, h2⟩
  split_ifs at h2 ⊢ with c
  · obtain ⟨rfl, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    step*
    · simp [s_post]; scalar_tac
    refine ⟨h1, ⟨_, rfl, ?_⟩, h3⟩
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [s2_post]; scalar_tac), s2_post, s1_post, i_post, List.slice]; simp
  · obtain ⟨rfl, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 ⟨h1, rfl, h3⟩
@[step] theorem reader_byte_spec (r : pack.Reader) (b : Slice U8) (h : r.at.val ≤ b.length) :
    pack.Reader.byte r b ⦃ res r' => r'.refusal = r.refusal ∧
      if r.at.val < b.length then res = .Ok b.val[r.at.val]! ∧ r'.at.val = r.at.val + 1 else res = .Err r.refusal ∧ r'.at = r.at ⦄ := by
  unfold pack.Reader.byte
  step as ⟨res, r', h1, h2⟩
  simp only [show 1 ≤ b.length - r.at.val ↔ r.at.val < b.length by omega] at h2
  split_ifs at h2 ⊢ with c
  · obtain ⟨rfl, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    step*
    exact ⟨h1, by rw [i_post, getElem!_pos], h3⟩
  · obtain ⟨rfl, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 ⟨h1, rfl, h3⟩
@[step] theorem reader_word_spec (r : pack.Reader) (b : Slice U8) (h : r.at.val ≤ b.length) :
    pack.Reader.word r b ⦃ res r' => r'.refusal = r.refusal ∧
      if 2 ≤ b.length - r.at.val then (∃ w, res = .Ok w ∧ w.val = Rust.number ((bytes b.val).drop r.at.val |>.take 2)) ∧ r'.at.val = r.at.val + 2
      else res = .Err r.refusal ∧ r'.at = r.at ⦄ := by
  unfold pack.Reader.word
  step as ⟨res, r', h1, h2⟩
  split_ifs at h2 ⊢ with c
  · obtain ⟨⟨v, rfl, hv⟩, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    step*
    refine ⟨h1, ⟨_, rfl, ?_⟩, h3⟩
    rw [show i = core.num.U16.from_le_bytes v from ueq i_post, u16_from_le, hv, bytes_take, bytes_drop]
  · obtain ⟨rfl, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 ⟨h1, rfl, h3⟩
@[step] theorem reader_rest_spec (r : pack.Reader) (b : Slice U8) (h : r.at.val ≤ b.length) :
    pack.Reader.rest r b ⦃ res r' => r'.refusal = r.refusal ∧ (∃ v, res = .Ok v ∧ v.val = b.val.drop r.at.val) ∧ r'.at.val = b.length ⦄ := by
  unfold pack.Reader.rest
  step as ⟨i, hi⟩
  refine spec_mono (reader_take_spec r b i h) ?_
  rintro ⟨res, r'⟩ ⟨h1, h2⟩
  rw [if_pos (by scalar_tac)] at h2
  obtain ⟨⟨v, e, hv⟩, h3⟩ := h2
  exact ⟨h1, ⟨v, e, by rw [hv, List.take_of_length_le (by simp; scalar_tac)]⟩, by scalar_tac⟩
@[step] theorem reader_done_spec (r : pack.Reader) (b : Slice U8) :
    pack.Reader.done r b ⦃ res => res = if r.at.val = b.length then .Ok () else .Err r.refusal ⦄ := by
  unfold pack.Reader.done
  dsimp only
  split_ifs <;> first | exact (spec_ok _).2 rfl | scalar_tac

/-! ## Strings and packed vectors -/
@[step] theorem pack_join_spec (a b : Slice U8) (h : a.length + b.length ≤ Usize.max) :
    pack.join a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold pack.join
  simp only [Slice.length] at h
  step*
  all_goals simp_all
/-- The `count` polynomials with which b starts, at `bits` bits a value. -/
@[step] theorem pack_take_spec (b : Slice U8) (bits : U32) (count : Usize) (hb : 0 < bits.val ∧ bits.val ≤ 25)
    (h : 32 * bits.val * count.val ≤ b.length) : pack.take b bits count ⦃ v => v.val.length = count.val ∧
      (∀ i < 256 * count.val, coef v.val i = (streamOf (bytes b.val)).field 0 bits.val i) ∧ In 0 (2 ^ bits.val) v.val ⦄ := by
  unfold pack.take pack.take_loop
  refine spec_bind (zeros_eq count) fun o ho => ?_
  step as ⟨w, hw⟩
  step as ⟨len, hlen⟩
  have hlen : len.val = 32 * bits.val := by rw [hlen, hw]; simp
  simp only [Slice.length] at h
  refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => ∀ k < 256,
    co1 u k = (streamOf (bytes b.val)).field 0 bits.val (256 * l + k)) _ _ o (by simp) (by simp [ho]) ?_ ?_) ?_
  · intro l it it' x _ hl e h1 _ _
    unfold pack.take_loop.body
    simp only [e, bind_tc_ok]
    have m : len.val * (l.val + 1) ≤ len.val * count.val := Nat.mul_le_mul_left _ hl
    have m' : len.val * (l.val + 1) = len.val * l.val + len.val := by ring
    rw [← hlen] at h
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    rw [hj] at hk
    step as ⟨s, hs, hs'⟩
    have ls : s.val.length = 32 * bits.val := by scalar_tac
    refine spec_bind (take_poly_spec s bits hb ls) fun a ha => ?_
    step as ⟨y, back, _, hback⟩
    refine ⟨_, a, fun c hc => ?_, by simp [hback], rfl⟩
    rw [ha c hc, ← field_number (n := 32) hb.2 _ (by rw [Rust.bytes_length, ls, mul_comm]) hc,
      field_congr (o' := streamOf (bytes b.val)) (a' := len.val * l.val) (n := 32) hb.2 hc fun p hp => ?_]
    · simp only [Stream.field, hlen, show bits.val * (256 * l.val + c) = 8 * (32 * bits.val * l.val) + bits.val * c by ring,
        Nat.mul_add_div, Nat.mul_add_mod, zero_add, show 0 < 8 by norm_num]
    · simp only [streamOf, hs, List.slice, bytes_take, bytes_drop, zero_add, hi, hk, List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  · intro it it' x e
    unfold pack.take_loop.body
    simp [e]
  · rintro v ⟨h1, h2, -⟩
    have lv : v.val.length = count.val := by simpa [ho] using h1
    have c := (coef_all (P := fun i x => x = ((streamOf (bytes b.val)).field 0 bits.val i : ℕ))).2 fun l hl => h2 l (by simp) hl
    refine ⟨lv, c, in_iff.2 fun i hi => ?_⟩
    rw [c i (lv ▸ hi)]
    exact ⟨by positivity, by exact_mod_cast field_lt ..⟩
/-- Appends the low `bits` bits of each value, as the two's complement gives them. -/
@[step] theorem pack_put_spec (out : alloc.vec.Vec U8) (v : Slice Poly) (bits : U32) (hb : 0 < bits.val ∧ bits.val ≤ 32)
    (h : out.length + 32 * bits.val * v.length ≤ Usize.max) : pack.put out v bits ⦃ r =>
      bytes r.val = bytes out.val ++ bitPack bits.val (fun i : Fin (v.length * 256) => (coef v.val i % 2 ^ bits.val).toNat) ⦄ := by
  unfold pack.put pack.put_loop
  simp only [Slice.length, alloc.vec.Vec.length] at h
  refine index_loop _ (fun l (o : alloc.vec.Vec U8) => ∃ w, bytes o.val = bytes out.val ++ w ∧ w.length = 32 * bits.val * l ∧
    Rust.number w = joined bits.val (fun i => (coef v.val i % 2 ^ bits.val).toNat) (256 * l)) _ _ _ _ (by simp)
    ⟨[], by simp, by simp, by simp [joined]⟩ ?_ ?_
  · rintro l it it' o hl e ⟨w, h0, h1, h2⟩
    have hl : l.val < v.val.length := by simpa using hl
    unfold pack.put_loop.body
    simp only [e, bind_tc_ok]
    have m : 32 * bits.val * (l.val + 1) ≤ 32 * bits.val * v.val.length := Nat.mul_le_mul_left _ hl
    have lw : o.val.length = out.val.length + w.length := by simpa using congrArg List.length h0
    refine spec_bind (slice_index v l hl) fun a ha => spec_bind (put_poly_spec o a bits hb (by rw [mul_add] at m; omega)) ?_
    rintro r ⟨y, g0, g1, g2⟩
    refine (spec_ok _).2 ⟨_, rfl, w ++ y, by rw [g0, h0, List.append_assoc], by rw [List.length_append, h1, g1]; ring, ?_⟩
    rw [number_append, h2, g2, h1, mul_add 256, mul_one, joined_add, pow256,
      show 8 * (32 * bits.val * l.val) = bits.val * (256 * l.val) by ring]
    rw [joined_congr (m := 256) (v := fun k => (co1 a k % 2 ^ bits.val).toNat) (w := fun k => (coef v.val (256 * l.val + k) % 2 ^ bits.val).toNat) fun k hk => by rw [coef_at _ _ hk, ha]]
  · rintro it it' o e ⟨w, h0, h1, h2⟩
    unfold pack.put_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h0]
    refine congrArg (bytes out.val ++ ·) (eq_bitPack _ (fun i => (coef v.val i % 2 ^ bits.val).toNat) (fun _ => rfl) w ?_ ?_)
    · rw [h1, show v.len.val = v.val.length by simp, Slice.length,
        show v.val.length * 256 * bits.val = 8 * (32 * bits.val * v.val.length) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    · rw [h2, show v.len.val = v.val.length by simp, Slice.length, mul_comm]
theorem put_wide (out : alloc.vec.Vec U8) (v : Slice Poly) {x : Vec 8 Fq} (hv : IsVq 8 v.val x)
    (h : out.length + 5888 ≤ Usize.max) : pack.put out v 23#u32 ⦃ r => bytes r.val = bytes out.val ++ wide (Wide.of x) ⦄ := by
  refine spec_mono (pack_put_spec out v _ (by simp) (by simp [hv.1]; scalar_tac)) fun r hr => ?_
  refine hr.trans (congrArg (bytes out.val ++ ·) (bitPack_congr (b := 23) (m := 8) hv.1 fun i => ?_))
  have := in_iff.1 hv.2.1 i (by have := i.isLt; rw [hv.1]; omega)
  have e : (x i).val = (coef v.val i).toNat := by
    rw [← hv.2.2, vq]
    have := ZMod.val_intCast (n := q) (coef v.val i)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this; omega
  simp only [Wide.of, Fin.val_ofNat, Fin.val_cast, e, show (23#u32).val = 23 from rfl]
  rw [show ((q : ℕ) : ℤ) = 8380417 by norm_num [q]] at this
  omega
@[step] theorem pack_below_spec (v : Slice Poly) (bound : I32) :
    pack.below v bound ⦃ r => r = decide (∀ i < 256 * v.length, coef v.val i < bound.val) ⦄ := by
  unfold pack.below pack.below_loop
  refine spec_mono (all_loop _ (fun l => ∀ k < 256, co1 v.val[l]! k < bound.val) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' x _ hi e
    unfold pack.below_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index v i (by simpa using hi)) fun y hy => spec_bind (below_poly_spec y bound) fun c hc =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hc, hy]
  · intro it it' x e
    unfold pack.below_loop.body
    simp [e]
  · rw [Bool.eq_iff_iff, hr, decide_eq_true_iff, coef_all (P := fun _ x => x < bound.val)]
    simp
theorem number_set (l : Bytes) (j : ℕ) (hj : j < l.length) (u : Fin 256) (d : ℕ) (h : u.val = l[j].val + d) :
    Rust.number (l.set j u) = Rust.number l + 256 ^ j * d := by
  conv_rhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  rw [List.set_eq_take_append_cons_drop, if_pos hj, number_append, number_append, number_cons, number_cons, h, List.length_take,
    min_eq_left hj.le]
  ring
theorem le_of_number (x : Bytes) : Rust.le x.length (Rust.number x) = x :=
  List.ext_getElem (by simp) fun j _ h => Fin.ext (by simp [Rust.le, ← number_byte x j h])
@[step] theorem pack_put_codes_spec (codes : Slice U8) (bits : Usize) (hb : bits.val = 1 ∨ bits.val = 2)
    (hc : ∀ x ∈ codes.val, x.val < 2 ^ bits.val) (hl : 2 * codes.length + 7 ≤ Usize.max) : pack.put_codes codes bits
    ⦃ r => bytes r.val = Rust.le ((bits.val * codes.length + 7) / 8) (∑ k < codes.length, (codes.val[k]!).val * 2 ^ (bits.val * k)) ⦄ := by
  unfold pack.put_codes pack.put_codes_loop
  simp only [Slice.length] at hl ⊢
  step as ⟨n, hn⟩
  · rcases hb with e | e <;> scalar_tac
  step as ⟨m, hm⟩
  step as ⟨o, ho, ho'⟩
  have hm : m.val = (bits.val * codes.val.length + 7) / 8 := by rw [hm, hn]; simp
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length = m.val ∧
    Rust.number (bytes x.val) = joined bits.val (fun k => (codes.val[k]!).val) k) _ _ _ _ (by simp) ⟨by simp [ho], ?_⟩ ?_ ?_
  · rw [ho, show bytes (List.replicate m.val 0#u8) = [] ++ List.replicate m.val 0 by simp only [bytes, List.map_replicate]; rfl, number_zeros]; rfl
  · rintro k it it' x hk e ⟨h1, h2⟩
    have hk : k.val < codes.val.length := by simpa using hk
    have sm := joined_lt (b := bits.val) (m := k.val) (w := fun k => (codes.val[k]!).val) fun i hi => hc _ (get_mem (by omega))
    have c := hc _ (get_mem hk)
    unfold pack.put_codes_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index codes k hk) fun y hy => ?_
    step as ⟨i1, e1⟩
    · rcases hb with e | e <;> scalar_tac
    step as ⟨i2, e2⟩
    step as ⟨i3, e3, _⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have lt : i5.val < x.val.length := by rcases hb with e | e <;> rw [e] at hm e4 <;> omega
    step as ⟨i6, back, e6, hback⟩
    step as ⟨i7, e7, _⟩
    refine ⟨_, rfl, by simp [hback, h1], ?_⟩
    have s8 : i2.val + bits.val ≤ 8 := by rcases hb with e | e <;> rw [e] at e1 <;> omega
    have p : 2 ^ (i2.val + bits.val) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) s8
    have q := shift_lt (held := i2.val) (hy ▸ c : y.val < 2 ^ bits.val)
    rw [Nat.mod_eq_of_lt (by simp only [U8.size, U8.numBits, UScalarTy.numBits]; omega), Nat.shiftLeft_eq] at e3
    have split : bits.val * k.val = 8 * i5.val + i2.val := by omega
    have low : i6.val < 2 ^ i2.val := by
      have := number_byte (bytes x.val) i5.val (by simpa using lt)
      simp only [bytes, List.getElem_map, byte_val] at this
      rw [e6, ← this]
      refine (Nat.mod_le _ _).trans_lt ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_)
      rw [pow256, ← pow_add, add_comm, ← split]; exact h2 ▸ sm
    have : bytes (back i7).val = (bytes x.val).set i5.val (byte i7) := by simp [hback, bytes, List.map_set]
    rw [this, number_set _ _ (by simpa using lt) _ (y.val * 2 ^ i2.val) (by simp [bytes, e7, or_high low e3, ← e6]), h2, joined_succ,
      split, pow_add, pow256, hy]
    ring
  · rintro it it' x e ⟨h1, h2⟩
    unfold pack.put_codes_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← le_of_number (bytes x.val), Rust.bytes_length, h1, hm, h2, joined, Nat.Iio_eq_range]
    simp
/-- Adds sign times x to acc mod 2^bits. -/
@[step] theorem pack_add_wrapped_spec (sign : I32) (x acc : Slice Poly) (bits : U32) (hb : bits.val < 31)
    (hl : x.length = acc.length) : pack.add_wrapped sign x bits acc ⦃ r => r.length = acc.length ∧
      ∀ i < 256 * acc.length, coef r.val i = (coef acc.val i + sign.val * coef x.val i) % 2 ^ bits.val ⦄ := by
  unfold pack.add_wrapped pack.add_wrapped_loop
  simp only [Slice.length] at hl ⊢
  refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => ∀ k < 256,
    co1 u k = (co1 acc.val[l]! k + sign.val * co1 x.val[l]! k) % 2 ^ bits.val) _ _ acc (by simp) (by simp [hl]) ?_ ?_) ?_
  · intro l it it' s _ hi e h1 _ h2
    have hi : l.val < x.val.length := by simpa using hi
    unfold pack.add_wrapped_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index x l hi) fun a ha => ?_
    step as ⟨y, back, hy, hback⟩
    refine spec_bind (wrap_poly_spec sign a y bits hb) fun z hz => (spec_ok _).2 ⟨_, z, ?_, by simp [hback], rfl⟩
    rw [← h2 _ (.inr le_rfl), getElem!_pos s.val _ (by omega), ← hy, ← ha]; exact hz
  · intro it it' s e
    unfold pack.add_wrapped_loop.body
    simp [e]
  · rintro r ⟨h1, h2, -⟩
    refine ⟨h1, fun i hi => ?_⟩
    exact h2 (i / 256) (by simp) (by simp; omega) (i % 256) (by omega)

/-! ## The reader's two decoders -/
/-- count vectors of 256 values of 23 bits, each below q. -/
@[step] theorem reader_mod_q_spec (r : pack.Reader) (b : Slice U8) (count : Usize) (h : r.at.val ≤ b.length) (hc : 736 * count.val ≤ Usize.max) :
    pack.Reader.mod_q r b count ⦃ res r' => r'.refusal = r.refusal ∧
      if 736 * count.val ≤ b.length - r.at.val then r'.at.val = r.at.val + 736 * count.val ∧
        let o := streamOf ((bytes b.val).drop r.at.val)
        if ∀ i < 256 * count.val, o.field 0 23 i < q then
          ∃ v, res = .Ok v ∧ v.val.length = count.val ∧ (∀ i < 256 * count.val, coef v.val i = o.field 0 23 i) ∧ Red v.val
        else res = .Err r.refusal
      else res = .Err r.refusal ∧ r'.at = r.at ⦄ := by
  unfold pack.Reader.mod_q
  step as ⟨n, hn⟩
  step as ⟨res, r', h1, h2⟩
  rw [hn] at h2
  by_cases c : 736 * count.val ≤ b.length - r.at.val
  · rw [if_pos c] at h2
    obtain ⟨rfl, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok, if_pos c]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨s, hs, hs'⟩
    step as ⟨v, h4, h5, h6⟩
    · scalar_tac
    have f : ∀ k < 256 * count.val, coef v.val k = (streamOf ((bytes b.val).drop r.at.val)).field 0 23 k := fun k hk => by
      rw [h5 k hk, field_congr (n := 32 * count.val) (by norm_num) (by omega) fun p hp => ?_]
      simp only [streamOf, hs, List.slice, bytes_take, bytes_drop, zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (by omega)]
    step as ⟨y, hy⟩
    have hq : fips.Q.val = q := by unfold fips.Q; rfl
    simp only [deref_val, Slice.length, h4, hq] at hy
    have iff : y = true ↔ ∀ k < 256 * count.val, (streamOf ((bytes b.val).drop r.at.val)).field 0 23 k < q := by
      rw [hy, decide_eq_true_iff]
      exact forall₂_congr fun k hk => by rw [f k hk]; exact Int.ofNat_lt
    split
    · have g := iff.1 ‹_›
      refine (spec_ok _).2 ⟨h1, h3, ?_⟩
      rw [if_pos g]
      refine ⟨_, rfl, h4, f, in_iff.2 fun k hk => ?_⟩
      rw [f k (h4 ▸ hk)]
      exact ⟨by positivity, by exact_mod_cast g k (h4 ▸ hk)⟩
    · refine (spec_ok _).2 ⟨h1, h3, ?_⟩
      rw [if_neg (mt iff.2 ‹_›), h1]
  · rw [if_neg c] at h2
    obtain ⟨rfl, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok, if_neg c]
    exact (spec_ok _).2 ⟨h1, rfl, h3⟩
theorem codes_loop_spec (bits count : Usize) (v : alloc.vec.Vec U8) (hb : bits.val = 1 ∨ bits.val = 2) (hc : count.val < 2 ^ 30)
    (hv : v.val.length = (bits.val * count.val + 7) / 8) : pack.Reader.codes_loop ⟨0#usize, count⟩ bits v (alloc.vec.Vec.new U8)
    ⦃ o => nats o.val = (List.range count.val).map fun k => Rust.number (bytes v.val) / 2 ^ (bits.val * k) % 2 ^ bits.val ⦄ := by
  unfold pack.Reader.codes_loop
  refine index_loop _ (fun m (o : alloc.vec.Vec U8) => nats o.val = (List.range m).map fun k =>
    Rust.number (bytes v.val) / 2 ^ (bits.val * k) % 2 ^ bits.val) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro k it it' o hk e h
    have lo : o.val.length = k.val := by simpa using congrArg List.length h
    unfold pack.Reader.codes_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, e0⟩
    · rcases hb with e | e <;> scalar_tac
    step as ⟨i1, e1⟩
    have lt : i1.val < v.val.length := by rcases hb with e | e <;> rw [e] at hv e0 <;> omega
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5, _⟩
    step as ⟨i6, e6, _⟩
    · rcases hb with e | e <;> scalar_tac
    have e6 : i6.val = 2 ^ bits.val := by rcases hb with e | e <;> rw [e6, e] <;> simp [U8.size, U8.numBits]
    have : 0 < 2 ^ bits.val := by positivity
    step as ⟨i7, e7⟩
    step as ⟨i8, e8, _⟩
    step as ⟨o', e9⟩
    refine ⟨_, rfl, ?_⟩
    rw [e9, nats_append, h, List.range_succ, List.map_append]
    congr 1
    have s8 : i4.val + bits.val ≤ 8 := by rcases hb with e | e <;> rw [e] at e3 <;> omega
    have nb := number_byte (bytes v.val) i1.val (by simpa using lt)
    simp only [bytes, List.getElem_map, byte_val] at nb
    have byteDigit (N s b : ℕ) (h : s + b ≤ 8) : N % 256 / 2 ^ s % 2 ^ b = N / 2 ^ s % 2 ^ b := by
      rw [show 256 = 2 ^ s * 2 ^ (8 - s) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]; rfl, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
    simp only [nats, List.map_cons, List.map_nil, bytes]
    rw [e8, and_low (x := i5) (m := i7) (k := bits.val) (by omega), e5, e2, ← nb, Nat.shiftRight_eq_div_pow, byteDigit _ _ _ s8,
      show bits.val * k.val = 8 * i1.val + i4.val by omega, pow_add, ← pow256, Nat.div_div_eq_div_mul]
  · intro it it' o e h
    unfold pack.Reader.codes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- `count` values of `bits` bits each, low bits first, whose spare bits are zero. -/
@[step] theorem reader_codes_spec (r : pack.Reader) (b : Slice U8) (bits count : Usize) (h : r.at.val ≤ b.length)
    (hb : bits.val = 1 ∨ bits.val = 2) (hc : count.val < 2 ^ 30) :
    pack.Reader.codes r b bits count ⦃ res r' => r'.refusal = r.refusal ∧
      let len := (bits.val * count.val + 7) / 8
      if len ≤ b.length - r.at.val then r'.at.val = r.at.val + len ∧
        let x := (bytes b.val).drop r.at.val |>.take len
        if Rust.number x < 2 ^ (bits.val * count.val) then
          ∃ v, res = .Ok v ∧ nats v.val = (List.range count.val).map fun k => Rust.number x / 2 ^ (bits.val * k) % 2 ^ bits.val
        else res = .Err r.refusal
      else res = .Err r.refusal ∧ r'.at = r.at ⦄ := by
  unfold pack.Reader.codes
  step as ⟨n, hn⟩
  · rcases hb with e | e <;> scalar_tac
  step as ⟨m, hm⟩
  have hm : m.val = (bits.val * count.val + 7) / 8 := by rw [hm, hn]; simp
  step as ⟨res, r', h1, h2⟩
  rw [hm] at h2
  by_cases c : (bits.val * count.val + 7) / 8 ≤ b.length - r.at.val
  · rw [if_pos c] at h2
    obtain ⟨⟨v, rfl, hv⟩, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok, if_pos c]
    have lv : v.val.length = (bits.val * count.val + 7) / 8 := by rw [hv]; simp; omega
    refine spec_bind (codes_loop_spec bits count v hb hc lv) fun o ho => ?_
    have lo : o.val.length = count.val := by simpa using congrArg List.length ho
    have get : ∀ k < count.val, (o.val[k]!).val = Rust.number (bytes v.val) / 2 ^ (bits.val * k) % 2 ^ bits.val := fun k hk => by
      have := congrArg (·[k]?) ho
      simpa [nats, hk, lo] using this
    refine spec_bind (pack_put_codes_spec _ bits hb (fun x hx => ?_) (by simp [lo]; scalar_tac)) fun w hw => ?_
    · obtain ⟨k, hk, rfl⟩ := mem_get hx
      rw [deref_val] at hk ⊢
      rw [get k (lo ▸ hk)]; exact Nat.mod_lt _ (by positivity)
    have sum : ∑ k < count.val, (o.val[k]!).val * 2 ^ (bits.val * k) = Rust.number (bytes v.val) % 2 ^ (bits.val * count.val) := by
      rw [← joined_digits, joined, Nat.Iio_eq_range]
      exact Finset.sum_congr rfl fun k hk => by rw [get k (Finset.mem_range.1 hk)]
    simp only [deref_val, Slice.length, lo, sum] at hw
    step as ⟨y, hy⟩
    have iff : y = true ↔ Rust.number (bytes v.val) < 2 ^ (bits.val * count.val) := by
      rw [hy, decide_eq_true_iff, deref_val, deref_val, ← Rust.bytes_inj, hw]
      constructor
      · intro e
        have := congrArg Rust.number e
        rw [number_le] at this
        exact this ▸ (Nat.mod_le _ _).trans_lt (Nat.mod_lt _ (by positivity))
      · intro e
        rw [Nat.mod_eq_of_lt e, ← lv, ← Rust.bytes_length, le_of_number]
    rw [← bytes_drop, ← bytes_take, ← hv]
    split
    · refine (spec_ok _).2 ⟨h1, h3, ?_⟩
      rw [if_pos (iff.1 ‹_›)]; exact ⟨_, rfl, ho⟩
    · refine (spec_ok _).2 ⟨h1, h3, ?_⟩
      rw [if_neg (mt iff.2 ‹_›), h1]
  · rw [if_neg c] at h2
    obtain ⟨rfl, h3⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok, if_neg c]
    exact (spec_ok _).2 ⟨h1, rfl, h3⟩
end Rime.Mldsa87.MaskedForm.Tie
