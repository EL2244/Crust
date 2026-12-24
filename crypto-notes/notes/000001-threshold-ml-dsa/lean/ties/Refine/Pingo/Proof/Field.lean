import Refine.Pingo.Statement.Field
import Refine.Pingo.Proof.Field.Ring
import Refine.Mldsa.Proof.Wipe
/-! # The field of the check -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar ControlFlow field Fd

theorem Fd.canon_inj {a b : Fe} (ha : Canon a) (hb : Canon b) (h : fe a = fe b) : a = b :=
  whole_inj (by have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h; rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
theorem Fd.words_eq (a b : Std.Array U64 4#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [e', spec_ok, h, this]
@[step] theorem eq_spec (a b : Fe) (ha : Canon a) (hb : Canon b) : Fe.Insts.CoreCmpPartialEqFe.eq a b ⦃ r => (r = true ↔ fe a = fe b) ⦄ :=
  spec_mono (words_eq a b) fun _ h => h.trans ⟨fun e => e ▸ rfl, canon_inj ha hb⟩

@[step] theorem signed_spec (x : I128) : Fe.signed x ⦃ r => Is r x.val ⦄ := by
  unfold Fe.signed
  simp only [lift, bind_tc_ok]
  step as ⟨s, hs⟩
  step as ⟨m, hm⟩
  step as ⟨u, hu⟩
  rw [shr_sign x (k := 127) rfl] at hs
  have mk : Mask m (x.val < 0) := hm ▸ mask_of_sign hs .U64
  have vm := mk.val
  rw [shr_eq] at hu
  have v0 : ((IScalar.hcast .U64 x).val : ℤ) = x.val % 2 ^ 64 := by rw [IScalar.hcast_val_eq]; simp; omega
  have v1 : ((IScalar.hcast .U64 u).val : ℤ) = u.val % 2 ^ 64 := by rw [IScalar.hcast_val_eq]; simp; omega
  generalize IScalar.hcast .U64 x = w0 at v0
  generalize IScalar.hcast .U64 u = w1 at v1
  step with fold_spec _ 0#u64 (by simp) as ⟨a, ha⟩
  step as ⟨f, hf⟩
  have ia := is_mod ha
  refine spec_mono (sub_spec a f ia.1 hf.1) fun r hr => ?_
  have bx : -2 ^ 127 ≤ x.val ∧ x.val < 2 ^ 127 := x.hBounds
  have e : ((low [w0, w1, m, m] 4 : ℕ) : ℤ) = x.val + if x.val < 0 then 2 ^ 256 else 0 := by
    rw [low_four]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
    change m.val = if _ then 18446744073709551615 else 0 at vm
    split_ifs at vm ⊢ <;> omega
  have e' := congrArg (Int.cast : ℤ → F) e
  rw [ia.2, hf.2, mk.and_right] at hr
  convert hr using 1
  change _ = ((low [w0, w1, m, m] 4 + 2 ^ 256 * 0 : ℕ) : F) - _
  rw [Int.cast_natCast] at e'
  rw [mul_zero, add_zero, e']
  split_ifs
  · rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, two256]; simp
  · simp

theorem Fd.of_words_low (w : Std.Array U64 4#usize) : Fe.of_words w ⦃ r => low r.val 4 = low w.val 4 % 2 ^ 255 % prime ⦄ := by
  unfold Fe.of_words
  simp only [lift, bind_tc_ok]
  step with half_spec as ⟨m, hm⟩
  step as ⟨u, hu⟩
  step as ⟨y, hy⟩
  have vy := low_clear w u m (hu.trans (bang ..)) hm
  rw [← hy] at vy
  step with once_spec y (by unfold prime; omega) as ⟨r, hr⟩
  rw [hr, vy]
@[step] theorem of_words_spec (w : Std.Array U64 4#usize) : Fe.of_words w ⦃ r => Is r (whole w % 2 ^ 255 : ℕ) ⦄ :=
  spec_mono (of_words_low w) fun r hr => by rw [whole_eq]; exact is_mod hr

theorem Fd.number_snoc (x : Bytes) (b : Fin 256) : number (x ++ [b]) = number x + b.val * 2 ^ (8 * x.length) := by
  induction x with
  | nil => simp [number]
  | cons a x ih => rw [List.cons_append, number_cons, ih, number_cons, List.length_cons, mul_add 8, pow_add]; ring
theorem Fd.words_low (b : Std.Array U8 32#usize) : field.words b ⦃ w => low w.val 4 = number (bytes b.val) ⦄ := by
  unfold field.words words_loop
  refine index_loop _ (fun k w => low w.val 4 = number ((bytes b.val).take k) ∧ (∀ j, k ≤ 8 * j → (w.val[j]!).val = 0) ∧
    (w.val[k / 8]!).val < 2 ^ (8 * (k % 8))) _ _ _ _ (by simp) ⟨low_zeros _ _, fun j _ => zero_bang _ j, by rw [zero_bang]; positivity⟩ ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2, h3⟩
    have hi : i.val < 32 := by simpa using hi
    simp only [words_loop.body, e, lift, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨s, hs⟩
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨w', hw⟩
    have bx : x.val < 2 ^ 8 := x.hBounds
    have b1 : x.val * 2 ^ (8 * (i.val % 8)) + 2 ^ (8 * (i.val % 8)) ≤ 2 ^ (8 * (i.val % 8 + 1)) := by
      rw [mul_add 8, pow_add, ← Nat.succ_mul, mul_comm]; exact Nat.mul_le_mul_left _ bx
    have b2 : 2 ^ (8 * (i.val % 8 + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have vs : s.val = x.val * 2 ^ (8 * (i.val % 8)) := by
      rw [hs, Nat.shiftLeft_eq, hq, hp, U8.cast_U64_val_eq]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; have := Nat.one_le_two_pow (n := 8 * (i.val % 8)); omega)
    rw [bang, hj] at hu
    rw [← hu] at h3
    have vo := or_high h3 vs
    have h4 := low_update w.val (u ||| s) (show i.val / 8 < 4 by omega) (by simp; omega)
    have hw : w'.val = w.val.set (i.val / 8) (u ||| s) := by rw [hw, Array.set_val_eq, hj]
    refine ⟨_, rfl, ?_, fun n hn => ?_, ?_⟩
    · rw [hw, List.take_succ_eq_append_getElem (by simpa using hi), number_snoc, ← h1]
      rw [← hu, vo] at h4
      have e1 : ((bytes b.val)[i.val]'(by simpa using hi)).val = x.val := by simp [bytes, hx]
      have e2 : 2 ^ (8 * ((bytes b.val).take i.val).length) = 2 ^ (8 * (i.val % 8)) * 2 ^ (64 * (i.val / 8)) := by
        rw [← pow_add]; congr 1; simp; omega
      rw [e1, e2]; nlinarith
    · rw [hw, set_ne _ _ (by omega), h2 n (by omega)]
    · rw [hw]
      by_cases c : (i.val + 1) % 8 = 0
      · rw [set_ne _ _ (by omega), h2 _ (by omega)]; positivity
      · rw [show (i.val + 1) / 8 = i.val / 8 by omega, set_eq _ _ (by simp; omega), vo, show (i.val + 1) % 8 = i.val % 8 + 1 by omega]
        omega
  · rintro it it' w e ⟨h, -⟩
    simp only [words_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [h, List.take_of_length_le (by simp)]⟩
theorem Fd.number_ofFn {n : ℕ} (f : Fin n → Fin 256) : number (List.ofFn f) = ∑ i, (f i).val * 256 ^ i.val := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    rw [List.ofFn_succ, number_cons, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
@[step] theorem of_stream_spec (b : Std.Array U8 32#usize) : Fe.of_stream b ⦃ r => Is r (Folding.fe (fixed 32 b.val)) ⦄ := by
  unfold Fe.of_stream
  step with words_low b as ⟨w, hw⟩
  refine spec_mono (of_words_low w) fun r hr => ?_
  rw [Folding.fe, ← number_ofFn, ofFn_fixed 32 _ (by simp), ← hw]
  exact is_mod hr
@[step] theorem decode_spec (b : Std.Array U8 32#usize) : Fe.decode b ⦃ r => r.map fe = getF (bytes b.val) ∧ ∀ x ∈ r, Canon x ⦄ := by
  unfold Fe.decode
  step with words_low b as ⟨w, hw⟩
  step with of_words_low w as ⟨x, hx⟩
  step with words_eq x w as ⟨c, hc⟩
  have lt := (is_mod hx).1
  rw [getF, ← hw]
  split
  · obtain rfl := hc.1 ‹_›
    rw [if_pos ((canon_iff _).1 lt)]
    simpa [fe_eq] using lt
  · rename_i h
    rw [if_neg fun h' => h (hc.2 (whole_inj (by rw [whole_eq, whole_eq, hx]; unfold prime at *; omega)))]
    simp

theorem Fd.le_add (m n k : ℕ) : le (m + n) k = le m k ++ le n (k / 256 ^ m) := by
  simp [le, List.range_add, Function.comp_def, Nat.div_div_eq_div_mul, pow_add]
theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => simp [le]
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (Nat.mod_mul_right_mod _ _ _)
@[step] theorem encode_spec (a : Fe) (ha : Canon a) : Fe.encode a ⦃ r => bytes r.val = putF (fe a) ⦄ := by
  unfold Fe.encode Fe.encode_loop
  refine index_loop _ (fun k s => s.1 = a ∧ (bytes s.2.val).take (8 * k) = le (8 * k) (low a.val 4)) _ _ _ _ (by simp)
    ⟨rfl, by simp [le]⟩ ?_ ?_
  · rintro i it it' ⟨a', o⟩ hi e ⟨e0, h⟩
    obtain rfl : a = a' := e0.symm
    have hi : i.val < 4 := by simpa using hi
    simp only [Fe.encode_loop.body, e, lift, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨t, ht⟩
    step as ⟨s, back, hs, hb, hk⟩
    step as ⟨u, hu⟩
    step as ⟨s2, h2⟩
    refine ⟨_, rfl, rfl, ?_⟩
    dsimp only at h ⊢
    have e1 : le 8 (low a.val 4 / 256 ^ (8 * i.val)) = le 8 u.val := by
      rw [← le_mod, hu, bang, low_four]
      have a0 := lt64 a.val[0]!; have a1 := lt64 a.val[1]!; have a2 := lt64 a.val[2]!; have a3 := lt64 a.val[3]!
      congr 1
      generalize i.val = k at hi
      interval_cases k <;> omega
    have l2 : s2.val.length = 8 := by rw [h2]; simp
    rw [mul_add, le_add, mul_one, e1, ← h, ← u64_to_le, ← bytes_take, ← bytes_take, ← bytes_append, hk, hp, List.setSlice!,
      show min s2.val.length (o.val.length - 8 * i.val) = 8 by simp; omega, List.take_of_length_le (l := s2.val) (by omega),
      List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega), h2, to_slice_val]
  · rintro it it' ⟨_, o⟩ e ⟨-, h⟩
    simp only [Fe.encode_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at h
    rw [h, putF, fe, ZMod.val_natCast, Nat.mod_eq_of_lt ha, whole_eq]; rfl
@[step] theorem words_spec (a : Fe) : Fe.words a ⦃ r => r = a ⦄ := (spec_ok _).2 rfl
theorem wipe_spec (a : Fe) : ∃ r, Fe.Insts.ZeroizeZeroize.zeroize a = ok r := by
  obtain ⟨b, hb⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket pingo.U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) a
  exact ⟨b, by simp [Fe.Insts.ZeroizeZeroize.zeroize, hb]⟩

abbrev Fd.Down := core.iter.adapters.rev.Rev (core.ops.range.Range I32)
abbrev Fd.down (it : Down) := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32) it
/-- A loop from n - 1 down to 0. I k s holds when k turns are left. -/
theorem down_loop {σ β : Type} (body : Down × σ → Result (ControlFlow (Down × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop) (n : I32) (s : σ)
    (hn : 0 ≤ n.val) (h0 : I n.val.toNat s)
    (hs : ∀ (i : I32) (k : ℕ) it it' s, i.val = k → k < n.val → down it = ok (some i, it') → I (k + 1) s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I k s' ⦄)
    (hd : ∀ it it' s, down it = ok (none, it') → I 0 s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨⟨0#i32, n⟩⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun s => s.1.iter.end.val.toNat)
    (fun s => s.1.iter.start.val = 0 ∧ 0 ≤ s.1.iter.end.val ∧ s.1.iter.end.val ≤ n.val ∧ I s.1.iter.end.val.toNat s.2) _ _ _ ?_
    ⟨rfl, hn, le_rfl, h0⟩
  rintro ⟨⟨a, b⟩, r⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  by_cases h : a.val < b.val
  · have one : ((1#usize).val : ℤ) ≤ b.val := by simp; omega
    have e : ∃ i : I32, i.val = b.val - 1 ∧ down ⟨⟨a, b⟩⟩ = ok (some i, ⟨⟨a, i⟩⟩) := by
      simp only [down, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.IScalarStep,
        core.iter.range.IScalarStep.backward_checked, core.cmp.impls.PartialOrdI32.lt, bind_tc_ok, h, decide_true, if_true,
        dif_pos one]
      exact ⟨_, by simp, rfl⟩
    obtain ⟨i, e1, e2⟩ := e
    refine spec_mono (hs i i.val.toNat _ _ r (by omega) (by omega) e2 (by rwa [show i.val.toNat + 1 = b.val.toNat by omega])) ?_
    rintro _ ⟨s', rfl, h5⟩
    exact ⟨⟨h1, by show 0 ≤ i.val; omega, by show i.val ≤ n.val; omega, h5⟩, by show i.val.toNat < b.val.toNat; omega⟩
  · have e : down ⟨⟨a, b⟩⟩ = ok (none, ⟨⟨a, b⟩⟩) := by
      simp [down, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.IScalarStep,
        core.cmp.impls.PartialOrdI32.lt, h]
    refine spec_mono (hd _ _ r e (by rwa [show b.val.toNat = 0 by omega] at h4)) ?_
    rintro _ ⟨y, rfl, h5⟩
    exact h5

theorem Fd.exponent : ∀ k < 255, (prime - 2) / 2 ^ k = 2 * ((prime - 2) / 2 ^ (k + 1)) + if k = 2 ∨ k = 4 then 0 else 1 := by
  decide +kernel
@[step] theorem inverse_spec (a : Fe) : Fe.inverse a ⦃ r => Is r (fe a)⁻¹ ⦄ := by
  unfold Fe.inverse Fe.inverse_loop
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  refine down_loop _ (fun k o => Is o (fe a ^ ((prime - 2) / 2 ^ k))) _ _ _ (by simp) ?_ ?_ ?_
  · have : (prime - 2) / 2 ^ (255#i32).val.toNat = 0 := by decide +kernel
    rw [this, pow_zero]; exact one_is
  · intro i k it it' o hi hk e h
    have hk : k < 255 := by simp at hk; omega
    simp only [Fe.inverse_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    rw [h.2, ← pow_add, ← two_mul] at hy
    have two : (i != 2#i32) = true ↔ k ≠ 2 := by simp [IScalar.eq_equiv, hi]; omega
    have four : (i != 4#i32) = true ↔ k ≠ 4 := by simp [IScalar.eq_equiv, hi]; omega
    rw [exponent k hk]
    split
    · split
      · step as ⟨z, hz⟩
        refine ⟨_, rfl, ?_⟩
        rwa [if_neg (not_or.2 ⟨two.1 ‹_›, four.1 ‹_›⟩), pow_succ, ← hy.2]
      · rename_i c; exact (spec_ok _).2 ⟨_, rfl, by rwa [if_pos (.inr (not_not.1 (mt four.2 c)))]⟩
    · rename_i c; exact (spec_ok _).2 ⟨_, rfl, by rwa [if_pos (.inl (not_not.1 (mt two.2 c)))]⟩
  · intro it it' o e h
    simp only [Fe.inverse_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, h.1, h.2.trans ?_⟩
    rw [pow_zero, Nat.div_one]
    by_cases z : fe a = 0
    · rw [z, inv_zero, zero_pow (by unfold prime; norm_num)]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, show prime - 2 + 1 = prime - 1 by unfold prime; norm_num]
      exact ZMod.pow_card_sub_one_eq_one z

theorem arithmetic : Arithmetic :=
  ⟨fun a b ha hb => ⟨add_spec a b ha hb, sub_spec a b ha hb, mul_spec a b, neg_spec a ha, inverse_spec a, eq_spec a b ha hb⟩,
    zero_is, one_is, small_spec, signed_spec, of_words_spec, of_wide_spec, of_stream_spec, decode_spec, encode_spec⟩

end Refine.Pingo
