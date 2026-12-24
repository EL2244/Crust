import Refine.PingoHelped.Proof.Dealt.Words
/-! # The prime field and its extension -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Rust.Scalar ControlFlow Polynomial
open AdjoinRoot (of root)

instance p_ne_zero : NeZero p := ⟨by rw [p_val]; norm_num⟩
instance one_lt_p : Fact (1 < p) := ⟨by rw [p_val]; norm_num⟩
variable {a b : U128} {x y : Fp}
theorem IsFp.below (h : IsFp a x) : a.val < p := h.1
theorem IsFp.lt (h : IsFp a x) : a.val < 2 ^ 80 := h.below.trans (by rw [p_val]; norm_num)
theorem IsFp.val (h : IsFp a x) : x.val = a.val := by rw [← h.2, fpOf, ZMod.val_cast_of_lt h.1]
theorem IsFp.of_mod {r : U128} {n : ℕ} (h : r.val = n % p) : IsFp r n :=
  ⟨h ▸ Nat.mod_lt _ (NeZero.pos p), by rw [fpOf]; show ((r.val : ℕ) : Fp) = _; rw [h, ZMod.natCast_mod]⟩
theorem IsFp.eq (h : IsFp a x) (h' : IsFp b x) : a = b := UScalar.eq_of_val_eq (h.val.symm.trans h'.val)
theorem isFp_zero : IsFp fp.Fp.ZERO 0 := by unfold fp.Fp.ZERO; exact ⟨NeZero.pos p, by simp [fpOf]⟩
theorem isFp_one : IsFp fp.Fp.ONE 1 := by unfold fp.Fp.ONE; exact ⟨(Fact.out : 1 < p), by simp [fpOf]⟩
theorem putFp_length (x : Fp) : (putFp x).length = 10 := le_length ..

theorem add_spec (ha : IsFp a x) (hb : IsFp b y) : fp.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => IsFp r (x + y) ⦄ := by
  unfold fp.Fp.Insts.CoreOpsArithAddFpFp.add
  have := ha.lt; have := hb.lt; have := ha.below; have := hb.below
  simp only [lift, bind_tc_ok]
  step with P_spec as ⟨i, hi⟩
  have s := wadd (x := a) (y := b) (by omega)
  step with raise_sub (core.num.U128.wrapping_add a b) i (by omega) hi.le as ⟨r, hr⟩
  rw [← ha.2, ← hb.2, fpOf, fpOf, ← Nat.cast_add]
  refine .of_mod ?_
  show r.val = (a.val + b.val) % p
  rw [hr, s, hi, p_val] at *; split <;> omega
theorem sub_spec (ha : IsFp a x) (hb : IsFp b y) : fp.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => IsFp r (x - y) ⦄ := by
  unfold fp.Fp.Insts.CoreOpsArithSubFpFp.sub
  have := ha.lt; have h1 := ha.below; have h2 := hb.below
  simp only [lift, bind_tc_ok]
  step with raise_sub a b (by omega) h2.le as ⟨r, hr⟩
  refine ⟨by show r.val < p; rw [hr]; split <;> omega, ?_⟩
  rw [← ha.2, ← hb.2, fpOf, fpOf, fpOf, eq_sub_iff_add_eq, ← Nat.cast_add]
  show ((r.val + _ : ℕ) : Fp) = _
  rw [hr]; split
  · rw [Nat.sub_add_cancel ‹_›]
  · rw [Nat.sub_add_cancel (by omega)]; simp
theorem mul_spec (ha : IsFp a x) (hb : IsFp b y) : fp.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => IsFp r (x * y) ⦄ := by
  unfold fp.Fp.Insts.CoreOpsArithMulFpFp.mul
  step with wide_spec a b ha.lt hb.lt as ⟨w, _, hw⟩
  step with fold_spec as ⟨r, hr⟩
  rw [← ha.2, ← hb.2, fpOf, fpOf, ← hw]; exact .of_mod hr
theorem neg_spec (ha : IsFp a x) : fp.Fp.Insts.CoreOpsArithNegFp.neg a ⦃ r => IsFp r (-x) ⦄ := by
  unfold fp.Fp.Insts.CoreOpsArithNegFp.neg
  simpa using sub_spec isFp_zero ha
theorem small_spec (n : U64) : fp.Fp.small n ⦃ r => IsFp r n.val ⦄ := by
  unfold fp.Fp.small
  have : n.val < 2 ^ 64 := n.hBounds
  simp only [lift, bind_tc_ok, spec_ok]
  exact .of_mod (by rw [UScalar.cast_val_eq, p_val]; show _ % 2 ^ 128 = _; omega)
theorem value_spec (ha : IsFp a x) : fp.Fp.value a ⦃ r => r.val = x.val ∧ r.val < 2 ^ 80 ⦄ := (spec_ok _).2 ⟨ha.val.symm, ha.lt⟩
theorem signed_spec (n : I128) (h : |n.val| < 2 ^ 120) : fp.Fp.signed n ⦃ r => IsFp r n.val ⦄ := by
  unfold fp.Fp.signed
  simp only [lift, bind_tc_ok]
  step with P_spec as ⟨i, hi⟩
  step as ⟨j, hj, _⟩
  step with fold_spec as ⟨r, hr⟩
  have := abs_lt.1 h
  have e : (((core.num.U128.wrapping_add (IScalar.hcast .U128 n) j).val : ℕ) : ℤ) = n.val + p * 2 ^ 41 := by
    have c : (IScalar.hcast .U128 n).val = (n.val % 2 ^ 128).toNat := by rw [IScalar.hcast_val_eq]; rfl
    rw [hi, Nat.shiftLeft_eq, size128'] at hj
    rw [core.num.U128.wrapping_add_val_eq, size128, c]
    rw [p_val] at hj ⊢
    omega
  have : (n.val : Fp) = ((core.num.U128.wrapping_add (IScalar.hcast .U128 n) j).val : ℕ) := by
    rw [← Int.cast_natCast, e]; simp
  rw [this]; exact .of_mod hr
/-- A loose sum below a bound holds a residue. -/
def IsLoose (s : U128) (n : ℕ) (x : Fp) : Prop := s.val ≤ n * 2 ^ 88 ∧ (s.val : Fp) = x
theorem loose_of_spec (ha : IsFp a x) : fp.Loose.of a ⦃ r => IsLoose r 1 x ⦄ := (spec_ok _).2 ⟨by have := ha.lt; omega, ha.2⟩
theorem loose_with_spec {s n z} (hs : IsLoose s n z) (hn : n < 2 ^ 38) (ha : IsFp a x) (hb : IsFp b y) :
    fp.Loose.with s a b ⦃ r => IsLoose r (n + 1) (z + x * y) ⦄ := by
  unfold fp.Loose.with
  step with wide_spec a b ha.lt hb.lt as ⟨w, h1, hw⟩
  have := hs.1
  have e := wadd (x := s) (y := w) (by omega)
  simp only [lift, bind_tc_ok, spec_ok]
  exact ⟨by show (core.num.U128.wrapping_add s w).val ≤ _; omega, by
    show (((core.num.U128.wrapping_add s w).val : ℕ) : Fp) = _; rw [e, Nat.cast_add, hw, ← hs.2, ← ha.2, ← hb.2]; rfl⟩
theorem loose_reduce_spec {s n z} (hs : IsLoose s n z) : fp.Loose.reduce s ⦃ r => IsFp r z ⦄ := by
  unfold fp.Loose.reduce
  step with fold_spec as ⟨r, hr⟩
  rw [← hs.2]; exact .of_mod hr

theorem inverse_spec (ha : IsFp a x) : fp.Fp.inverse a ⦃ r => IsFp r (x ^ (p - 2)) ⦄ := by
  unfold fp.Fp.inverse fp.Fp.inverse_loop
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  refine loop.spec_decr_nat (fun s => s.1.iter.end.val.toNat)
    (fun s => s.1.iter.start.val = 0 ∧ 0 ≤ s.1.iter.end.val ∧ s.1.iter.end.val ≤ 80 ∧ IsFp s.2 (x ^ ((p - 2) / 2 ^ s.1.iter.end.val.toNat))) _ _ _ ?_
    ⟨rfl, by simp, by simp, by simpa [p_val] using isFp_one⟩
  rintro ⟨⟨u, v⟩, r⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  unfold fp.Fp.inverse_loop.body
  by_cases h : u.val < v.val
  · have one : ((1#usize).val : ℤ) ≤ v.val := by simp; omega
    obtain ⟨i, e1, e2⟩ : ∃ i : I32, i.val = v.val - 1 ∧ Glaze.Fx.down ⟨⟨u, v⟩⟩ = ok (some i, ⟨⟨u, i⟩⟩) := by
      simp only [Glaze.Fx.down, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.IScalarStep,
        core.iter.range.IScalarStep.backward_checked, core.cmp.impls.PartialOrdI32.lt, bind_tc_ok, h, decide_true, if_true, dif_pos one]
      exact ⟨_, by simp, rfl⟩
    simp only [Glaze.Fx.down] at e2
    simp only [e2, bind_tc_ok]
    step with mul_spec h4 h4 as ⟨o, ho⟩
    step with P_spec as ⟨q, hq⟩
    have := p_val
    step as ⟨q1, hq1⟩
    step as ⟨q2, hq2, _⟩
    simp only [lift, bind_tc_ok]
    have e : v.val.toNat = i.val.toNat + 1 := by omega
    have bit : (q2 &&& 1#u128).val = (p - 2) / 2 ^ i.val.toNat % 2 := by
      rw [and_low (k := 1) rfl, hq2, hq1, hq, Nat.shiftRight_eq_div_pow]; rfl
    have half : (p - 2) / 2 ^ i.val.toNat = 2 * ((p - 2) / 2 ^ v.val.toNat) + (p - 2) / 2 ^ i.val.toNat % 2 := by
      rw [e, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
    split
    · rename_i c
      step with mul_spec ho ha as ⟨o2, ho2⟩
      refine ⟨h1, by show 0 ≤ i.val; omega, by show i.val ≤ 80; omega, ?_, by show i.val.toNat < v.val.toNat; omega⟩
      show IsFp o2 (x ^ ((p - 2) / 2 ^ i.val.toNat))
      rw [half, ← bit, c]; convert ho2 using 1; simp [pow_succ, two_mul, pow_add]
    · rename_i c
      refine (spec_ok _).2 ⟨h1, by show 0 ≤ i.val; omega, by show i.val ≤ 80; omega, ?_, by show i.val.toNat < v.val.toNat; omega⟩
      show IsFp o (x ^ ((p - 2) / 2 ^ i.val.toNat))
      have : (p - 2) / 2 ^ i.val.toNat % 2 = 0 := by
        have : (q2 &&& 1#u128).val ≠ 1 := fun k => c (UScalar.eq_of_val_eq k)
        omega
      rw [half, this]; convert ho using 1; simp [two_mul, pow_add]
  · have e : Glaze.Fx.down ⟨⟨u, v⟩⟩ = ok (none, ⟨⟨u, v⟩⟩) := by
      simp [Glaze.Fx.down, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.IScalarStep, core.cmp.impls.PartialOrdI32.lt, h]
    simp only [Glaze.Fx.down] at e
    simp only [e, bind_tc_ok]
    simpa [show v.val.toNat = 0 by omega] using h4

theorem bytes_val : fp.BYTES.val = 10 := by simp [fp.BYTES]
theorem le_take (n m k : ℕ) : (le (n + m) k).take n = le n k := by
  induction n generalizing k with
  | zero => simp [le]
  | succ n ih => rw [Nat.add_right_comm, le_succ, le_succ, List.take_succ_cons, ih]
theorem encode_spec (ha : IsFp a x) (out : alloc.vec.Vec U8) (h : out.length + 10 ≤ Usize.max) :
    fp.Fp.encode a out ⦃ r => bytes r.val = bytes out.val ++ putFp x ⦄ := by
  unfold fp.Fp.encode
  have := bytes_val
  simp only [lift, bind_tc_ok]
  step as ⟨s, hs, _⟩
  step as ⟨r, hr⟩
  have e : bytes (core.num.U128.to_le_bytes a).val = le 16 a.val := by
    simpa [core.num.U128.to_le_bytes] using toLE_bytes 16 a.bv
  rw [hr, bytes_append, hs, putFp, ha.val, ← le_take 10 6, ← e, ← bytes_take]
  simp [this, List.slice]
/-- Ten bytes at the start of sixteen zeros. -/
theorem ten : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (Array.repeat 16#usize 0#u8) { «end» := fp.BYTES } ⦃ t back =>
    t.val.length = 10 ∧ ∀ s : Slice U8, s.val.length = 10 → (core.num.U128.from_le_bytes (back s)).val = number (bytes s.val) ⦄ := by
  have := bytes_val
  step as ⟨t, back, h1, h2, h3⟩
  refine ⟨h2.trans this, fun s hs => ?_⟩
  have e : (back s).val = s.val ++ List.replicate 6 0#u8 := by
    rw [h3, List.setSlice!]; simp [hs]
  rw [u128_from_le, e, bytes_append, ← number_zeros (bytes s.val) 6]; rfl
theorem getFp_rel {w : U128} {b : Bytes} (h : w.val = number b) : Option.Rel IsFp (if w.val < p then some w else none) (getFp b) := by
  unfold getFp; rw [← h]; split
  · exact .some ⟨‹_›, rfl⟩
  · exact .none
theorem decode_spec (b : Std.Array U8 10#usize) : fp.Fp.decode b ⦃ r => Option.Rel IsFp r (getFp (bytes b.val)) ⦄ := by
  unfold fp.Fp.decode
  refine spec_bind ten ?_
  rintro ⟨t, back⟩ ⟨h1, h2⟩
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  step as ⟨s, hs⟩
  step with P_spec as ⟨i, hi⟩
  subst hs
  have := getFp_rel (h2 b.to_slice (by simp))
  rw [Array.val_to_slice] at this
  split <;> rename_i c <;> simp only [UScalar.lt_equiv, hi] at c <;> simpa [c] using this
theorem of_word_spec (w : U128) : fp.Fp.of_word w ⦃ r => Option.Rel IsFp r (if w.val % 2 ^ 80 < p then some ((w.val % 2 ^ 80 : ℕ) : Fp) else none) ⦄ := by
  unfold fp.Fp.of_word
  step with LOW_spec as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step with P_spec as ⟨q, hq⟩
  step as ⟨j, hj, _⟩
  step as ⟨k, hk⟩
  step as ⟨c, hc⟩
  have e := and_low (x := w) hi
  have t : k.val = 1 ↔ w.val % 2 ^ 80 < p := by
    rw [hk, hj, core.num.U128.wrapping_sub_val_eq, size128, e, hq, Nat.shiftRight_eq_div_pow, p_val]; omega
  have t' : c = true ↔ w.val % 2 ^ 80 < p := by rw [hc, decide_eq_true_iff, ← t]; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  split <;> rename_i g <;> rw [t'] at g <;> simp only [g, if_true, if_false, spec_ok]
  · exact .some ⟨e ▸ g, by rw [← e]; rfl⟩
  · exact .none
theorem draw_runs {s f i} (h : Gives s f i) : Runs (fp.Fp.draw s) (drawFp f i) (Drew IsFp f) := by
  unfold fp.Fp.draw fp.Fp.draw_loop drawFp
  refine Runs.firstKept _ 10 getFp f (fun s j => Gives s f j) _ s i h fun s j hs => ?_
  unfold fp.Fp.draw_loop.body
  refine spec_bind ten ?_
  rintro ⟨t, back⟩ ⟨h1, h2⟩
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  step with Mldsa.squeeze_spec s t hs as ⟨s', w, e1, e2, e3⟩
  step with of_word_spec as ⟨o, ho⟩
  rw [h1] at e1 e2 e3
  have lt := number_lt (bytes w.val)
  rw [h2 w e1, Nat.mod_eq_of_lt (by simpa [e1] using lt), e2] at ho
  replace ho : Option.Rel IsFp o (getFp (read f j 10)) := ho
  generalize getFp (read f j 10) = y at ho ⊢
  rcases ho with g | _
  · exact (spec_ok _).2 ⟨_, rfl, g, e3⟩
  · exact (spec_ok _).2 ⟨_, rfl, e3⟩

/-! ## Lists of residues -/

theorem AreFp.length {l v} (h : AreFp l v) : l.length = v.length := h.length_eq
theorem AreFp.get {l v} (h : AreFp l v) (i : ℕ) (hi : i < l.length) : IsFp l[i] v[i]! := by
  rw [getElem!_pos v i (h.length ▸ hi)]; exact List.forall₂_iff_get.1 h |>.2 i hi _
theorem AreFp.snoc {l v} (h : AreFp l v) (ha : IsFp a x) : AreFp (l ++ [a]) (v ++ [x]) := List.rel_append h (.cons ha .nil)
theorem AreFp.take {l v} (h : AreFp l v) (n : ℕ) : AreFp (l.take n) (v.take n) := List.forall₂_take n h
theorem AreFp.drop {l v} (h : AreFp l v) (n : ℕ) : AreFp (l.drop n) (v.drop n) := List.forall₂_drop n h
theorem AreFp.index {s : Slice fp.Fp} {v} (h : AreFp s.val v) (i : Usize) (hi : i.val < s.length) : s.index_usize i ⦃ r => IsFp r v[i.val]! ⦄ := by
  step as ⟨r, hr⟩; exact hr ▸ h.get _ hi
theorem AreFp.vindex {s : alloc.vec.Vec fp.Fp} {v} (h : AreFp s.val v) (i : Usize) (hi : i.val < s.length) :
    s.index_usize i ⦃ r => IsFp r v[i.val]! ⦄ := by
  step as ⟨r, hr⟩; exact hr ▸ h.get _ hi
theorem prod_step {R : Type} [CommRing R] (g : ℕ → R) (j k : ℕ) : ∏ l ∈ (Finset.range (k + 1)).erase j, g l =
    (∏ l ∈ (Finset.range k).erase j, g l) * if k = j then 1 else g k := by
  rw [Finset.range_add_one]; split
  · subst k; simp [Finset.erase_insert_eq_erase]
  · rw [Finset.erase_insert_of_ne ‹_›, Finset.prod_insert (by simp), mul_comm]
theorem weights_spec (xs : Slice fp.Fp) {v} (h : AreFp xs.val v) (ha : IsFp a x) :
    fp.weights xs a ⦃ r => AreFp r.val ((List.range v.length).map (weight (p - 2) v x)) ⦄ := by
  unfold fp.weights fp.weights_loop0
  have l := h.length
  refine index_loop _ (fun k (o : alloc.vec.Vec fp.Fp) => AreFp o.val ((List.range k).map (weight (p - 2) v x))) _ _ _ _ (by simp) .nil ?_ ?_
  · intro j it it' o hj e ho
    have hj : j.val < xs.length := by simpa using hj
    simp only [fp.weights_loop0.body, e, bind_tc_ok, uncurry_apply_pair, fp.weights_loop0_loop0]
    refine spec_bind (index_loop _ (fun k (s : fp.Fp × fp.Fp) => IsFp s.1 (∏ l ∈ (Finset.range k).erase j.val, (x - v[l]!)) ∧
      IsFp s.2 (∏ l ∈ (Finset.range k).erase j.val, (v[j.val]! - v[l]!))) (fun s : fp.Fp × fp.Fp =>
      IsFp s.1 (∏ l ∈ (Finset.range v.length).erase j.val, (x - v[l]!)) ∧ IsFp s.2 (∏ l ∈ (Finset.range v.length).erase j.val, (v[j.val]! - v[l]!)))
      _ _ _ (by simp) ⟨by simpa using isFp_one, by simpa using isFp_one⟩ ?_ ?_) ?_
    · rintro k jt jt' ⟨u, w⟩ hk e ⟨h1, h2⟩
      have hk : k.val < xs.length := by simpa using hk
      simp only [fp.weights_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, prod_step]
      split
      · rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
        step with h.index k hk as ⟨f, hf⟩
        step with sub_spec ha hf as ⟨f1, hf1⟩
        step with mul_spec h1 hf1 as ⟨u1, hu⟩
        step with h.index j hj as ⟨f2, hf2⟩
        step with h.index k hk as ⟨f3, hf3⟩
        step with sub_spec hf2 hf3 as ⟨f4, hf4⟩
        step with mul_spec h2 hf4 as ⟨w1, hw⟩
        exact ⟨_, rfl, hu, hw⟩
      · rw [if_pos (by scalar_tac), if_pos (by scalar_tac), mul_one, mul_one]; exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
    · rintro jt jt' ⟨u, w⟩ e hs
      simp only [fp.weights_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [l] using hs⟩
    · rintro ⟨u, w⟩ ⟨h1, h2⟩
      simp only [uncurry_apply_pair]
      step with inverse_spec h2 as ⟨f, hf⟩
      step with mul_spec h1 hf as ⟨f1, hf1⟩
      have : o.val.length = j.val := by simpa using ho.length
      have := xs.property
      step as ⟨o1, ho1⟩
      exact ⟨_, rfl, by rw [ho1, List.range_succ, List.map_append, List.map_singleton, weight]; exact ho.snoc hf1⟩
  · intro it it' o e ho
    simp only [fp.weights_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [l] using ho⟩
theorem lagrange_spec (t j : Usize) (h : j.val < t.val) (ht : t.val < 2 ^ 32) : fp.lagrange t j ⦃ r => IsFp r (lagrangeP t.val j.val) ⦄ := by
  unfold fp.lagrange fp.lagrange_loop
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec fp.Fp) => AreFp o.val ((List.range k).map fun l => ((l + 1 : ℕ) : Fp)))
    (fun o : alloc.vec.Vec fp.Fp => AreFp o.val ((List.range t.val).map fun l => ((l + 1 : ℕ) : Fp))) _ _ _ (by simp) .nil ?_ ?_) fun xs hx => ?_
  · intro k it it' o hk e ho
    have : o.val.length = k.val := by simpa using ho.length
    have := @usize_big
    have c := usize_cast_u64 k
    simp only [fp.lagrange_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, hi⟩
    step with small_spec as ⟨f, hf⟩
    step as ⟨o1, ho1⟩
    exact ⟨_, rfl, by rw [ho1, List.range_succ, List.map_append]; exact ho.snoc (by rwa [hi, c] at hf)⟩
  · intro it it' o e ho
    simp only [fp.lagrange_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ho⟩
  · step with weights_spec xs.deref (by rwa [deref_val]) isFp_zero as ⟨w, hw⟩
    have := hw.length
    simp only [List.length_map, List.length_range] at this hw
    refine spec_mono (hw.vindex j (by simpa [this])) fun r hr => ?_
    rwa [getElem!_pos _ _ (by simpa), List.getElem_map, List.getElem_range] at hr

theorem residue_calls : Residues := fun hw => ⟨fun _ _ _ _ ha hb => ⟨add_spec ha hb, sub_spec ha hb, mul_spec ha hb, neg_spec ha,
  inverse_spec ha, fun out h => encode_spec ha out (by rw [hw.max]; omega)⟩, small_spec, signed_spec, decode_spec, fun _ _ _ => draw_runs, lagrange_spec⟩

/-! ## The extension -/

theorem cube : (root (X ^ 3 - 3 : Fp[X])) ^ 3 = 3 := by
  have := AdjoinRoot.eval₂_root (X ^ 3 - 3 : Fp[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_ofNat, sub_eq_zero] at this
  exact this
theorem ofK_inj {a b c a' b' c' : Fp} (h : ofK a b c = ofK a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have m : (X ^ 3 - 3 : Fp[X]).Monic := monic_X_pow_sub_C (3 : Fp) (by norm_num)
  have d : (X ^ 3 - 3 : Fp[X]).degree = 3 := degree_X_pow_sub_C (by norm_num) (3 : Fp)
  have z : AdjoinRoot.mk (X ^ 3 - 3 : Fp[X]) (C (a - a') + C (b - b') * X + C (c - c') * X ^ 2) = 0 := by
    rw [← sub_eq_zero] at h
    rw [← h]; simp only [ofK, map_add, map_mul, map_pow, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; ring
  have q : (C (a - a') + C (b - b') * X + C (c - c') * X ^ 2 : Fp[X]) = 0 := by
    by_contra ne
    refine AdjoinRoot.mk_ne_zero_of_degree_lt m ne ?_ z
    rw [d]; exact lt_of_le_of_lt (by compute_degree) (show (2 : WithBot ℕ) < 3 by decide)
  have e (n) := congrArg (coeff · n) q
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at e0 e1 e2
  simp only [← sub_eq_zero (a := a), ← sub_eq_zero (a := b), ← sub_eq_zero (a := c)]
  exact ⟨by simpa using e0, by simpa using e1, by simpa using e2⟩
theorem putK_ofK (a b c : Fp) : putK (ofK a b c) = putFp a ++ putFp b ++ putFp c := by
  obtain ⟨h1, h2, h3⟩ := ofK_inj (epsilon_spec (p := fun v : Fp × Fp × Fp => ofK v.1 v.2.1 v.2.2 = ofK a b c) ⟨(a, b, c), rfl⟩)
  simp only [putK, h1, h2, h3]
theorem putK_length (x : K) : (putK x).length = 30 := by simp [putK, putFp_length]
theorem IsK.mk {a b c : U128} {x y z} (ha : IsFp a x) (hb : IsFp b y) (hc : IsFp c z) {h} : IsK (Array.make 3#usize [a, b, c] h) (ofK x y z) :=
  ⟨[x, y, z], .cons ha (.cons hb (.cons hc .nil)), rfl⟩
theorem IsK.cases {e : Std.Array fp.Fp 3#usize} {v} (h : IsK e v) : ∃ (a b c : U128) (x y z : Fp), IsFp a x ∧ IsFp b y ∧ IsFp c z ∧ v = ofK x y z ∧
    e.val = [a, b, c] ∧ e.index_usize 0#usize = ok a ∧ e.index_usize 1#usize = ok b ∧ e.index_usize 2#usize = ok c := by
  obtain ⟨w, h, rfl⟩ := h
  obtain ⟨a, b, c, l⟩ := List.length_eq_three.1 (show e.val.length = 3 from e.property)
  replace h : AreFp [a, b, c] w := l ▸ h
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩
  exact ⟨a, b, c, _, _, _, h1, h2, h3, rfl, l, by simp [Array.index_usize, l], by simp [Array.index_usize, l], by simp [Array.index_usize, l]⟩
theorem isK_zero : IsK fp.Ext.ZERO 0 := by
  unfold fp.Ext.ZERO; exact ⟨[0, 0, 0], .cons isFp_zero (.cons isFp_zero (.cons isFp_zero .nil)), by simp [kAt, ofK]⟩
theorem isK_one : IsK fp.Ext.ONE 1 := by
  unfold fp.Ext.ONE; simpa [ofK] using IsK.mk isFp_one isFp_zero isFp_zero
variable {e g : fp.Ext} {u v : K}
theorem kadd_spec (he : IsK e u) (hg : IsK g v) : fp.Ext.Insts.CoreOpsArithAddExtExt.add e g ⦃ r => IsK r (u + v) ⦄ := by
  obtain ⟨a, b, c, x, y, z, h1, h2, h3, rfl, -, e1, e2, e3⟩ := he.cases
  obtain ⟨a', b', c', x', y', z', g1, g2, g3, rfl, -, f1, f2, f3⟩ := hg.cases
  simp only [fp.Ext.Insts.CoreOpsArithAddExtExt.add, e1, e2, e3, f1, f2, f3, bind_tc_ok]
  step with add_spec h1 g1 as ⟨_, k1⟩
  step with add_spec h2 g2 as ⟨_, k2⟩
  step with add_spec h3 g3 as ⟨_, k3⟩
  convert IsK.mk k1 k2 k3 using 1; simp only [ofK, map_add]; ring
theorem ksub_spec (he : IsK e u) (hg : IsK g v) : fp.Ext.Insts.CoreOpsArithSubExtExt.sub e g ⦃ r => IsK r (u - v) ⦄ := by
  obtain ⟨a, b, c, x, y, z, h1, h2, h3, rfl, -, e1, e2, e3⟩ := he.cases
  obtain ⟨a', b', c', x', y', z', g1, g2, g3, rfl, -, f1, f2, f3⟩ := hg.cases
  simp only [fp.Ext.Insts.CoreOpsArithSubExtExt.sub, e1, e2, e3, f1, f2, f3, bind_tc_ok]
  step with sub_spec h1 g1 as ⟨_, k1⟩
  step with sub_spec h2 g2 as ⟨_, k2⟩
  step with sub_spec h3 g3 as ⟨_, k3⟩
  convert IsK.mk k1 k2 k3 using 1; simp only [ofK, map_sub]; ring
theorem kneg_spec (he : IsK e u) : fp.Ext.Insts.CoreOpsArithNegExt.neg e ⦃ r => IsK r (-u) ⦄ := by
  unfold fp.Ext.Insts.CoreOpsArithNegExt.neg
  simpa using ksub_spec isK_zero he
theorem scale_spec (he : IsK e u) {d : U128} {w} (hd : IsFp d w) : fp.Ext.scale e d ⦃ r => IsK r (u * of _ w) ⦄ := by
  obtain ⟨a, b, c, x, y, z, h1, h2, h3, rfl, -, e1, e2, e3⟩ := he.cases
  simp only [fp.Ext.scale, e1, e2, e3, bind_tc_ok]
  step with mul_spec h1 hd as ⟨_, k1⟩
  step with mul_spec h2 hd as ⟨_, k2⟩
  step with mul_spec h3 hd as ⟨_, k3⟩
  convert IsK.mk k1 k2 k3 using 1; simp only [ofK, map_mul]; ring
theorem kmul_spec (he : IsK e u) (hg : IsK g v) : fp.Ext.Insts.CoreOpsArithMulExtExt.mul e g ⦃ r => IsK r (u * v) ⦄ := by
  obtain ⟨a, b, c, x, y, z, h1, h2, h3, rfl, -, e1, e2, e3⟩ := he.cases
  obtain ⟨a', b', c', x', y', z', g1, g2, g3, rfl, -, f1, f2, f3⟩ := hg.cases
  simp only [fp.Ext.Insts.CoreOpsArithMulExtExt.mul, e1, e2, e3, f1, f2, f3, bind_tc_ok]
  step with small_spec as ⟨t, ht⟩
  step with mul_spec h1 g1 as ⟨_, m1⟩
  step with mul_spec h2 g3 as ⟨_, m2⟩
  step with mul_spec h3 g2 as ⟨_, m3⟩
  step with add_spec m2 m3 as ⟨_, m4⟩
  step with mul_spec ht m4 as ⟨_, m5⟩
  step with add_spec m1 m5 as ⟨_, k1⟩
  step with mul_spec h1 g2 as ⟨_, n1⟩
  step with mul_spec h2 g1 as ⟨_, n2⟩
  step with add_spec n1 n2 as ⟨_, n3⟩
  step with mul_spec h3 g3 as ⟨_, n4⟩
  step with mul_spec ht n4 as ⟨_, n5⟩
  step with add_spec n3 n5 as ⟨_, k2⟩
  step with mul_spec h1 g3 as ⟨_, o1⟩
  step with mul_spec h2 g2 as ⟨_, o2⟩
  step with add_spec o1 o2 as ⟨_, o3⟩
  step with mul_spec h3 g1 as ⟨_, o4⟩
  step with add_spec o3 o4 as ⟨_, k3⟩
  convert IsK.mk k1 k2 k3 using 1
  simp only [ofK, map_mul, map_add, Nat.cast_ofNat, map_ofNat]
  linear_combination (of _ y * of _ z' + of _ z * of _ y' + of _ z * of _ z' * root _) * cube
theorem kof_spec (ha : IsFp a x) : fp.Ext.of a ⦃ r => IsK r (of _ x) ⦄ := by
  unfold fp.Ext.of; simpa [ofK] using IsK.mk ha isFp_zero isFp_zero
theorem kat_spec (s : Slice fp.Fp) {w} (i : Usize) (h : AreFp s.val w) (hi : i.val + 2 < s.length) : fp.Ext.at s i ⦃ r => IsK r (kAt w i.val) ⦄ := by
  unfold fp.Ext.at
  have := s.property
  step with h.index i (by omega) as ⟨_, k1⟩
  step as ⟨j, hj⟩
  step with h.index j (by omega) as ⟨_, k2⟩
  step as ⟨l, hl⟩
  step with h.index l (by omega) as ⟨_, k3⟩
  rw [hj] at k2; rw [hl] at k3
  exact IsK.mk k1 k2 k3
theorem kencode_spec (he : IsK e u) (out : alloc.vec.Vec U8) (h : out.length + 30 ≤ Usize.max) :
    fp.Ext.encode e out ⦃ r => bytes r.val = bytes out.val ++ putK u ⦄ := by
  obtain ⟨a, b, c, x, y, z, h1, h2, h3, rfl, l, -⟩ := he.cases
  have all : AreFp (show Std.Array fp.Fp 3#usize from e).val [x, y, z] := l ▸ .cons h1 (.cons h2 (.cons h3 .nil))
  unfold fp.Ext.encode fp.Ext.encode_loop
  refine index_loop _ (fun k (s : fp.Ext × alloc.vec.Vec U8) => s.1 = e ∧ bytes s.2.val = bytes out.val ++ ([x, y, z].take k).flatMap putFp ∧
    s.2.length = out.length + 10 * k) _ _ _ _ (by simp) ⟨rfl, by simp, rfl⟩ ?_ ?_
  · rintro k it it' ⟨_, o⟩ hk q ⟨rfl, ho, lo⟩
    have hk : k.val < 3 := hk
    simp only [fp.Ext.encode_loop.body, q, bind_tc_ok, uncurry_apply_pair] at ho lo ⊢
    step as ⟨f, hf⟩
    step with encode_spec (hf ▸ all.get k.val (by simpa using hk)) o (by omega) as ⟨o1, ho1⟩
    have := congrArg List.length ho1
    simp only [bytes_length, List.length_append, putFp_length] at this
    refine ⟨_, rfl, rfl, ?_, by simp at lo ⊢; omega⟩
    rw [ho1, ho, List.take_succ_eq_append_getElem (by simpa using hk), getElem!_pos _ _ (by simpa using hk),
      List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  · rintro it it' ⟨_, o⟩ q ⟨rfl, ho, -⟩
    simp only [fp.Ext.encode_loop.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [ho, putK_ofK]; simp⟩
theorem kdraw_runs {s f i} (h : Gives s f i) : Runs (fp.Ext.draw s) (drawK f i) (Drew IsK f) := by
  unfold fp.Ext.draw
  refine Runs.bind (draw_runs h) ?_
  rintro ⟨a, s1⟩ ⟨x, i1⟩ - ⟨h1, g1⟩
  refine Runs.bind (draw_runs g1) ?_
  rintro ⟨b, s2⟩ ⟨y, i2⟩ - ⟨h2, g2⟩
  refine Runs.bind (draw_runs g2) ?_
  rintro ⟨c, s3⟩ ⟨z, i3⟩ - ⟨h3, g3⟩
  exact Runs.ok (y := (ofK x y z, i3)) ⟨IsK.mk (h := rfl) h1 h2 h3, g3⟩
theorem getAll_succ (n : ℕ) (b : Bytes) : getAll (n + 1) b = (getAll n b).bind fun l => (getFp ((b.drop (10 * n)).take 10)).map (l ++ [·]) := by
  rw [getAll, List.range_succ, List.mapM_append, getAll]
  rcases (List.range n).mapM _ with _ | l
  · rfl
  · simp only [List.mapM_cons, List.mapM_nil]; rcases getFp _ with _ | v <;> rfl
theorem getAll_length {n b l} (h : getAll n b = some l) : l.length = n := by
  induction n generalizing l with
  | zero => cases h; rfl
  | succ n ih =>
    rw [getAll_succ] at h
    obtain ⟨m, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [ih e]
theorem kdecode_spec (b : Std.Array U8 30#usize) : fp.Ext.decode b ⦃ r => Option.Rel IsK r (getK (bytes b.val)) ⦄ := by
  unfold fp.Ext.decode fp.Ext.decode_loop
  have := bytes_val
  refine spec_bind (index_loop _ (fun k (s : Std.Array fp.Fp 3#usize × Bool) => (s.2 = true ↔ (getAll k (bytes b.val)).isSome) ∧
    ∀ l ∈ getAll k (bytes b.val), AreFp (s.1.val.take k) l) (fun s : Std.Array fp.Fp 3#usize × Bool =>
    (s.2 = true ↔ (getAll 3 (bytes b.val)).isSome) ∧ ∀ l ∈ getAll 3 (bytes b.val), AreFp (s.1.val.take 3) l) _ _ _ (by simp)
    ⟨by simp [getAll], by rintro _ ⟨⟩; exact .nil⟩ ?_ ?_) ?_
  · rintro k it it' ⟨o, fine⟩ hk q ⟨h1, h2⟩
    have hk : k.val < 3 := hk
    simp only [fp.Ext.decode_loop.body, q, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair, getAll_succ] at h1 h2 ⊢
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨m, hm⟩
    rw [this] at hi hm
    step as ⟨s, hs, ls⟩
    have l2 : (Array.repeat 10#usize 0#u8).to_slice.length = s.length := by simp at ls ⊢; omega
    step as ⟨s2, hs2⟩
    step with decode_spec as ⟨d, hd⟩
    have e : bytes ((Array.repeat 10#usize 0#u8).from_slice s2).val = ((bytes b.val).drop (10 * k.val)).take 10 := by
      rw [Array.from_slice_val _ _ (by rw [hs2]; simp at ls ⊢; omega), hs2, hs, ← bytes_drop, ← bytes_take, List.slice, hi, hm, hj, Array.val_to_slice]
      congr 2; omega
    rw [e] at hd
    generalize getFp _ = y at hd ⊢
    rcases hd with g | _
    · step as ⟨a, ha⟩
      refine ⟨_, rfl, by rw [h1]; cases getAll k.val (bytes b.val) <;> simp, fun l hl => ?_⟩
      obtain ⟨m, e, ⟨⟩⟩ := Option.bind_eq_some_iff.1 hl
      have := (h2 m e).snoc g
      convert this using 1
      rw [ha, List.take_succ_eq_append_getElem (by simpa using hk)]; simp [List.take_set_of_le]
    · exact (spec_ok _).2 ⟨_, rfl, by cases getAll k.val (bytes b.val) <;> simp, by cases getAll k.val (bytes b.val) <;> simp⟩
  · rintro it it' ⟨o, fine⟩ q h
    simp only [fp.Ext.decode_loop.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
  · rintro ⟨o, fine⟩ ⟨h1, h2⟩
    simp only [uncurry_apply_pair, getK] at h1 h2 ⊢
    rcases e : getAll 3 (bytes b.val) with _ | l <;> rw [e] at h1 h2
    · rw [if_neg (by simpa using h1)]; exact (spec_ok _).2 .none
    · rw [if_pos (by simpa using h1)]
      exact (spec_ok _).2 (.some ⟨l, by simpa [List.take_of_length_le (show o.val.length ≤ 3 from o.property.le)] using h2 l rfl, rfl⟩)

theorem elements : Elements := fun hw => ⟨fun _ _ _ _ he hg => ⟨kadd_spec he hg, ksub_spec he hg, kmul_spec he hg, kneg_spec he,
  fun _ _ => scale_spec he, fun out h => kencode_spec he out (by rw [hw.max]; omega)⟩, fun _ _ => kof_spec, fun s _ i => kat_spec s i,
  kdecode_spec, fun _ _ _ => kdraw_runs⟩

end Refine.PingoHelped.Dealt
