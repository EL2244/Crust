import Refine.Pingo.Statement.Rows
import Refine.Pingo.Proof.Squares.Arcs
import Refine.Glaze.Proof.Fixed
/-! # Three squares -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open _root_.Pingo _root_.Pingo.Squares Rust.Scalar
namespace Sq
abbrev L64 := Std.Array I64 16#usize
/-- The steps of try j, which the sixteen tries of a pass share. -/
def span (b J j : ℕ) : ℕ := Nat.sqrt (2 * (if j < J then min J (j / 16 * 16 + 16) else j + 1) * 2 ^ (b / 2)) + 1
def attempt (N : ℤ) (L : ℕ → ℕ) (j : ℕ) : Option (Fin 3 → ℤ) :=
  let y := first N j
  let p := walked (N - y ^ 2) (L j)
  if p.1 ^ 2 + p.2 ^ 2 = N - y ^ 2 then some ![y, p.1, p.2] else none
/-- The output and the flag after k tries. -/
def Kept (N : ℤ) (L : ℕ → ℕ) (k : ℕ) (s : Std.Array I64 3#usize × I64) : Prop :=
  let o := (List.range k).findSome? (attempt N L)
  s.2.val = (if o.isSome then -1 else 0) ∧ (s.1.val[0]!).val = o.getD 0 0 ∧ (s.1.val[1]!).val = o.getD 0 1 ∧ (s.1.val[2]!).val = o.getD 0 2

theorem cast64 (x : I32) : (IScalar.cast .I64 x).val = x.val := by
  have := x.hBounds
  rw [IScalar.cast_val_eq]; exact b32 (by simp at this; omega) (by simp at this; omega)
theorem cast128 (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  have := x.hBounds
  rw [IScalar.cast_val_eq]; exact b64 (by simp at this; omega) (by simp at this; omega)

theorem tries_spec (n : U64) (root : I64) (a : Usize) (hn : n.val < 2 ^ 34) (hr : root.val = isqrt n.val) (ha : a.val < 98)
    (hm : ∀ l < 16, 0 ≤ (n.val : ℤ) - first n.val (a.val + l) ^ 2 ∧ (n.val : ℤ) - first n.val (a.val + l) ^ 2 < 2 ^ 26) (y m) :
    squares.three_loop0_loop0 ⟨0#usize, 16#usize⟩ n root a y m ⦃ y' m' => ∀ l < 16,
      (y'.val[l]!).val = first n.val (a.val + l) ∧ (m'.val[l]!).val = n.val - first n.val (a.val + l) ^ 2 ⦄ := by
  have r0 := isqrt_nonneg (n.val : ℤ)
  have r1 : isqrt (n.val : ℤ) < 2 ^ 17 := by
    by_contra d
    have := (le_isqrt (M := n.val) (t := 2 ^ 17) (by omega) (by norm_num)).1 (by omega)
    omega
  unfold squares.three_loop0_loop0
  refine index_loop _ (fun j (s : L64 × L32) => ∀ l < j, (s.1.val[l]!).val = first n.val (a.val + l) ∧
    (s.2.val[l]!).val = n.val - first n.val (a.val + l) ^ 2) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' ⟨y, m⟩ hl ei h
    have hl : l.val < 16 := by simpa using hl
    simp only [squares.three_loop0_loop0.body, ei, bind_tc_ok, lift, pingo.core.hint.black_box, Boxed.box, id]
    step as ⟨j, hj⟩
    have vj : (UScalar.hcast .I64 j).val = j.val := by rw [UScalar.hcast_val_eq]; exact b64 (by omega) (by omega)
    have vn : (UScalar.hcast .I64 n).val = n.val := by rw [UScalar.hcast_val_eq]; exact b64 (by omega) (by omega)
    refine spec_bind (IScalar.sub_spec (x := root) (y := UScalar.hcast .I64 j) (by rw [vj]; scalar_tac) (by rw [vj]; scalar_tac)) fun w hw => ?_
    refine spec_bind (sign64 w) fun s hs => ?_
    refine spec_bind (upd_spec y l _ hl) ?_; rintro _ rfl
    refine spec_bind (get_spec _ l hl) ?_; rintro _ rfl
    refine spec_bind (get_spec _ l hl) ?_; rintro _ rfl
    refine spec_bind (upd_spec m l _ hl) ?_; rintro _ rfl
    refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
    simp only [set_get (N := 16#usize) _ l _ _ hl, if_true]
    by_cases c : i = l.val
    · subst c
      have vy : (w &&& ~~~s).val = first n.val (a.val + l.val) := by
        rw [(sign_and (sign_not hs) w).2, hw, vj, hr, hj, first]; split <;> omega
      obtain ⟨m0, m1⟩ := hm _ hl
      have := sq_nonneg (first n.val (a.val + l.val))
      simp only [if_true, vy, IScalar.cast_val_eq, core.num.I64.wrapping_sub_val_eq, core.num.I64.wrapping_mul_val_eq, vn, ← sq, true_and]
      rw [b64 (x := _ ^ 2) (by omega) (by omega), b64 (by omega) (by omega)]
      exact b32 (by omega) (by omega)
    · simp only [c, if_false]; exact h i (by omega)
  · rintro it it' ⟨y, m⟩ ei h
    simp only [squares.three_loop0_loop0.body, ei, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => h l (by simpa using hl)⟩

theorem keep_spec (N : ℤ) (L : ℕ → ℕ) (a : ℕ) (c : Usize) (hc : c.val ≤ 16) (y : L64) (found) (hy : ∀ l < 16, (y.val[l]!).val = first N (a + l))
    (hf : ∀ l < c.val, Found (N - first N (a + l) ^ 2) (L (a + l)) found l) (out d) (h : Kept N L a (out, d)) :
    squares.three_loop0_loop1 ⟨0#usize, c⟩ out d y found ⦃ Kept N L (a + c.val) ⦄ := by
  unfold squares.three_loop0_loop1
  refine index_loop _ (fun j => Kept N L (a + j)) _ _ _ _ (by simp) h ?_ ?_
  · rintro l it it' ⟨out, d⟩ hl ei ⟨k0, k1, k2, k3⟩
    obtain ⟨f0, f1, f2⟩ := hf _ hl
    have hl' : l.val < 16 := by omega
    dsimp only at k0 k1 k2 k3
    simp only [squares.three_loop0_loop1.body, ei, bind_tc_ok, lift, pingo.core.hint.black_box, Boxed.box, id]
    refine spec_bind (get_spec found 2#usize (by simp)) ?_; rintro _ rfl
    refine spec_bind (get_spec _ l hl') ?_; rintro _ rfl
    refine spec_bind (get_spec y l hl') ?_; rintro _ rfl
    refine spec_bind (get_spec out 0#usize (by simp)) ?_; rintro _ rfl
    refine spec_bind (upd_spec out 0#usize _ (by simp)) ?_; rintro _ rfl
    refine spec_bind (get_spec found 0#usize (by simp)) ?_; rintro _ rfl
    refine spec_bind (get_spec _ l hl') ?_; rintro _ rfl
    refine spec_bind (get_spec _ 1#usize (by simp)) ?_; rintro _ rfl
    refine spec_bind (upd_spec _ 1#usize _ (by simp)) ?_; rintro _ rfl
    refine spec_bind (get_spec found 1#usize (by simp)) ?_; rintro _ rfl
    refine spec_bind (get_spec _ l hl') ?_; rintro _ rfl
    refine spec_bind (get_spec _ 2#usize (by simp)) ?_; rintro _ rfl
    refine spec_bind (upd_spec _ 2#usize _ (by simp)) ?_; rintro _ rfl
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [Kept, set_get (N := 3#usize) _ 0#usize _ _ (by simp), set_get (N := 3#usize) _ 1#usize _ _ (by simp),
      set_get (N := 3#usize) _ 2#usize _ _ (by simp), show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
      zero_ne_one, one_ne_zero, if_false, ← Nat.add_assoc, List.range_succ, List.findSome?_append, List.findSome?_cons, List.findSome?_nil]
    generalize ht : IScalar.cast .I64 ((found.val[2]!).val[l.val]!) &&& ~~~d = t
    have vt := ht ▸ (sign_and (sign_not k0) (IScalar.cast .I64 ((found.val[2]!).val[l.val]!))).2
    rw [cast64, f2] at vt
    generalize (List.range (a + l.val)).findSome? (attempt N L) = o at *
    cases o with
    | some v =>
      have z : t.val = if False then -1 else 0 := by simpa using vt
      have z' (x : I64) : (t &&& x).val = 0 := by simpa using (sign_and z x).1
      simp only [Option.some_or, Option.isSome_some, if_true, Option.getD_some, (zero_or (z' _) _).2] at k0 k1 k2 k3 ⊢
      exact ⟨by rw [(zero_or (by simpa using z) d).2, k0], k1, k2, k3⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, not_false_eq_true, if_true, Option.getD_none, Pi.zero_apply] at vt k0 k1 k2 k3
      simp only [Option.none_or, (zero_or k0 _).1, (zero_or k1 _).1, (zero_or k2 _).1, (zero_or k3 _).1, (sign_and vt _).1, cast64, f0, f1,
        hy _ hl', vt, attempt]
      split <;> simp
  · rintro it it' ⟨out, d⟩ ei h
    simp only [squares.three_loop0_loop1.body, ei, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem mk_val {α : Type} (n : Usize) (l : List α) (h) : (Array.make n l h).val = l := by simp [Array.make]
theorem even_part (x : U64) : (x &&& ~~~1#u64).val = x.val - x.val % 2 := by
  have e : x.bv &&& ~~~(1#64) = (x.bv >>> 1) <<< 1 := by
    ext i hi
    rw [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_one]
    rcases i with _ | i <;> simp [Nat.add_comm, BitVec.getLsbD_eq_getElem hi]
  show (x.bv &&& ~~~(1#64)).toNat = x.bv.toNat - x.bv.toNat % 2
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have := x.bv.isLt
  change _ < 2 ^ 64 at this
  omega
theorem h128 (x : U128) (h : x.val < 2 ^ 127) : (UScalar.hcast .I128 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by show -(((2 ^ 128 : ℕ) : ℤ) / 2) ≤ _; omega) (by show _ < (((2 ^ 128 : ℕ) : ℤ) + 1) / 2; omega)
theorem wipes {ty : IScalarTy} (i : zeroize.DefaultIsZeroes (IScalar ty)) (h : ∃ y, i.coredefaultDefaultInst.default = ok y) (x) :
    ∃ y, (zeroize.Zeroize.Blanket i).zeroize x = ok y := h
end Sq
open Sq

theorem three_spec (hw : Words64) (n : U64) (s : squares.Scan) (he : Even s.bits.val) (hb : s.bits.val ≤ 34) (hJ : s.tries.val ≤ 98) :
    squares.three n s ⦃ r => ints r.val = List.ofFn (Squares.scan (n.val % 2 ^ s.bits.val : ℕ) s.bits.val s.tries.val) ⦄ := by
  obtain ⟨b, J⟩ := s
  dsimp only at he hb hJ ⊢
  have mx := hw.max
  have pb : 2 ^ b.val ≤ 2 ^ 34 := Nat.pow_le_pow_right (by norm_num) hb
  have ph : 2 ^ (b.val / 2) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p0 : 0 < 2 ^ b.val := by positivity
  unfold squares.three
  simp only [lift, bind_tc_ok, lanes, core.iter.traits.iterator.Iterator.step_by.trait_default,
    core.iter.traits.iterator.Iterator.step_by.default]
  step as ⟨i, hi⟩
  have vi : i.val = 2 ^ b.val := by
    rw [hi, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
  step as ⟨k, hk⟩
  have vn : (n &&& k).val = n.val % 2 ^ b.val := and_low (by omega)
  generalize n &&& k = x at *
  rw [← vn]
  have lt : x.val < 2 ^ b.val := vn ▸ Nat.mod_lt _ p0
  refine spec_bind (Glaze.isqrt_spec _) fun q hq => ?_
  have vq : (UScalar.hcast .I64 q).val = isqrt x.val := by
    have : q.val ≤ x.val := by rw [hq]; simpa using Nat.sqrt_le_self x.val
    rw [UScalar.hcast_val_eq]
    refine (b64 (by omega) (by omega)).trans ?_
    rw [hq, isqrt, Int.sqrt_natCast]; simp
  rw [if_neg (by simp), bind_tc_ok]
  refine spec_bind (Pₘ := fun o => ∃ d, Kept x.val (span b.val J.val) J.val (o, d)) ?_ ?_
  · unfold squares.three_loop0
    refine step_loop _ (fun k s => (16 ∣ k ∨ k = J.val) ∧ Kept x.val (span b.val J.val) k s) _ _ _ _ _ (by simp) (by simp)
      ⟨.inl (by simp), by simp [Kept]⟩ ?_ ?_
    · rintro a it it' ⟨out, d⟩ ha ei ⟨h16, h⟩
      have hm : ∀ l < 16, 0 ≤ (x.val : ℤ) - first x.val (a.val + l) ^ 2 ∧ (x.val : ℤ) - first x.val (a.val + l) ^ 2 < 2 ^ 26 := fun l hl => by
        obtain ⟨w0, w1⟩ := widths_proof.1 x.val b.val (a.val + l) he (by omega) (by exact_mod_cast lt)
        have : (2 : ℤ) ^ (b.val / 2) ≤ 2 ^ 17 := by exact_mod_cast ph
        have : ((a.val + l : ℕ) : ℤ) ≤ 112 := by omega
        exact ⟨w0, by nlinarith⟩
      simp only [squares.three_loop0.body, ei, bind_tc_ok, lanes]
      refine spec_bind (tries_spec x _ a (by omega) vq (by omega) hm _ _) ?_; rintro ⟨y, m⟩ hy
      step as ⟨e, he'⟩
      have hmin : core.cmp.Ord.min.trait_default core.cmp.OrdUsize J e ⦃ r => r.val = min J.val e.val ⦄ := by
        simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, core.cmp.impls.PartialOrdUsize.lt,
          bind_tc_ok, liftFun2]
        split <;> simp_all <;> omega
      step with hmin as ⟨last, hl⟩
      step as ⟨t, ht⟩
      step as ⟨u, hu⟩
      refine spec_bind (UScalar.ShiftLeft_spec t u _ (by rw [hu]; show _ < System.Platform.numBits; rw [hw]; omega) rfl) fun v hv => ?_
      have vv : v.val = 2 * last.val * 2 ^ (b.val / 2) ∧ v.val ≤ 196 * 2 ^ 17 := by
        have : 2 * last.val * 2 ^ (b.val / 2) ≤ 196 * 2 ^ 17 := Nat.mul_le_mul (by omega) ph
        rw [hv.1, Nat.shiftLeft_eq, ht, hu, Nat.mod_eq_of_lt (by rw [size_eq]; show _ < 2 ^ System.Platform.numBits; rw [hw]; simp; omega)]
        exact ⟨by simp, by simpa using this⟩
      have rt : Nat.sqrt v.val < 5499 := Nat.sqrt_lt'.2 (by omega)
      have hr : core.num.Usize.isqrt v ⦃ r => r.val = Nat.sqrt v.val ⦄ := by
        simp only [core.num.Usize.isqrt, spec_ok]
        show (BitVec.ofNat _ _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ System.Platform.numBits; rw [hw]; omega)
      step with hr as ⟨r, hr'⟩
      step as ⟨st, hst⟩
      refine spec_bind (arcs_spec m (fun l hl => by rw [(hy l hl).2]; exact hm l hl) st (by omega)) fun found hf => ?_
      step as ⟨c, hc⟩
      refine spec_bind (keep_spec x.val (span b.val J.val) a.val c (by omega) y found (fun l hl => (hy l hl).1) (fun l hl' => ?_) out d h) ?_
      · have := hf l (by omega)
        rwa [(hy l (by omega)).2, show st.val = span b.val J.val (a.val + l) by
          rw [span, if_pos (by omega), hst, hr', vv.1, hl, he', show (a.val + l) / 16 * 16 = a.val by omega]] at this
      rintro ⟨out, d⟩ h
      obtain ⟨_, e1⟩ := Mldsa.array_zeroize_returns _ (wipes I64.Insts.ZeroizeDefaultIsZeroes ⟨_, rfl⟩) y
      obtain ⟨_, e2⟩ := Mldsa.array_zeroize_returns _ (wipes I32.Insts.ZeroizeDefaultIsZeroes ⟨_, rfl⟩) m
      obtain ⟨_, e3⟩ := Mldsa.array_zeroize_returns (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))
        (fun x => Mldsa.array_zeroize_returns _ (wipes I32.Insts.ZeroizeDefaultIsZeroes ⟨_, rfl⟩) x) found
      simp only [e1, e2, e3, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, by simp; omega, ?_⟩
      rwa [show min (a.val + (16#usize).val) J.val = a.val + c.val by simp; omega]
    · rintro it it' ⟨out, d⟩ ei ⟨_, h⟩
      simp only [squares.three_loop0.body, ei, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, d, h⟩
  rintro o ⟨d, -, k1, k2, k3⟩
  refine spec_bind (get_spec o 0#usize (by simp)) ?_; rintro _ rfl
  refine spec_bind (get_spec o 1#usize (by simp)) ?_; rintro _ rfl
  refine spec_bind (get_spec o 2#usize (by simp)) ?_; rintro _ rfl
  have e : ((List.range J.val).findSome? (attempt x.val (span b.val J.val))).getD 0 = Squares.scan x.val b.val J.val := by
    have hs := standing_proof x.val b.val J.val (span b.val J.val) he (by omega) (by exact_mod_cast lt) fun j => by
      unfold length span
      exact Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ (by split <;> omega)))
    show (standing x.val (span b.val J.val) J.val).getD 0 = _
    by_cases c : Reaches x.val J.val
    · rw [hs.1 c]; rfl
    · rw [hs.2 c, (returns_proof x.val b.val J.val he (by omega) (by exact_mod_cast lt)).2 c]; rfl
  rw [e] at k1 k2 k3
  simp only [spec_ok, ints, mk_val, List.map_cons, List.map_nil, cast128, List.ofFn_succ, List.ofFn_zero]
  exact congrArg₂ _ k1 (congrArg₂ _ k2 (congrArg₂ _ k3 rfl))

end Refine.Pingo
