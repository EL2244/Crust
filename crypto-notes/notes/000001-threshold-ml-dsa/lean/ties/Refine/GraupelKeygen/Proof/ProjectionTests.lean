import Refine.GraupelKeygen.Proof.ProjectionBase
/-! # src/projection.rs: the tie, the widths and the tests on lengths -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
open Proj
theorem weight_at (k : Usize) : Array.index_usize upload.GAMMA_WEIGHT (UScalar.cast_fromBool .Usize (k > 0#usize)) ⦃ w => w.val = weight k.val ⦄ := by
  unfold upload.GAMMA_WEIGHT weight
  by_cases h : k.val = 0
  · have : UScalar.cast_fromBool .Usize (k > 0#usize) = 0#usize := UScalar.eq_of_val_eq (by simp [UScalar.cast_fromBool_val_eq]; scalar_tac)
    rw [this, if_pos h]; step as ⟨w, hw⟩; simp [hw]
  · have : UScalar.cast_fromBool .Usize (k > 0#usize) = 1#usize := UScalar.eq_of_val_eq (by simp [UScalar.cast_fromBool_val_eq]; scalar_tac)
    rw [this, if_neg h]; step as ⟨w, hw⟩; simp [hw]
theorem tie_spec (g a : Slice I64) (γ α : ℕ → ℤ) (hg : ints g.val = upTo 128 γ) (ha : ints a.val = upTo 128 α) :
    projection.tie g a ⦃ v => IntsAre v.val (tie γ α) ⦄ := by
  have l1 := len hg
  have l2 := len ha
  have := usize_big
  unfold projection.tie projection.tie_loop
  refine spec_mono (push_loop (·.val) (fun k => 2 ^ 24 * γ k - weight k * α k) _ _ _ rfl ?_
    fun it it' s en => by unfold projection.tie_loop.body; simp [en]) fun v hv => by
      rw [gamma_val] at hv; unfold IntsAre ints; rw [hv]
      exact (ofFn_eq _ _ fun _ => rfl).symm
  intro k it it' s hk en hs
  rw [gamma_val] at hk
  unfold projection.tie_loop.body
  simp only [en, bind_tc_ok, Std.lift]
  refine spec_bind (weight_at k) fun w hw => ?_
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨o, ho⟩
  refine ⟨_, _, rfl, ho, ?_⟩
  have ex : x.val = α k := hx ▸ get ha _
  have ey : y.val = γ k := hy ▸ get hg _
  have bx : |x.val| ≤ 2 ^ 63 := by rw [abs_le]; scalar_tac
  have by' : |y.val| ≤ 2 ^ 63 := by rw [abs_le]; scalar_tac
  have bw : |weight k * x.val| ≤ 2 ^ 32 * 2 ^ 63 := by
    rw [abs_mul]; exact mul_le_mul (by unfold weight; split <;> norm_num) bx (abs_nonneg _) (by norm_num)
  have s128 : I128.size = 2 ^ (127 + 1) := by simp [I128.size, I128.numBits]
  have ez : z.val = 2 ^ 24 * y.val := by
    rw [hz, wide _ (by decide), s128, Int.shiftLeft_eq, mul_comm]
    exact bmod_small (by rw [abs_lt]; rw [abs_le] at by'; omega)
  rw [core.num.I128.wrapping_sub_val_eq, core.num.I128.wrapping_mul_val_eq, wide _ (by decide), hw, ez,
    bmod_small (k := 127) (bw.trans_lt (by norm_num)), ← ex, ← ey]
  exact bmod_small (k := 127) (by rw [abs_lt]; rw [abs_le] at by' bw; omega)
@[step] theorem width_spec (b : Usize) : projection.width b ⦃ w => w.val = width b.val ⦄ := by
  have := long_val
  unfold projection.width width
  split
  · rw [if_pos (by scalar_tac)]; simp
  · rw [if_neg (by scalar_tac)]
    step as ⟨i, hi⟩
    split
    · rw [if_pos (by scalar_tac)]; simp
    · rw [if_neg (by scalar_tac)]; simp
theorem width_range (b : ℕ) : 16 ≤ width b ∧ width b ≤ 38 := by unfold width; split_ifs <;> omega
theorem or_zero (x y : I128) : (x ||| y) = 0#i128 ↔ x = 0#i128 ∧ y.val = 0 := by
  have e (z : I128) : z = 0#i128 ↔ z.bv = 0 := ⟨fun h => h ▸ rfl, fun h => by cases z; cases h; rfl⟩
  have e' : y.val = 0 ↔ y.bv = 0 := by rw [← e]; exact ⟨fun h => IScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩
  rw [e, e, e']
  exact BitVec.or_eq_zero_iff
theorem zero_div_iff (x : ℤ) (k : ℕ) : x / ((2 ^ k : ℕ) : ℤ) = 0 ↔ 0 ≤ x ∧ x < 2 ^ k := by
  have h : (0 : ℤ) < 2 ^ k := by positivity
  push_cast
  refine ⟨fun e => ?_, fun e => Int.ediv_eq_zero_of_lt e.1 e.2⟩
  have := Int.emod_add_mul_ediv x (2 ^ k)
  have := Int.emod_nonneg x h.ne'
  have := Int.emod_lt_of_pos x h
  rw [e] at *
  omega
theorem masked_spec (sums : Slice I128) (masks : Slice I64) (x μ : ℕ → ℤ) (hs : ints sums.val = upTo (55 * 512) x)
    (hμ : ints masks.val = upTo (56 * 512) μ) (sx : ∀ n < 55 * 512, |x n| < 2 ^ 110) (sμ : ∀ n, |μ n| < 2 ^ 46) :
    let raised (n : ℕ) := x n + (μ n + if n / 512 < 54 then 0 else 2 ^ 16 * μ (n + 512)) + 2 ^ (width (n / 512) - 1)
    projection.masked sums masks ⦃ o => match o with
      | some v => (∀ n < 55 * 512, 0 ≤ raised n ∧ raised n < 2 ^ width (n / 512)) ∧ nats v.val.val = upTo (55 * 512) fun n => (raised n).toNat
      | none => ¬ ∀ n < 55 * 512, 0 ≤ raised n ∧ raised n < 2 ^ width (n / 512) ⦄ := by
  intro raised
  have l1 := len hs
  have l2 := len hμ
  have := usize_big
  have hP := projection_val
  unfold projection.masked
  step as ⟨z, hz⟩
  refine spec_bind (Pₘ := fun r : zeroize.Zeroizing (alloc.vec.Vec U64) × I128 => nats r.1.val.val = upTo (55 * 512) (fun n => (raised n % 2 ^ 64).toNat) ∧
    (r.2 = 0#i128 ↔ ∀ n < 55 * 512, 0 ≤ raised n ∧ raised n < 2 ^ width (n / 512))) ?_ ?_
  · unfold projection.masked_loop
    refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U64) × I128) => nats r.1.val.val = upTo k (fun n => (raised n % 2 ^ 64).toNat) ∧
      (r.2 = 0#i128 ↔ ∀ n < k, 0 ≤ raised n ∧ raised n < 2 ^ width (n / 512))) _ _ _ _ (by simp) (by simp [hz, nats, upTo]) ?_ ?_
    · rintro i it it' ⟨v, ov⟩ hi en ⟨h1, h2⟩
      have hi : i.val < 55 * 512 := by simpa [l1] using hi
      have l3 := len h1
      dsimp only at h1 h2 l3
      unfold projection.masked_loop.body
      simp only [en, bind_tc_ok, Std.lift]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      rw [e1, hP] at e2
      refine spec_bind (Pₘ := fun h : I128 => h.val = if i.val / 512 < 54 then 0 else 2 ^ 16 * μ (i + 512)) ?_ fun high hh => ?_
      · split
        · rw [if_neg (by scalar_tac)]
          step as ⟨i3, e3⟩
          step as ⟨i4, e4⟩
          unfold projection.HIGH
          step as ⟨i6, e6⟩
          have e6' : i6.val = 2 ^ 16 := by rw [e6]; simp [I128.size, I128.numBits]; rfl
          have e4' : i4.val = μ (i + 512) := by rw [e4, ← hP, ← e3]; exact get hμ _
          rw [core.num.I128.wrapping_mul_val_eq, wide _ (by decide), e6', e4']
          have := abs_lt.1 (sμ (i + 512))
          exact bmod_small (k := 127) (by rw [abs_lt]; omega)
        · rw [if_pos (by scalar_tac)]; simp
      step as ⟨i3, e3⟩
      rw [hP] at e3
      step as ⟨bits, eb⟩
      rw [e3] at eb
      have wr := width_range (i.val / 512)
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      have p37 : (2 : ℤ) ^ i9.val ≤ 2 ^ 37 := pow_le_pow_right₀ (by norm_num) (by omega)
      have p0 : (0 : ℤ) < 2 ^ i9.val := by positivity
      have s128 : I128.size = 2 ^ (127 + 1) := by simp [I128.size, I128.numBits]
      have e10' : i10.val = 2 ^ i9.val := by
        rw [e10, s128, Int.shiftLeft_eq, one_mul]
        exact bmod_small (by rw [abs_lt]; omega)
      have a4 : i4.val = x i := e4 ▸ get hs _
      have a5 : i5.val = μ i := e5 ▸ get hμ _
      have b1 := abs_lt.1 (sx i hi)
      have b2 := abs_lt.1 (sμ i)
      have b3 := abs_lt.1 (sμ (i + 512))
      have b4 : -2 ^ 62 ≤ high.val ∧ high.val ≤ 2 ^ 62 := by rw [hh]; split <;> omega
      generalize hv : core.num.I128.wrapping_add (core.num.I128.wrapping_add (core.num.I128.wrapping_add i4 (IScalar.cast .I128 i5)) high) i10 = value
      have ev : value.val = raised i := by
        rw [← hv, core.num.I128.wrapping_add_val_eq, core.num.I128.wrapping_add_val_eq, core.num.I128.wrapping_add_val_eq,
          wide _ (by decide), a4, a5, bmod_small (k := 127) (x := x i + μ i) (by rw [abs_lt]; omega),
          bmod_small (k := 127) (x := x i + μ i + high.val) (by rw [abs_lt]; omega), e10',
          bmod_small (k := 127) (by rw [abs_lt]; omega), hh, show i9.val = width (i.val / 512) - 1 by omega]
        ring
      step as ⟨i11, e11⟩
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
      step as ⟨o, ho⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · show nats o.val = _
        rw [ho, nats_append, h1, upTo_succ]
        simp only [nats, List.map_cons, List.map_nil, IScalar.hcast_val_eq, ev]; rfl
      · show (ov ||| i11) = 0#i128 ↔ _
        rw [or_zero, h2, e11, ev, Int.shiftRight_eq_div_pow, eb, zero_div_iff]
        exact ⟨fun h n hn => (Nat.lt_succ_iff_lt_or_eq.1 hn).elim (h.1 n) fun e => e ▸ h.2, fun h => ⟨fun n hn => h n (by omega), h _ (by omega)⟩⟩
    · rintro it it' ⟨v, ov⟩ en h
      unfold projection.masked_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [l1] using h⟩
  · rintro ⟨v, ov⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [ct.open, bind_tc_ok]
    unfold core.bool.Bool.then_some
    refine (spec_ok _).2 ?_
    by_cases c : ov = 0#i128
    · rw [decide_eq_true c, if_pos rfl]
      refine ⟨h2.1 c, h1.trans (upTo_congr fun n hn => ?_)⟩
      have := h2.1 c n hn
      have : (2 : ℤ) ^ width (n / 512) ≤ 2 ^ 38 := pow_le_pow_right₀ (by norm_num) (width_range _).2
      rw [Int.emod_eq_of_lt] <;> omega
    · rw [decide_eq_false c, if_neg Bool.false_ne_true]
      exact fun h => c (h2.2 h)
@[step] theorem rounded_weight_spec (k : Usize) : projection.rounded_weight k ⦃ y => Word y (rounded k.val : Fp) ⦄ := by
  unfold projection.rounded_weight projection.ROUNDED_WEIGHT rounded
  simp only [Std.lift, bind_tc_ok]
  by_cases h : k.val = 0
  · have : UScalar.cast_fromBool .Usize (k > 0#usize) = 0#usize := UScalar.eq_of_val_eq (by simp [UScalar.cast_fromBool_val_eq]; scalar_tac)
    rw [this, if_pos h]; step as ⟨w, hw⟩
    exact spec_mono (fp_from_i64 w) fun y hy => hy.congr (by simp [hw])
  · have : UScalar.cast_fromBool .Usize (k > 0#usize) = 1#usize := UScalar.eq_of_val_eq (by simp [UScalar.cast_fromBool_val_eq]; scalar_tac)
    rw [this, if_neg h]; step as ⟨w, hw⟩
    exact spec_mono (fp_from_i64 w) fun y hy => hy.congr (by simp [hw])
@[step] theorem centre_spec : projection.centre ⦃ y => Word y (116906 : Fp) ⦄ := by
  unfold projection.centre projection.CENTRE
  exact spec_mono (fp_from_i64 _) fun y hy => hy.congr (by simp)

theorem short_call (x : Slice I128) (t : Usize) (B : U128) (v : ℕ → ℤ) (hx : ints x.val = upTo 512 v) (small : ∀ i < 512, |v i| < 2 ^ 50)
    (ht : t.val ≤ 128) (hB : B.val ≤ 2 ^ 75) : projection.short x t B ⦃ b =>
      b ↔ 128 * Graupel.Keygen.Checks.lenSq (fun r : Fin 512 => v r) ≤ 88 * t.val * B.val ⦄ := by
  have l1 := len hx
  have sq (i) (hi : i < 512) : 0 ≤ v i * v i ∧ v i * v i ≤ 2 ^ 100 := by
    refine ⟨mul_self_nonneg _, ?_⟩
    have := abs_lt.1 (small i hi); nlinarith
  unfold projection.short
  refine spec_bind (Pₘ := fun s : U128 => (s.val : ℤ) = ∑ i ∈ Finset.range 512, v i * v i ∧ s.val ≤ 512 * 2 ^ 100) ?_ fun s hs => ?_
  · unfold projection.short_loop
    refine index_loop _ (fun k (s : U128) => (s.val : ℤ) = ∑ i ∈ Finset.range k, v i * v i ∧ s.val ≤ k * 2 ^ 100) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi en ⟨h1, h2⟩
      have hi : i.val < 512 := by simpa [l1] using hi
      unfold projection.short_loop.body
      simp only [en, bind_tc_ok, Std.lift]
      step as ⟨a, ha⟩
      have ea : a.val = v i := ha ▸ get hx _
      step as ⟨a', ha'⟩
      have ea' : a'.val = v i := ha' ▸ get hx _
      have := sq i hi
      have : a.val * a'.val = v i * v i := by rw [ea, ea']
      step as ⟨p, hp⟩
      have ec : ((IScalar.hcast .U128 p).val : ℤ) = v i * v i := by
        rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
      have : s.val + (IScalar.hcast .U128 p).val ≤ 513 * 2 ^ 100 := by omega
      step as ⟨s', hs'⟩
      exact ⟨_, rfl, by rw [Finset.sum_range_succ, hs']; omega, by omega⟩
    · rintro it it' s en h
      unfold projection.short_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [l1] using h⟩
  · simp only [Std.lift, bind_tc_ok]
    have et : (UScalar.cast .U128 t).val = t.val := by rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
    step as ⟨i1, h1⟩
    step as ⟨i3, h3⟩
    have : i3.val * B.val ≤ (88 * 128) * 2 ^ 75 := Nat.mul_le_mul (by omega) hB
    step as ⟨i4, h4⟩
    have : Graupel.Keygen.Checks.lenSq (fun r : Fin 512 => v r) = s.val := by
      rw [hs.1, Graupel.Keygen.Checks.lenSq, Fin.sum_univ_eq_sum_range (fun i => v i ^ 2)]; simp only [pow_two]
    rw [this, decide_eq_true_iff, UScalar.le_equiv, h1, h4, h3, et]
    constructor <;> intro h
    · exact_mod_cast h
    · exact_mod_cast h
theorem bound_spec (b : Usize) : projection.bound_squared b ⦃ w => w.val = boundSq b.val ∧ w.val ≤ 2 ^ 75 ⦄ := by
  have := long_val
  unfold projection.bound_squared boundSq
  split
  · rw [if_pos (by scalar_tac)]; step as ⟨w, hw⟩; simp [hw]
  · rw [if_neg (by scalar_tac)]
    step as ⟨i, hi⟩
    split
    · rw [if_pos (by scalar_tac)]; step as ⟨w, hw⟩; simp [hw]
    · rw [if_neg (by scalar_tac)]; step as ⟨w, hw⟩
      have : w.val = 2 ^ 75 := by rw [hw]; simp [U128.size, U128.numBits]
      omega
theorem groups_short_spec (x : Slice I128) (t : Usize) (v : Public) (hx : IntsAre x.val (flat v.shown)) (small : ∀ b r, |v.shown b r| < 2 ^ 50)
    (ht : t.val ≤ 128) : projection.groups_short x t ⦃ b => b ↔ v.K1 t.val ⦄ := by
  have hx : ints x.val = upTo (55 * 512) fun n => v.shown (.ofNat 55 (n / 512)) (.ofNat 512 n) := by
    rw [hx]
    refine ofFn_eq _ _ fun j => ?_
    have := j.2
    rw [flat]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  have l1 := len hx
  have := usize_big
  have hP := projection_val
  unfold projection.groups_short projection.groups_short_loop
  step as ⟨n, hn⟩
  refine spec_mono (all_loop _ (fun b => 128 * Graupel.Keygen.Checks.lenSq (v.shown (.ofNat 55 b)) ≤ 88 * t.val * boundSq b) _ _ _ (by simp) ?_ ?_) ?_
  · intro b it it' all _ hb en
    unfold projection.groups_short_loop.body
    simp only [en, bind_tc_ok]
    cases all
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · simp only [if_true]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [hP] at hi hi2
      step as ⟨y, hy⟩
      refine spec_bind (bound_spec b) fun w hw => ?_
      have ey : ints y.val = upTo 512 fun r => v.shown (.ofNat 55 b) (.ofNat 512 r) := by
        rw [hy, ints, part_of hx (by omega), show i2.val - i.val = 512 by omega]
        refine upTo_congr fun r hr => ?_
        rw [show (i.val + r) / 512 = b by omega]
        congr 1
        exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
      refine spec_bind (short_call y t w _ ey (fun _ _ => small _ _) ht hw.2) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
      simpa [hw.1] using hc
  · intro it it' all en
    unfold projection.groups_short_loop.body
    simp [en]
  · intro r hr
    rw [hr, Public.K1]
    refine ⟨fun h b => by simpa using h.2 b (by simp) (by omega), fun h => ⟨rfl, fun j _ hj => ?_⟩⟩
    have := h (.ofNat 55 j)
    rwa [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at this
theorem centred_spec (x : Slice U64) (n : ℕ) (e : ℕ → Fp) (hx : nats x.val = upTo n fun i => (e i).val) :
    projection.centred x ⦃ v => ints v.val = upTo n fun i => (e i).valMinAbs ⦄ := by
  have l1 := len hx
  have l2 : x.val.length ≤ Usize.max := x.property
  unfold projection.centred projection.centred_loop
  rw [show n = (Slice.len x).val by simp [l1]]
  refine push_loop _ _ _ _ _ rfl ?_ fun it it' s en => by unfold projection.centred_loop.body; simp [en]
  intro k it it' s hk en hs
  have hk : k.val < x.val.length := by simpa using hk
  unfold projection.centred_loop.body
  simp only [en, bind_tc_ok, Std.lift]
  step as ⟨a, ha⟩
  refine spec_bind (fp_centred (x := e k) (ha ▸ get hx _)) fun c hc => ?_
  step as ⟨o, ho⟩
  exact ⟨_, _, rfl, ho, by rw [wide _ (by decide), hc]⟩
theorem short_spec (x : Slice U64) (t : Usize) (forms : List Fp) (a : ℕ) (hx : Holding x.val ((forms.drop a).take 512))
    (hl : a + 512 ≤ forms.length) (ht : t.val ≤ 128) : projection.masks_short x t ⦃ b => b ↔ Public.Short t.val forms a (2 ^ 63) ⦄ ∧
      projection.gamma_near x t ⦃ b => b ↔ Public.Short t.val forms a (2 ^ 69) ⦄ := by
  have hx : nats x.val = upTo 512 fun i => (forms.getD (a + i) 0).val := by
    rw [hx]
    refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
    have : j < 512 := by simpa using h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a + j < forms.length by omega)]
  have small (y : Fp) : |y.valMinAbs| < 2 ^ 50 := by
    have := y.natAbs_valMinAbs_le; rw [Int.abs_eq_natAbs]; simp only [Moulin.P] at this; omega
  unfold projection.masks_short projection.gamma_near Public.Short
  constructor <;>
  · refine spec_bind (centred_spec x 512 _ hx) fun v hv => ?_
    step as ⟨w, hw⟩
    have ew := hw
    simp [U128.size, U128.numBits] at ew
    refine spec_mono (short_call _ t w _ (by simpa using hv) (fun _ _ => small _) ht (by rw [ew]; decide)) fun b hb => ?_
    rw [hb, ew]; rfl
theorem image_eq (v : Public) (x : Fin 61440 → ℤ) (o : Fin 512 → ℤ) (r : Fin 512) :
    Projection.image (v.bits U) x o r = ∑ i : Fin 61440, entryOf (U.projection v.sid (v.coin 1)) r i * x i + o r := rfl
end Refine.GraupelKeygen
