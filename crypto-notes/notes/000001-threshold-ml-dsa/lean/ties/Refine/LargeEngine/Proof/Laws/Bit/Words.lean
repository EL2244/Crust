import Refine.LargeEngine.Proof.Laws.Turns
import Refine.SeedEngine.Proof.Wire.Copy
/-! # Bits: scalars and calls word by word -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnBit
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof Turns
open large_engine.base.Bit.Insts

abbrev R := ZMod (size .Bit)
/-- A bit as a value. -/
def val (b : Bool) : R := (b.toNat : ℕ)
theorem val_xor (a b : Bool) : val (a ^^ b) = val a + val b := by cases a <;> cases b <;> rfl
theorem val_and (a b : Bool) : val (a && b) = val a * val b := by cases a <;> cases b <;> rfl
theorem val_false : val false = 0 := rfl
theorem val_true : val true = 1 := rfl
theorem val_low (n : ℕ) : val (n.testBit 0) = n := by
  rw [val, Nat.toNat_testBit, pow_zero, Nat.div_one]; exact ZMod.natCast_mod n 2
theorem lane_eq (l : List U64) (i : ℕ) : lane .Bit l i = (bit l i).toNat := by rw [bit_eq, ← nats_getD]; rfl
theorem see_eq (l : List U64) (i : ℕ) : see .Bit l i = val (bit l i) := by rw [see, lane_eq]; rfl
theorem reduced (l : List U64) : Reduced .Bit l := fun i => by rw [lane_eq]; exact Bool.toNat_lt _
theorem bit_past (l : List U64) (i : ℕ) (h : 64 * l.length ≤ i) : bit l i = false := by
  rw [bit_eq, getElem!_neg l _ (by omega)]; exact Nat.zero_testBit _
theorem words_eq (n : ℕ) : wordsFor .Bit n = (n + 63) / 64 := rfl
theorem became {l r : List U64} {f : ℕ → R} (hl : r.length = l.length) (h : ∀ i < 64 * l.length, val (bit r i) = f i) :
    Became .Bit l r f := ⟨hl, reduced r, fun i hi => (see_eq r i).trans (h i hi)⟩
theorem plane {count : ℕ} {r : List U64} {f : ℕ → ℤ} (hl : r.length = (count + 63) / 64) (h : ∀ i < count, val (bit r i) = f i)
    (h' : ∀ i, count ≤ i → bit r i = false) : Plane .Bit count r f :=
  ⟨hl, reduced r, fun i hi => (see_eq r i).trans (h i hi), fun i hi => by rw [lane_eq, h' i hi]; rfl⟩

/-- The bits of the word w are f. -/
def Is (w : U64) (f : ℕ → R) : Prop := ∀ j < 64, val (w.val.testBit j) = f j
theorem is_at (l : List U64) (k : ℕ) : Is l[k]! fun j => see .Bit l (64 * k + j) := fun j hj => by
  beta_reduce
  rw [see_eq, bit_eq, show (64 * k + j) / 64 = k by omega, show (64 * k + j) % 64 = j by omega]
theorem Is.xor {a b f g} (ha : Is a f) (hb : Is b g) : Is (a ^^^ b) fun j => f j + g j := fun j hj => by
  rw [UScalar.val_xor, Nat.testBit_xor, val_xor, ha j hj, hb j hj]
theorem Is.and {a b f g} (ha : Is a f) (hb : Is b g) : Is (a &&& b) fun j => f j * g j := fun j hj => by
  rw [UScalar.val_and, Nat.testBit_and, val_and, ha j hj, hb j hj]
theorem Is.congr {a f g} (ha : Is a f) (h : ∀ j < 64, f j = g j) : Is a g := fun j hj => (ha j hj).trans (h j hj)
theorem became_words {l r : List U64} {f : ℕ → R} (hl : r.length = l.length) (h : ∀ k < l.length, Is r[k]! fun j => f (64 * k + j)) :
    Became .Bit l r f := became hl fun i hi => by
  rw [bit_eq, h (i / 64) (by omega) _ (by omega)]; exact congrArg f (by omega)
theorem spread (a : U64) (h : a.val ≤ 1) : core.num.U64.wrapping_neg a ⦃ r => Is r fun _ => a.val ⦄ := by
  step as ⟨r, hr⟩
  intro j hj
  obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
  · rw [hr, e]; simp [val]
  · rw [hr, e, show (2 ^ 64 - 1) % 2 ^ 64 = 2 ^ 64 - 1 by norm_num, Nat.testBit_two_pow_sub_one, decide_eq_true hj]; rfl
theorem mask (n : Usize) (h : 1 ≤ n.val) (h' : n.val ≤ 64) : base.mask n ⦃ r => r.val = 2 ^ n.val - 1 ⦄ := by
  unfold base.mask
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [hr, Nat.testBit_shiftRight, show U64.rMax = 2 ^ 64 - 1 by rfl, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one, hi]
  exact decide_eq_decide.2 (by omega)
theorem low (a : U64) : (a &&& 1#u64).val = a.val % 2 := Rust.Scalar.and_low (k := 1) rfl

theorem scalar_is {a : U64} {x : ℤ} : IsScalar .Bit a x ↔ a.val ≤ 1 ∧ (a.val : R) = x := by
  show a.val ≤ 1 ∧ (((a.val : ℕ) : ℤ) : R) = x ↔ _
  rw [Int.cast_natCast]
theorem add (a b x y) (ha : IsScalar .Bit a x) (hb : IsScalar .Bit b y) :
    Large_engineBaseBaseU64.add a b ⦃ r => IsScalar .Bit r (x + y) ⦄ := by
  rw [scalar_is] at ha hb
  refine (spec_ok _).2 (scalar_is.2 ⟨?_, ?_⟩)
  · exact Nat.lt_succ_iff.1 (UScalar.val_xor a b ▸ Nat.xor_lt_two_pow (n := 1) (by omega) (by omega))
  · rw [← val_low, UScalar.val_xor, Nat.testBit_xor, val_xor, val_low, val_low, ha.2, hb.2, Int.cast_add]
theorem neg (a x) (ha : IsScalar .Bit a x) : Large_engineBaseBaseU64.neg a ⦃ r => IsScalar .Bit r (-x) ⦄ := by
  rw [scalar_is] at ha
  refine (spec_ok _).2 (scalar_is.2 ⟨ha.1, ?_⟩)
  rw [Int.cast_neg, ← ha.2]; exact (ZMod.neg_eq_self_mod_two _).symm
theorem mul (a b x y) (ha : IsScalar .Bit a x) (hb : IsScalar .Bit b y) :
    Large_engineBaseBaseU64.mul a b ⦃ r => IsScalar .Bit r (x * y) ⦄ := by
  rw [scalar_is] at ha hb
  refine (spec_ok _).2 (scalar_is.2 ⟨?_, ?_⟩)
  · exact le_trans (UScalar.val_and a b ▸ Nat.and_le_left) ha.1
  · rw [← val_low, UScalar.val_and, Nat.testBit_and, val_and, val_low, val_low, ha.2, hb.2, Int.cast_mul]
theorem unit (a x) (ha : IsScalar .Bit a x) : Large_engineBaseBaseU64.unit a ⦃ r => (r = true ↔ IsUnit (x : ZMod (pub .Bit))) ⦄ := by
  obtain ⟨h, e⟩ := scalar_is.1 ha
  have e : (a.val : ZMod 2) = x := e
  refine (spec_ok _).2 ?_
  show _ ↔ IsUnit (x : ZMod 2)
  rw [isUnit_iff_ne_zero, ← e, decide_eq_true_iff, UScalar.eq_equiv]
  obtain c | c : a.val = 0 ∨ a.val = 1 := by omega
  all_goals simp [c]
theorem inverse (a x) (ha : IsScalar .Bit a x) : Large_engineBaseBaseU64.inverse a ⦃ r => ∃ y, IsScalar .Bit r y ∧
    (base.Ring.Bit = .Q ∨ IsUnit (x : ZMod (pub .Bit)) → (y : ZMod (pub .Bit)) = Ring.inverse (x : ZMod (pub .Bit))) ⦄ := by
  refine (spec_ok _).2 ⟨x, ha, fun _ => ?_⟩
  show (x : ZMod 2) = Ring.inverse (x : ZMod 2)
  rw [Ring.inverse_eq_inv']
  generalize (x : ZMod 2) = z
  by_cases c : z = 0
  · simp [c]
  · rw [show z = 1 by revert z; decide, inv_one]
theorem of (a : U64) : Large_engineBaseBaseU64.of a ⦃ r => IsScalar .Bit r (scalar .Bit a) ⦄ := by
  refine (spec_ok _).2 (scalar_is.2 ⟨by rw [low]; omega, ?_⟩)
  rw [low]; exact (ZMod.natCast_mod _ 2).trans (Int.cast_natCast _).symm

theorem add_scaled (out x : Slice U64) (a s) (hl : out.val.length ≤ x.val.length) (ha : IsScalar .Bit a s) :
    Large_engineBaseBaseU64.add_scaled out x a ⦃ r => Became .Bit out.val r.val fun i => see .Bit out.val i + s * see .Bit x.val i ⦄ := by
  obtain ⟨h, e⟩ := scalar_is.1 ha
  have key : ∀ n : Usize, n.val ≤ out.val.length → Large_engineBaseBaseU64.add_scaled_loop ⟨0#usize, n⟩ out x ⦃ r =>
      r.val.length = out.val.length ∧ (∀ k < n.val, Is r.val[0 + k]! fun j => see .Bit out.val (64 * k + j) + see .Bit x.val (64 * k + j)) ∧
        ∀ k, k < 0 ∨ 0 + n.val ≤ k → r.val[k]! = out.val[k]! ⦄ := fun n hn => by
    unfold Large_engineBaseBaseU64.add_scaled_loop
    refine slice_loop _ (fun k v => Is v fun j => see .Bit out.val (64 * k + j) + see .Bit x.val (64 * k + j)) 0 n out (by omega) ?_ ?_
    · intro i it it' y hi e h0 hy
      simp only [Large_engineBaseBaseU64.add_scaled_loop.body, e, bind_tc_ok, lift, Nat.zero_add] at hy ⊢
      refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
      refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
      refine spec_bind (slice_put _ _ _ (by omega)) fun z hz => (spec_ok _).2 ⟨z, _, rfl, hz, ?_⟩
      rw [hy]; exact (is_at _ _).xor (is_at _ _)
    · intro it it' y e
      simp only [Large_engineBaseBaseU64.add_scaled_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  unfold Large_engineBaseBaseU64.add_scaled
  simp only [lift, bind_tc_ok]
  have := low a
  split
  · rename_i c
    have c : a.val = 1 := by rw [c] at this; simp at this; omega
    rw [bind_tc_ok]
    refine spec_mono (key _ (by simp)) fun r h => became_words h.1 fun k hk => ?_
    have := h.2.1 k (by simpa using hk)
    rw [Nat.zero_add] at this
    simpa [← e, c] using this
  · rename_i c
    have c : a.val = 0 := by rw [UScalar.eq_equiv, this] at c; simp at c; omega
    rw [bind_tc_ok]
    refine spec_mono (key _ (by simp)) fun r h => became_words h.1 fun k hk => ?_
    rw [h.2.2 k (by simp)]
    simpa [← e, c] using is_at out.val k
theorem add_product (out x y : Slice U64) (hl : out.val.length ≤ x.val.length) (hl' : out.val.length ≤ y.val.length) :
    Large_engineBaseBaseU64.add_product out x y ⦃ r =>
      Became .Bit out.val r.val fun i => see .Bit out.val i + see .Bit x.val i * see .Bit y.val i ⦄ := by
  unfold Large_engineBaseBaseU64.add_product Large_engineBaseBaseU64.add_product_loop
  refine spec_mono (slice_loop _ (fun k v => Is v fun j => see .Bit out.val (64 * k + j) + see .Bit x.val (64 * k + j) *
    see .Bit y.val (64 * k + j)) 0 _ out (by simp) ?_ ?_) fun r h => became_words h.1 fun i hi => by simpa using h.2.1 i (by simpa using hi)
  · intro i it it' w hi e h0 hw
    have hi : i.val < out.val.length := by simpa using hi
    simp only [Large_engineBaseBaseU64.add_product_loop.body, e, bind_tc_ok, lift, Nat.zero_add] at hw ⊢
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    refine spec_bind (slice_put _ _ _ (by omega)) fun z hz => (spec_ok _).2 ⟨z, _, rfl, hz, ?_⟩
    rw [hw]; exact (is_at _ _).xor ((is_at _ _).and (is_at _ _))
  · intro it it' y e
    simp only [Large_engineBaseBaseU64.add_product_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
theorem get (x : Slice U64) (i : Usize) (h : i.val < per .Bit * x.val.length) :
    Large_engineBaseBaseU64.get x i ⦃ r => r.val = lane .Bit x.val i.val % 2 ^ 64 ⦄ := by
  simp only [per] at h
  unfold Large_engineBaseBaseU64.get
  step as ⟨k, hk⟩
  refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
  step as ⟨j, hj⟩
  step as ⟨v, hv⟩
  rw [low, hv, lane_eq, bit_eq, hk, hj, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  omega
theorem put (x : Slice U64) (i : Usize) (v : U64) (h : i.val < per .Bit * x.val.length) :
    Large_engineBaseBaseU64.put x i v ⦃ r =>
      Became .Bit x.val r.val fun j => see .Bit x.val j + if j = i.val then (v.val : ZMod (size .Bit)) else 0 ⦄ := by
  simp only [per] at h
  unfold Large_engineBaseBaseU64.put
  simp only [lift, bind_tc_ok]
  step as ⟨j, hj⟩
  step as ⟨w, hw⟩
  step as ⟨k, hk⟩
  refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
  refine spec_mono (slice_put _ _ _ (by omega)) fun r hr => became_words (by simp [hr]) fun m hm => ?_
  rw [hr, get_set _ _ _ (by omega)]
  split
  · rename_i c
    subst c
    refine ((is_at _ _).xor (g := fun b => if 64 * k.val + b = i.val then (v.val : R) else 0) fun b hb => ?_)
    beta_reduce
    rw [Copy.shl_bit hw b hb, low, show 2 = 2 ^ 1 from rfl, Nat.testBit_mod_two_pow]
    split
    · rw [decide_eq_true (by omega), show b - j.val = 0 by omega]; simpa using val_low _
    · by_cases c : j.val ≤ b
      · rw [decide_eq_false (p := _ < 1) (by omega)]; simp [val_false]
      · simp [c, val_false]
  · exact (is_at _ _).congr fun b hb => by rw [if_neg (by omega), add_zero]

end Refine.LargeEngine.Proof.OnBit
