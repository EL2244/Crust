import NistP.Small.Aeneas.Numbers
import NistP.Field.Bounds
/-! # Limbs of p521.rs as integers; dot, block and carry -/
namespace NistP.Small.Aeneas.F521
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.Limbs
set_option exponentiation.threshold 600

/-- Word i of a list, as an integer. -/
def z {t : UScalarTy} (l : List (UScalar t)) (i : Nat) : ℤ := (l[i]!).val

theorem z_nonneg {t : UScalarTy} (l : List (UScalar t)) (i : Nat) : 0 ≤ z l i := by simp [z]

theorem get_z {t : UScalarTy} (l : List (UScalar t)) (i : Nat) (h : i < l.length) : ((l[i]).val : ℤ) = z l i := by
  simp [z, h]

theorem index_z {t : UScalarTy} {n : Usize} (a : Std.Array (UScalar t) n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i ⦃ x => (x.val : ℤ) = z a.val i.val ⦄ := by
  apply spec_mono (Array.index_usize_spec a i (by simpa using h)); rintro x rfl; exact get_z _ _ _

theorem slice_z {t : UScalarTy} (a : Slice (UScalar t)) (i : Usize) (h : i.val < a.length) :
    a.index_usize i ⦃ x => (x.val : ℤ) = z a.val i.val ⦄ := by
  apply spec_mono (Slice.index_usize_spec a i h); rintro x rfl; exact get_z _ _ _

attribute [local step] index_z slice_z

theorem z_set {t : UScalarTy} {n : Usize} (a : Std.Array (UScalar t) n) (i : Usize) (v : UScalar t) (h : i.val < n.val) (j : Nat) :
    z (a.set i v).val j = if j = i.val then (v.val : ℤ) else z a.val j := by
  have := a.property
  split
  · subst j; simp [z, *]
  · simp [z, List.getElem?_set_ne (Ne.symm ‹_›)]

abbrev V := ZMod (2 ^ 128)

theorem cast_add (x y : U128) : (((core.num.U128.wrapping_add x y).val : ℤ) : V) = ((x.val : ℤ) : V) + ((y.val : ℤ) : V) := by
  have : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  simp only [Int.cast_natCast, core.num.U128.wrapping_add_val_eq, UScalar.size_UScalarTyU128, this, ZMod.natCast_mod]; push_cast; rfl

theorem cast_sub (x y : U128) : (((core.num.U128.wrapping_sub x y).val : ℤ) : V) = ((x.val : ℤ) : V) - ((y.val : ℤ) : V) := by
  have h := cast_add (core.num.U128.wrapping_sub x y) y
  have e : core.num.U128.wrapping_add (core.num.U128.wrapping_sub x y) y = x := by
    apply UScalar.eq_of_val_eq; apply congrArg BitVec.toNat; exact BitVec.sub_add_cancel _ _
  rw [e] at h; rw [h]; ring

theorem cast_up (x : U64) : ((UScalar.cast .U128 x).val : ℤ) = x.val := by simp

@[step]
theorem dot_spec {K : Usize} (x y : Std.Array U64 K) :
    p521.dot x y ⦃ r => ((r.val : ℤ) : V) = ∑ i ∈ Finset.range K.val, (z x.val i : V) * z y.val i ⦄ := by
  unfold p521.dot p521.dot_loop
  apply loop.spec_decr_nat (fun s => K.val - s.1.start.val)
    (fun s => s.1.end = K ∧ s.1.start.val ≤ K.val ∧ ((s.2.val : ℤ) : V) = ∑ i ∈ Finset.range s.1.start.val, (z x.val i : V) * z y.val i)
  · rintro ⟨r, s⟩ ⟨he, hs, hsum⟩
    simp only at he hs hsum
    unfold p521.dot_loop.body
    step as ⟨o, r', h1, h2⟩
    split at h1
    · obtain ⟨rfl, h1⟩ := h1
      simp only
      step as ⟨a, ha⟩; step as ⟨a', ha'⟩; step as ⟨b, hb⟩; step as ⟨b', hb'⟩; step as ⟨p, hp⟩; step as ⟨t, ht⟩
      have hK : r.start.val < K.val := by scalar_tac
      refine ⟨h2.trans he, by omega, ?_, by omega⟩
      rw [h1, Finset.sum_range_succ, ← hsum, ht, cast_add, hp, ← ha, ← hb, ha', hb', Nat.cast_mul, cast_up, cast_up, Int.cast_mul]
    · obtain ⟨rfl, h1⟩ := h1
      have : r.start.val = K.val := by scalar_tac
      simp only [spec_ok, hsum, this]
  · simp

theorem array64 {F : Type} (N : Usize) (inst : core.ops.function.Fn F Usize U64) (f : F) (post : ℕ → ℤ → Prop)
    (h : ∀ i : Usize, i.val < N.val → inst.call f i ⦃ r => post i.val r.val ⦄) :
    modulus.array N core.marker.CopyU64 core.default.DefaultU64 inst f ⦃ a => ∀ j < N.val, post j (z a.val j) ⦄ :=
  array_spec N _ _ inst f (fun j v => post j v.val) ((spec_ok _).2 trivial) h

theorem array128 {F : Type} (N : Usize) (inst : core.ops.function.Fn F Usize U128) (f : F) (post : ℕ → ℤ → Prop)
    (h : ∀ i : Usize, i.val < N.val → inst.call f i ⦃ r => post i.val r.val ⦄) :
    modulus.array N core.marker.CopyU128 core.default.DefaultU128 inst f ⦃ a => ∀ j < N.val, post j (z a.val j) ⦄ :=
  array_spec N _ _ inst f (fun j v => post j v.val) ((spec_ok _).2 trivial) h

@[step]
theorem block_spec (c : Std.Array U128 3#usize) (d : Slice U64) (x : Std.Array U64 3#usize) (hd : 5 ≤ d.length) :
    p521.block c d x ⦃ r => ∀ j < 3, (z r.val j : V) =
      z c.val j + (z d.val (2 + j) * z x.val 0 + z d.val (1 + j) * z x.val 1 + z d.val j * z x.val 2) ⦄ := by
  unfold p521.block
  apply array128 _ _ _ (fun j v => (v : V) =
    z c.val j + (z d.val (2 + j) * z x.val 0 + z d.val (1 + j) * z x.val 1 + z d.val j * z x.val 2))
  intro i hi
  simp only [p521.block.closure.Insts.CoreOpsFunctionFnTupleUsizeU128.call]
  step*
  rw [cast_add, i6_post, i_post, ← i1_post, ← i3_post, ← i2_post, ← i4_post, ← i5_post]
  simp [Finset.sum_range_succ, z]

@[step]
theorem mask58 : p521.MASK58 ⦃ r => r.val = 2 ^ 58 - 1 ⦄ := by
  unfold p521.MASK58; step*

@[step]
theorem mask_spec (i : Usize) (h : i.val < 9) : p521.mask i ⦃ r => r.val = 2 ^ (58 - i.val / 8) - 1 ⦄ := by
  unfold p521.mask; step*
  have : i.val / 8 = 0 ∨ i.val / 8 = 1 := by omega
  rcases this with e | e <;> simp [*, Nat.shiftRight_eq_div_pow]

/-- The widths of the limbs. -/
def wd (i : Nat) : Nat := 58 - i / 8

theorem carry_loop_spec (c : Std.Array U128 9#usize) (h : ∀ i < 9, z c.val i + rippleIn wd (z c.val) 0 i < 2 ^ 128) :
    p521.carry_loop { start := 0#usize, «end» := 8#usize } c ⦃ r => ∀ i < 9, z r.val i = z c.val i + rippleIn wd (z c.val) 0 i ⦄ := by
  unfold p521.carry_loop
  apply loop.spec_decr_nat (fun s => 8 - s.1.start.val)
    (fun s => s.1.end = 8#usize ∧ s.1.start.val ≤ 8 ∧ ∀ i < 9, z s.2.val i = z c.val i + if i ≤ s.1.start.val then rippleIn wd (z c.val) 0 i else 0)
  · rintro ⟨r, a⟩ ⟨he, hs, ha⟩
    simp only at he hs ha
    unfold p521.carry_loop.body
    step as ⟨o, r', h1, h2⟩
    split at h1
    · obtain ⟨rfl, h1⟩ := h1
      have h8 : r.start.val < 8 := by scalar_tac
      simp only
      step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨k, hk⟩; step as ⟨t, ht⟩
      have hv' : (v.val : ℤ) = rippleIn wd (z c.val) 0 k.val := by
        rw [hk, rippleIn, show wd r.start.val = 58 by unfold wd; omega, hv, Nat.shiftRight_eq_div_pow]
        push_cast; rw [hu, ha _ (by omega), if_pos le_rfl]
      rw [ha _ (by omega), if_neg (by omega), add_zero] at ht
      have := h k.val (by omega)
      step as ⟨s, hs'⟩; step as ⟨a', ha'⟩
      refine ⟨h2.trans he, by omega, fun i hi => ?_, by omega⟩
      rw [ha', z_set _ _ _ (by scalar_tac), h1]
      split
      · subst i; rw [if_pos (by omega), hs']; push_cast; rw [ht, hv']
      · rw [ha i hi]; congr 1; split <;> split <;> first | rfl | omega
    · obtain ⟨rfl, h1⟩ := h1
      have : r.start.val = 8 := by scalar_tac
      simp only [spec_ok]
      intro i hi
      rw [ha i hi, if_pos (by omega)]
  · refine ⟨rfl, by simp, fun i hi => ?_⟩
    show _ = _ + if i ≤ 0 then _ else 0
    split
    · obtain rfl : i = 0 := by omega
      simp [rippleIn]
    · simp

theorem low_bits (x : U128) (m : U64) (k : Nat) (hk : k ≤ 64) (hm : m.val = 2 ^ k - 1) :
    (((UScalar.cast .U64 x &&& m).val : ℕ) : ℤ) = (x.val : ℤ) % 2 ^ k := by
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, UScalar.cast_val_eq]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by simpa using hk))]; push_cast; rfl

@[step]
theorem carry_spec (c : Std.Array U128 9#usize) (h : ∀ i < 9, z c.val i + rippleIn wd (z c.val) 0 i < 2 ^ 128) :
    p521.carry c ⦃ r => ∀ i < 9, z r.val i = closeCarry 1 9 wd (z c.val) i ⦄ := by
  unfold p521.carry
  step with carry_loop_spec as ⟨c1, hc⟩
  apply spec_bind (array64 _ _ _ (fun j v => v = ripple wd (z c.val) 0 j) ?_)
  · intro y hy
    replace hy : ∀ j < 9, z y.val j = ripple wd (z c.val) 0 j := hy
    have h8 := h 8 (by omega)
    have r0 := ripple_range (w := wd) (z c.val) 0 0
    have r1 := ripple_range (w := wd) (z c.val) 0 1
    have e9 : rippleIn wd (z c.val) 0 9 = (z c.val 8 + rippleIn wd (z c.val) 0 8) / 2 ^ 57 := rfl
    simp only [show wd 0 = 58 from rfl, show wd 1 = 58 from rfl] at r0 r1
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨y0, h0⟩; step as ⟨y0', h0'⟩
    have hv' : (v.val : ℤ) = rippleIn wd (z c.val) 0 9 := by
      rw [e9, hv, Nat.shiftRight_eq_div_pow]; push_cast; rw [hu, hc 8 (by omega)]
    have hy0 : (y0'.val : ℤ) = ripple wd (z c.val) 0 0 := by rw [h0', cast_up, h0]; exact hy 0 (by omega)
    have hb : v.val + y0'.val < 2 ^ 72 := by omega
    step as ⟨o, ho⟩; step as ⟨o', ho'⟩; step as ⟨m, hm⟩; step as ⟨n0, hn0⟩; step as ⟨y1, h1⟩; step as ⟨q, hq⟩; step as ⟨q', hq'⟩
    have hq2 : q'.val = o.val / 2 ^ 58 := by
      rw [hq', UScalar.cast_val_eq, hq, Nat.shiftRight_eq_div_pow]; apply Nat.mod_eq_of_lt; simp; omega
    have hy1 : (y1.val : ℤ) = ripple wd (z c.val) 0 1 := h1.trans (hy 1 (by omega))
    step as ⟨n1, hn1⟩; step as ⟨a, ha⟩; step as ⟨b, hb'⟩
    rename_i i hi
    have n0v := low_bits o m 58 (by omega) hm
    rw [← ho', ← hn0] at n0v
    rw [hb', z_set _ _ _ (by scalar_tac), ha, z_set _ _ _ (by scalar_tac)]
    simp only [closeCarry, show wd 0 = 58 from rfl, one_mul, ← hv', ← hy0, ← hy1]
    have := hy i hi
    by_cases i1 : i = 1
    · subst i1; simp; omega
    · by_cases i0 : i = 0
      · subst i0; simp; omega
      · simp [*]
  · intro i hi
    simp only [p521.carry.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨m, hm⟩
    rw [hv, low_bits u m _ (by omega) hm, hu, hc _ hi]; rfl

/-- The most that limb i of class c holds. -/
def most (c i : ℕ) : ℤ := if c = 0 then 2 ^ wd i - 1 else c * (if i < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13)
def val9 (x : ℕ → ℤ) : ℤ := valAt 9 (fun i => 58 * i) x

theorem val9_congr {f g : ℕ → ℤ} (h : ∀ i < 9, f i = g i) : val9 f = val9 g := by
  simp only [val9, valAt_eq]; exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem rep_iff {c} {a : Nine} {v} : format521.rep c (wl a.val) v ↔ (∀ i < 9, z a.val i ≤ most c i) ∧ ((val9 (z a.val) : ℤ) : ZMod params521.p) = v := by
  have := a.property
  generalize a.val = l at this
  match l, this with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    refine and_congr ?_ (Eq.congr_left ?_)
    · simp only [Class.Fits, class521, most, Nat.forall_lt_succ_right]
      split <;> simp [wl, z, wd, List.replicate, and_assoc] <;> omega
    · simp [wsum, class521, wl, val9, valAt, sumTo, z, List.range, List.range.loop]; ring

theorem layout : Layout (fun i => if i ≤ 8 then 58 * i else 464 + ∑ j ∈ Finset.Ico 8 i, wd j) wd :=
  ⟨rfl, fun i => by
    by_cases h : i < 8
    · simp only [if_pos h.le, if_pos (Nat.succ_le_of_lt h), wd]; omega
    · rw [if_neg (by omega), Finset.sum_Ico_succ_top (by omega)]
      split
      · obtain rfl : i = 8 := by omega
        simp
      · omega⟩

end NistP.Small.Aeneas.F521
