import NistP.Small.Aeneas.Numbers
import NistP.Small.Aeneas.Hex
import NistP.Small.Extra.Half
/-! # The arithmetic on words in public.rs -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp
set_option exponentiation.threshold 700

theorem sub_half (x y : Nine) : modulus.sub x y ⦃ r => num r.1.val = Half.sub (num x.val) (num y.val) ∧ r.2.val = if num x.val < num y.val then 1 else 0 ⦄ :=
  spec_mono (sub_spec x y) fun r ⟨a, b⟩ => ⟨by have := num_nine r.1; have := num_nine x; have := num_nine y; unfold Half.sub; split at a <;> omega, a⟩
theorem zero_nine : num (Array.repeat 9#usize 0#u64).val = 0 := rfl

@[step] theorem below_spec (x m : Nine) : curve.public.below x m ⦃ r => r = decide (num x.val < num m.val) ⦄ := by
  unfold curve.public.below
  refine spec_bind (sub_spec x m) fun ⟨_, i⟩ ⟨a, _⟩ => (spec_ok _).2 ?_
  by_cases c : num x.val < num m.val <;> simp only [c, if_true, if_false] at a <;> simp [c, bne, UScalar.eq_equiv, a]

theorem num_bit : ∀ (l : List U64) (i : ℕ), (num l).testBit i = (l[i / 64]?.getD 0#u64).val.testBit (i % 64)
  | [], i => by simp [num_nil]
  | a :: l, i => by
    have := a.hBounds
    rw [num_cons, add_comm, Nat.testBit_two_pow_mul_add _ (by simpa using this)]
    split
    · rw [show i / 64 = 0 by omega, show i % 64 = i by omega]; rfl
    · rw [num_bit l, show i / 64 = (i - 64) / 64 + 1 by omega, show i % 64 = (i - 64) % 64 by omega]; rfl
theorem word_bit (a : U64) {i} (h : 64 ≤ i) : a.val.testBit i = false := Nat.testBit_lt_two_pow (a.hBounds.trans_le (by simpa using Nat.pow_le_pow_right two_pos h))
theorem low_bit (x : Nine) : (x.val[0]'(by simp)).val % 2 = num x.val % 2 := by
  have := num_bit x.val 0
  rw [List.getElem?_eq_getElem (by simp)] at this
  simp only [Nat.testBit_zero, Nat.zero_div, Nat.zero_mod, Option.getD_some, decide_eq_decide] at this
  omega

theorem power_num (k : Usize) (h : k.val < 576) : curve.power k ⦃ r => num r.val = 2 ^ k.val ⦄ := by
  unfold curve.power
  step as ⟨j, hj⟩; step as ⟨i, hi⟩; step as ⟨w, hw⟩; step as ⟨r, hr⟩
  refine Nat.eq_of_testBit_eq fun t => ?_
  have m := Nat.mod_lt t (show 0 < 64 by decide)
  rw [num_bit, hr, Array.set_val_eq, Nat.testBit_two_pow]
  by_cases t0 : t / 64 = i.val
  · rw [t0, List.getElem?_set_self (by simp; omega), Option.getD_some, hw, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow,
      one_mul, Nat.testBit_two_pow]
    simp [m]; omega
  · rw [List.getElem?_set_ne (by omega), Array.repeat_val, List.getElem?_replicate]
    split <;> simp <;> omega

@[step] theorem negative_spec (x : Nine) : curve.public.negative x ⦃ r => r = decide (2 ^ 575 ≤ num x.val) ⦄ := by
  unfold curve.public.negative
  step as ⟨a, ha⟩; step as ⟨b, hb⟩
  have e := num_take_succ x.val (i := 8) (by simp)
  have := num_lt (x.val.take 8)
  have := a.hBounds
  rw [List.take_of_length_le (by simp), ← ha] at e
  simp only [UScalar.eq_equiv, hb, Nat.shiftRight_eq_div_pow, decide_eq_decide]
  simp at *; omega

@[step] theorem negate_spec (x : Nine) : curve.public.negate x ⦃ r => num r.val = Half.sub 0 (num x.val) ⦄ := by
  unfold curve.public.negate
  exact spec_bind (sub_half _ x) fun ⟨_, _⟩ ⟨a, _⟩ => (spec_ok _).2 a

@[step] theorem size_of_spec (x : Nine) : curve.public.size_of x ⦃ r => num r.val = Half.size (num x.val) ⦄ := by
  unfold curve.public.size_of Half.size
  step as ⟨b, hb⟩
  by_cases c : 2 ^ 575 ≤ num x.val <;> simp only [hb, c, decide_true, decide_false, if_true, Bool.false_eq_true, if_false]
  · rw [if_neg (by omega)]; exact negate_spec x
  · rw [if_pos (by omega)]; exact (spec_ok _).2 rfl

@[step] theorem minus_spec (x y n : Nine) : curve.public.minus x y n ⦃ r => num r.val = Half.minus (num n.val) (num x.val) (num y.val) ⦄ := by
  unfold curve.public.minus Half.minus
  refine spec_bind (sub_half x y) fun ⟨z, i⟩ ⟨a, b⟩ => ?_
  show (if (i != 0#u64) = true then modulus.add z n else ok z) ⦃ _ ⦄
  by_cases c : num x.val < num y.val <;> simp only [c, if_true, if_false] at b ⊢
  · rw [if_pos (by simp [bne, UScalar.eq_equiv, b]), ← a]; exact add_spec _ _
  · rw [if_neg (by simp [bne, UScalar.eq_equiv, b])]; exact (spec_ok _).2 a

@[step] theorem signs_spec (a : Nine) (h : Usize) (l : h.val < 576) : curve.public.signs a h ⦃ r => num r.val = Half.signs h.val (num a.val) ⦄ := by
  unfold curve.public.signs Half.signs
  refine spec_bind (power_num h l) fun p hp => spec_bind (add_spec a p) fun s hs => spec_mono (shift_right_spec s _ (by decide) (by decide)) fun r e => ?_
  rw [e, hs, hp]; rfl

@[step] theorem length_of_spec (x : Nine) : curve.public.length_of x ⦃ r => r.val = (num x.val).size ⦄ := by
  unfold curve.public.length_of curve.public.length_of_loop
  apply range_loop (fun i (l : Usize) => l.val = (num (x.val.take i)).size) (by simp) (by simp [num_nil])
  · intro i r l _ hi e inv
    simp only [curve.public.length_of_loop.body, e, bind_tc_ok]
    have hi : i.val < 9 := hi
    step as ⟨a, ha⟩
    have s := num_take_succ x.val (i := i.val) (by simpa)
    have lt := num_lt (x.val.take i.val)
    rw [List.length_take, min_eq_left (by simp; omega)] at lt
    rw [← ha] at s
    split <;> rename_i c
    · have ne : a.val ≠ 0 := by simpa [bne, UScalar.eq_equiv] using c
      have lz : (core.num.U64.leading_zeros a).val = 64 - a.val.size ∧ a.val.size ≤ 64 := by
        have le : a.val.size ≤ 64 := Nat.size_le.2 a.hBounds
        have e : Nat.log 2 a.val + 1 = a.val.size := by
          refine le_antisymm (Nat.lt_size.2 (Nat.pow_log_le_self 2 ne)) (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
        refine ⟨?_, le⟩
        show (BitVec.ofNat 32 (if a.bv = 0 then 64 else 64 - Nat.log 2 a.val - 1)).toNat = _
        rw [if_neg fun z : a.bv = 0 => ne (congrArg BitVec.toNat z), BitVec.toNat_ofNat]; omega
      step as ⟨b, hb⟩; step as ⟨d, hd⟩
      simp only [lift, bind_tc_ok]
      have cv : (UScalar.cast .Usize (core.num.U64.leading_zeros a)).val = 64 - a.val.size := by
        rw [UScalar.cast_val_eq, lz.1, Nat.mod_eq_of_lt (by scalar_tac)]
      step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      have p : 0 < a.val.size := Nat.size_pos.2 (Nat.pos_of_ne_zero ne)
      have u := Nat.lt_size_self a.val
      have v : 2 ^ (a.val.size - 1) ≤ a.val := Nat.lt_size.1 (by omega)
      rw [show z.val = 64 * i.val + a.val.size by omega, s]
      refine (le_antisymm (Nat.size_le.2 ?_) ?_).symm
      · rw [pow_add]; nlinarith
      · rw [show 64 * i.val + a.val.size = 64 * i.val + (a.val.size - 1) + 1 by omega]
        exact Nat.lt_size.2 (by rw [pow_add]; nlinarith [Nat.two_pow_pos (64 * i.val)])
    · have z : a.val = 0 := by simpa [bne, UScalar.eq_equiv] using c
      exact (spec_ok _).2 ⟨_, rfl, by rw [s, z, inv]; rfl⟩
  · intro r l e inv
    simp only [curve.public.length_of_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at inv⟩

theorem shl_bit {a r : U64} {k} (h : r.val = a.val <<< k % U64.size) (i) : r.val.testBit i = (decide (i < 64) && (decide (k ≤ i) && a.val.testBit (i - k))) := by
  rw [h, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]

@[step] theorem bits_at_spec (x : Nine) (k : Usize) (h : k.val < 512) : curve.public.bits_at x k ⦃ r => r.val = num x.val / 2 ^ k.val % 2 ^ 64 ⦄ := by
  unfold curve.public.bits_at
  step as ⟨i, hi⟩; step as ⟨a, ha⟩; step as ⟨j, hj⟩; step as ⟨b, hb⟩; step as ⟨i4, h4⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩; step as ⟨i7, h7⟩; step as ⟨e, he⟩
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [UScalar.val_or, Nat.testBit_or, shl_bit he, shl_bit hd, hb, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, num_bit]
  by_cases t0 : t < 64; swap
  · simp [t0, word_bit a (show 64 ≤ j.val + t by omega)]
  by_cases t1 : j.val + t < 64
  · rw [show (t + k.val) / 64 = i.val by omega, show (t + k.val) % 64 = j.val + t by omega, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, ← ha]
    by_cases q : i7.val ≤ t <;> simp [t0, q]; omega
  · rw [show (t + k.val) / 64 = i4.val by omega, show (t + k.val) % 64 = t - i7.val - 1 by omega, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, ← hc, word_bit a (by omega)]
    simp [t0, show i7.val ≤ t by omega, show t - i7.val < 64 by omega, show 1 ≤ t - i7.val by omega]

theorem or_at_spec (x : Nine) (k : Usize) (y : U64) (hk : k.val < 576) (hx : num x.val < 2 ^ k.val) (hy : 2 ^ k.val * y.val < 2 ^ 576) :
    curve.public.or_at x k y ⦃ r => num r.val = num x.val + 2 ^ k.val * y.val ⦄ := by
  have want (t) : (num x.val + 2 ^ k.val * y.val).testBit t = ((num x.val).testBit t || (decide (k.val ≤ t) && y.val.testBit (t - k.val))) := by
    rw [add_comm, Nat.testBit_two_pow_mul_add _ hx]
    split
    · simp; omega
    · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; simp; omega
  have top (t) (h : 576 ≤ t) : y.val.testBit (t - k.val) = false := Nat.testBit_lt_two_pow (by
    have : 2 ^ k.val * y.val < 2 ^ k.val * 2 ^ (t - k.val) := hy.trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _))
  unfold curve.public.or_at
  step as ⟨j, hj⟩; step as ⟨a, ha⟩; step as ⟨i, hi⟩; step as ⟨w, hw⟩
  simp only [lift, bind_tc_ok]
  step as ⟨_, back, _, hb⟩
  split <;> rename_i c
  · have c : k.val < 512 := by scalar_tac
    step as ⟨b, hb'⟩; step as ⟨i6, h6⟩; step as ⟨d, hd⟩; step as ⟨i8, h8⟩; step as ⟨u, hu⟩; step as ⟨r, hr⟩
    refine Nat.eq_of_testBit_eq fun t => ?_
    rw [want, num_bit, num_bit, hr, hb]
    simp only [Array.set_val_eq, hb] at hu ⊢
    rw [List.getElem_set_ne (by omega)] at hu
    have m := Nat.mod_lt t (show 0 < 64 by decide)
    by_cases t1 : t / 64 = i8.val
    · rw [t1, List.getElem?_set_self (by simp; omega), List.getElem?_eq_getElem (by simp; omega), Option.getD_some, Option.getD_some, ← hu, UScalar.val_or, Nat.testBit_or, hd, hb', Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        show 1 + (i6.val + t % 64) = t - k.val by omega]
      simp [show k.val ≤ t by omega]
    rw [List.getElem?_set_ne (by omega)]
    by_cases t0 : t / 64 = i.val
    · rw [t0, List.getElem?_set_self (by simp; omega), List.getElem?_eq_getElem (by simp; omega), Option.getD_some, Option.getD_some, ← hw, UScalar.val_or, Nat.testBit_or, shl_bit ha]
      by_cases q : k.val ≤ t
      · simp [m, q, show j.val ≤ t % 64 by omega, show t % 64 - j.val = t - k.val by omega]
      · simp [q, show ¬ j.val ≤ t % 64 by omega]
    rw [List.getElem?_set_ne (by omega)]
    by_cases q : k.val ≤ t
    · simp [word_bit y (show 64 ≤ t - k.val by omega)]
    · simp [q]
  · have c : ¬ k.val < 512 := by scalar_tac
    refine (spec_ok _).2 (Nat.eq_of_testBit_eq fun t => ?_)
    rw [want, num_bit, num_bit, hb]
    simp only [Array.set_val_eq]
    have m := Nat.mod_lt t (show 0 < 64 by decide)
    by_cases t0 : t / 64 = i.val
    · rw [t0, List.getElem?_set_self (by simp; omega), List.getElem?_eq_getElem (by simp; omega), Option.getD_some, Option.getD_some, ← hw, UScalar.val_or, Nat.testBit_or, shl_bit ha]
      by_cases q : k.val ≤ t
      · simp [m, q, show j.val ≤ t % 64 by omega, show t % 64 - j.val = t - k.val by omega]
      · simp [q, show ¬ j.val ≤ t % 64 by omega]
    rw [List.getElem?_set_ne (by omega)]
    by_cases q : k.val ≤ t
    · simp [top t (by omega)]
    · simp [q]

theorem num_take_mod (l : List U64) (i : ℕ) : num (l.take i) = num l % 2 ^ (64 * i) := by
  by_cases c : l.length ≤ i
  · rw [List.take_of_length_le c, Nat.mod_eq_of_lt ((num_lt l).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
  · have := num_lt (l.take i)
    conv_rhs => rw [← List.take_append_drop i l, num_append]
    rw [List.length_take, min_eq_left (by omega)] at *
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]

theorem behind_spec (a b : Nine) (h : Usize) (hh : 2 * h.val ≤ 576) (ha : num a.val < 2 ^ h.val) (hb : num b.val < 2 ^ h.val) :
    curve.public.behind a b h ⦃ r => num r.val = num a.val + 2 ^ h.val * num b.val ⦄ := by
  unfold curve.public.behind curve.public.behind_loop
  step as ⟨n, hn⟩
  have hn : n.val = (h.val + 63) / 64 := by scalar_tac
  apply range_loop (fun i (z : Nine) => num z.val = num a.val + 2 ^ h.val * num (b.val.take i)) (by simp) (by simp [num_nil])
  · intro i r z _ hi e inv
    simp only [curve.public.behind_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩; step as ⟨k, hk⟩; step as ⟨y, hy⟩
    have s := num_take_succ b.val (i := i.val) (by simp; omega)
    have lt := num_lt (b.val.take i.val)
    have le : num (b.val.take (i.val + 1)) ≤ num b.val := num_take_mod .. ▸ Nat.mod_le ..
    rw [List.length_take, min_eq_left (by simp; omega)] at lt
    rw [← hy] at s
    have p : 2 ^ k.val = 2 ^ h.val * 2 ^ (64 * i.val) := by rw [← pow_add]; congr 1; omega
    refine spec_bind (or_at_spec z k y (by omega) (by rw [inv, p]; nlinarith) ?_) fun o ho => (spec_ok _).2 ⟨_, rfl, by rw [ho, inv, s, p]; ring⟩
    calc _ = 2 ^ h.val * (2 ^ (64 * i.val) * y.val) := by rw [p]; ring
      _ < 2 ^ h.val * 2 ^ h.val := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  · intro r z e inv
    simp only [curve.public.behind_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [inv, num_take_of_lt (hb.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]⟩

@[step] theorem to_bytes_spec (L : Usize) (x : Nine) (h : L.val ≤ 72) : curve.public.to_bytes L x ⦃ r => bl r.val = beBytes L.val (num x.val) ⦄ := by
  unfold curve.public.to_bytes curve.public.to_bytes_loop
  apply range_loop (fun i (b : Std.Array U8 L) => ∀ j < i, (b.val[L.val - 1 - j]!).val = num x.val / 256 ^ j % 256) (by simp) (by simp)
  · intro i r b _ hi e inv
    simp only [curve.public.to_bytes_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨w, hw⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩; step as ⟨s, hs⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    step as ⟨z, hz⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    have l := b.property
    rw [hz, Array.set_val_eq]
    by_cases q : j = i.val
    · subst q
      rw [show L.val - 1 - i.val = v.val by omega, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, UScalar.cast_val_eq, hs,
        show 256 ^ i.val = 2 ^ (8 * i.val) by rw [pow_mul]; rfl, show 256 = 2 ^ 8 from rfl]
      refine Nat.eq_of_testBit_eq fun t => ?_
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_div_two_pow, num_bit]
      by_cases t0 : t < 8
      · rw [show (t + 8 * i.val) / 64 = a.val by omega, show (t + 8 * i.val) % 64 = d.val + t by omega, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, ← hw]; rfl
      · simp [t0, UScalarTy.numBits]
    · rw [← inv j (by omega), List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem!_eq_getElem?_getD]
  · intro r b e inv
    simp only [curve.public.to_bytes_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have l := b.property
    have : shown (bl b.val) = shown (beBytes L.val (num x.val)) := by
      rw [← beBytes_values]
      refine List.ext_getElem (by simp [shown, bl]) fun j h1 _ => ?_
      have h1 : j < L.val := by simpa [shown, bl] using h1
      have := inv (L.val - 1 - j) (by omega)
      rw [show L.val - 1 - (L.val - 1 - j) = j by omega, getElem!_pos _ _ (by omega)] at this
      simp [shown, bl, ← this]
    exact List.map_injective_iff.2 (fun a b e => UInt8.toNat_inj.1 (by simpa using e)) this

theorem generator_spec {C : Curve} {L : Usize} (h : L.val = 48 ∧ C = P384 ∨ L.val = 66 ∧ C = P521) :
    curve.public.generator L ⦃ r => ∃ x y : Nine, r.val = [x, y] ∧ num x.val = C.gx ∧ num y.val = C.gy ⦄ := by
  unfold curve.public.generator
  refine spec_bind PARAMETERS_spec fun a ea => ?_
  step as ⟨i, hi⟩
  have : i.val < 2 := by omega
  step as ⟨b, hb⟩; step as ⟨y, hy⟩; step as ⟨x, hx⟩
  have row : b.val.map (num ·.val) = [C.p, C.n, C.b, C.gx, C.gy] := by
    have := congrArg (·[i.val]?) ea
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simp; omega), ← hb] at this
    rcases h with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [show i.val = 0 by omega] at this; exact Option.some.inj this
    · rw [show i.val = 1 by omega] at this; exact Option.some.inj this
  have at' (j) (hj : j < b.val.length) := congrArg (·[j]?) row
  refine ⟨x, y, rfl, ?_, ?_⟩
  · have := at' 3 (by simp); rw [List.getElem?_map, List.getElem?_eq_getElem (by simp)] at this; exact hx ▸ Option.some.inj this
  · have := at' 4 (by simp); rw [List.getElem?_map, List.getElem?_eq_getElem (by simp)] at this; exact hy ▸ Option.some.inj this

end NistP.Small.Aeneas
