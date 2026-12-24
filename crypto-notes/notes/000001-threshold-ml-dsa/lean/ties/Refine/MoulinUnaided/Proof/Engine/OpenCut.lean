import Refine.MoulinUnaided.Proof.Engine.OpenSmall
/-! # src/engine/openings.rs: digits, limbs, thirds and constant terms -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.openings

/-- Digit k of a number, in [-22, 22]. -/
def dg (k : ℕ) (c : ℤ) : ℤ := (c + 8407562695312) / 45 ^ k % 45 - 22
theorem dg_le (k : ℕ) (c : ℤ) : |dg k c| ≤ 22 := by unfold dg; rw [abs_le]; omega
theorem dg_zero {k : ℕ} (h : k < 8) : dg k 0 = 0 := by unfold dg; interval_cases k <;> norm_num
def Digits (l : List (Array I8 8#usize)) (x : ℕ → ℤ) : Prop :=
  l.length = 16384 ∧ ∀ i < 16384, ∀ k < 8, (l[i]!.val[k]!).val = dg k (x i)
/-- Limb m of coefficient i. -/
def limbOf (x : ℕ → ℤ) (m i : ℕ) : ℤ := match m with
  | 0 => Int.bmod (x i) (prime 0) % 2 ^ 25 | 1 => Int.bmod (x i) (prime 0) / 2 ^ 25 | 2 => Int.bmod (x i) (prime 1)
  | 3 => Int.bmod (x i) (prime 2) | 4 => Int.bmod (x i) (prime 3) % 2 ^ 25 | _ => Int.bmod (x i) (prime 3) / 2 ^ 25
/-- The number modulo prime g that limbs write. -/
def join (g : ℕ) (f : ℕ → ℤ) : ℤ := match g with
  | 0 => f 0 + 2 ^ 25 * f 1 | 1 => f 2 | 2 => f 3 | _ => f 4 + 2 ^ 25 * f 5
theorem limb_le (x : ℕ → ℤ) (m i : ℕ) : |limbOf x m i| ≤ 2 ^ 33 := by
  have h (g : ℕ) (o : prime g % 2 = 1) := bmod_half (x i) o
  have h0 := h 0 rfl; have h1 := h 1 rfl; have h2 := h 2 rfl; have h3 := h 3 rfl
  simp only [prime, Nat.cast_ofNat, abs] at h0 h1 h2 h3
  unfold limbOf
  split <;> simp only [prime, abs] <;> omega
theorem join_limbs (x : ℕ → ℤ) {g : ℕ} (hg : g < 4) (i : ℕ) : join g (limbOf x · i) = Int.bmod (x i) (prime g) := by
  interval_cases g <;> simp only [join, limbOf] <;> omega
def third (m : ℕ) (x : ℤ) : ℤ := match m with | 0 => x % 2 ^ 40 | 1 => x / 2 ^ 40 % 2 ^ 40 | _ => x / 2 ^ 80
/-- Minus x, written so that its parts meet those of a factor. -/
def refl (x : ℕ → ℤ) (a : ℕ) : ℤ := if a % 128 ≤ a / 128 * 128 then -x (a / 128 * 128 - a % 128) else x (16384 - a % 128)
theorem low25 (u v : I64) (hv : v.val = 2 ^ 25 - 1) : (u &&& v).val = u.val % 2 ^ 25 := by
  have e : v.bv = 0x1ffffff#64 := BitVec.eq_of_toInt_eq (by show v.val = _; rw [hv]; rfl)
  have n : (u.bv &&& v.bv).toNat = u.bv.toNat % 2 ^ 25 := by
    rw [BitVec.toNat_and, e]; exact Nat.and_two_pow_sub_one_eq_mod _ 25
  show (u.bv &&& v.bv).toInt = u.bv.toInt % _
  have := u.bv.isLt
  simp only [BitVec.toInt_eq_toNat_cond, n] at *
  split <;> split <;> omega
theorem low40 (u v : I64) (hv : v.val = 2 ^ 40 - 1) : (u &&& v).val = u.val % 2 ^ 40 := by
  have e : v.bv = 0xffffffffff#64 := BitVec.eq_of_toInt_eq (by show v.val = _; rw [hv]; rfl)
  have n : (u.bv &&& v.bv).toNat = u.bv.toNat % 2 ^ 40 := by
    rw [BitVec.toNat_and, e]; exact Nat.and_two_pow_sub_one_eq_mod _ 40
  show (u.bv &&& v.bv).toInt = u.bv.toInt % _
  have := u.bv.isLt
  simp only [BitVec.toInt_eq_toNat_cond, n] at *
  split <;> split <;> omega
theorem bmod64 (x : ℤ) : Int.bmod x (2 ^ 64) ≡ x [ZMOD 2 ^ 64] := by exact_mod_cast bmod_modEq x (2 ^ 64)
theorem widen (x : I8) : (IScalar.cast .I64 x).val = x.val := by scalar_tac
theorem first_limb {g : Usize} (hg : g.val < 5) : Array.index_usize FIRST_LIMB g ⦃ a => a.val = [0, 2, 3, 4, 6][g.val]! ⦄ := by
  refine spec_mono (At.arr _ hg) fun a e => ?_
  rw [e]; unfold FIRST_LIMB
  interval_cases g.val <;> rfl

theorem digits_spec (x : I64) (h : |x.val| ≤ 8407562695312) : digits x ⦃ r => ∀ k < 8, (r.val[k]!).val = dg k x.val ⦄ := by
  rw [abs_le] at h
  unfold digits
  simp only [Std.lift, bind_tc_ok]
  have e8 : (UScalar.cast .U32 engine.params.DIGITS).val = 8 := by rw [UScalar.cast_val_eq, digits_val]; rfl
  refine spec_bind (core.num.I64.pow_spec _ _ (by rw [e8, radix_val]; norm_num)) fun a ha => ?_
  rw [e8, radix_val] at ha
  refine spec_bind (I64.div_spec (by simp) (by simp)) fun b hb => ?_
  have hb : b.val = 8407562695312 := by rw [hb, ha]; decide
  refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun c hc => ?_
  have hr : ((IScalar.hcast .U64 c).val : ℤ) = x.val + 8407562695312 := by rw [hcast64, hc, hb]; omega
  unfold digits_loop
  refine index_loop _ (fun i (s : U64 × Array I8 8#usize) => (s.1.val : ℤ) = (x.val + 8407562695312) / 45 ^ i ∧
    ∀ k < i, (s.2.val[k]!).val = dg k x.val) _ _ _ _ (by simp) ⟨by simpa using hr, by simp⟩ ?_ ?_
  · rintro i it it' ⟨r, out⟩ hi e ⟨h1, h2⟩
    rw [digits_val] at hi
    dsimp only at h1 h2
    simp only [digits_loop.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (U64.rem_spec r (by rw [radix_word]; decide)) fun m hm => ?_
    rw [radix_word] at hm
    have m8 : (UScalar.hcast .I8 m).val = m.val := by rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    refine spec_bind (I64.div_spec (by simp) (by simp)) fun q hq => ?_
    have q8 : (IScalar.cast .I8 q).val = 22 := by rw [IScalar.cast_val_eq, hq, radix_val]; rfl
    refine spec_bind (I8.sub_spec (by rw [m8, q8]; scalar_tac) (by rw [m8, q8]; scalar_tac)) fun d hd => ?_
    refine spec_bind (At.arr_set out hi d) fun out' ho => spec_bind (U64.div_spec r (by rw [radix_word]; decide)) fun r' hr' =>
      (spec_ok _).2 ⟨_, rfl, ?_, fun k hk => ?_⟩
    · rw [hr', radix_word, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity), ← h1]; simp
    · rw [ho, set_get _ _ _ (by simpa using hi)]
      split_ifs with c
      · rw [c, hd, m8, q8, hm, dg, ← h1]; simp
      · exact h2 k (by omega)
  · rintro it it' ⟨r, out⟩ e ⟨-, h⟩
    simp only [digits_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k hk => h k (digits_val ▸ hk)⟩
theorem two_words {a b : ℤ} (ha : -2 ^ 63 ≤ a ∧ a < 2 ^ 63) (hb : -2 ^ 63 ≤ b ∧ b < 2 ^ 63) : |a| < 2 ^ 126 ∧ |a + 2 ^ 25 * b| < 2 ^ 126 ∧
    Int.bmod (b * 2 ^ 25) (2 ^ 128) = 2 ^ 25 * b ∧ I128.min ≤ a + 2 ^ 25 * b ∧ a + 2 ^ 25 * b ≤ I128.max := by
  rw [I128.min_eq, I128.max_eq, abs_lt, abs_lt, mul_comm b, Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]
  omega
theorem wide_signed (w : U64) : (IScalar.cast .I128 (UScalar.hcast .I64 w)).val = signed w := by rw [← signed_hcast]; scalar_tac
theorem two_limbs (w w' : U64) : (do
    let s ← IScalar.cast .I128 (UScalar.hcast .I64 w') <<< LIMB_BITS
    IScalar.cast .I128 (UScalar.hcast .I64 w) + s) ⦃ y => y.val = signed w + 2 ^ 25 * signed w' ∧ |y.val| < 2 ^ 126 ⦄ := by
  have r := two_words (signed_range w) (signed_range w')
  have sz : I128.size = 2 ^ 128 := by simp [I128.size, I128.numBits]
  refine spec_bind (I128.ShiftLeft_spec _ _ (by unfold LIMB_BITS; decide)) fun s hs => ?_
  have hs : s.val = 2 ^ 25 * signed w' := by
    rw [hs.1, wide_signed, show LIMB_BITS.val = 25 by unfold LIMB_BITS; rfl, Int.shiftLeft_eq, sz, r.2.2.1]
  refine spec_mono (I128.add_spec (by rw [wide_signed, hs]; exact r.2.2.2.1) (by rw [wide_signed, hs]; exact r.2.2.2.2)) fun y hy => ?_
  rw [hy, wide_signed, hs]
  exact ⟨rfl, r.2.1⟩
theorem join_two {g f : ℕ} (q : g = 0 ∨ g = 3) (hf : f = [0, 2, 3, 4, 6][g]!) (F : ℕ → ℤ) : join g F = F f + 2 ^ 25 * F (f + 1) := by
  rcases q with rfl | rfl <;> subst hf <;> rfl
theorem join_one {g f : ℕ} (q : g = 1 ∨ g = 2) (hf : f = [0, 2, 3, 4, 6][g]!) (F : ℕ → ℤ) : join g F = F f := by
  rcases q with rfl | rfl <;> subst hf <;> rfl
theorem unlimb_spec {g a st : Usize} (hg : g.val < 4) {l : Slice U64} (room : a.val + st.val * 6 ≤ l.val.length + st.val - 1)
    (small : l.val.length < 2 ^ 30) (pos : 0 < st.val) :
    unlimb g l a st ⦃ r => (r.val : ℤ) = join g (fun m => signed l.val[a.val + st.val * m]!) % prime g ⦄ := by
  unfold unlimb
  refine prime_at hg fun p hp => spec_bind (first_limb (by omega)) fun f hf => ?_
  have f4 : f.val ≤ 4 := by rw [hf]; interval_cases g.val <;> decide
  have le : st.val * f.val ≤ st.val * 4 := Nat.mul_le_mul_left _ f4
  refine spec_bind (mul_is rfl (by omega)) fun b hb => spec_bind (add_is rfl (by omega)) fun c hc => ?_
  refine spec_bind (At.slice l (by omega)) fun w hw => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (add_is (n := g + 1) rfl (by omega)) fun g' hg' => spec_bind (first_limb (by omega)) fun f' hf' => ?_
  refine spec_bind (first_limb (by omega)) fun f'' hf'' => ?_
  refine spec_bind (sub_is (n := if g.val = 0 ∨ g.val = 3 then 2 else 1) (by rw [hf', hf'', hg']; interval_cases g.val <;> rfl)) fun d hd => ?_
  refine spec_bind (Pₘ := fun y => y.val = join g (fun m => signed l.val[a.val + st.val * m]!) ∧ |y.val| < 2 ^ 126)
    (ite_spec (fun q => ?_) fun q => (spec_ok _).2 ?_) fun y hy => hy.1 ▸ of_wide_spec hp y hy.2
  · have q : g.val = 0 ∨ g.val = 3 := by by_contra c; rw [if_neg c, q] at hd; simp at hd
    refine spec_bind (add_is rfl (by omega)) fun c' hc' => spec_bind (At.slice l (by omega)) fun w' hw' => ?_
    refine spec_mono (two_limbs w w') fun y hy => ⟨?_, hy.2⟩
    rw [hy.1, hw, hw', hc', hc, hb, add_assoc, ← Nat.mul_succ, join_two q hf]
  · have q : g.val = 1 ∨ g.val = 2 := by
      by_contra c; rw [if_pos (by omega)] at hd; exact q (UScalar.eq_of_val_eq hd)
    rw [wide_signed]
    refine ⟨?_, (two_words (signed_range w) (signed_range w)).1⟩
    rw [hw, hc, hb, join_one q hf]
variable [X : Ext]
theorem reflect_spec {g : Usize} (hg : g.val < 4) {x out : Slice U64} {z : ℕ → ℤ} (h : Words x.val 16384 fun i => z i % prime g)
    (ho : out.val.length = 16384) : reflect g x out ⦃ r => Words r.val 16384 fun a => refl z a % prime g ⦄ := by
  unfold reflect reflect_loop
  refine map_loop _ _ (u := fun i => (out.val[i]!).val) ⟨ho, fun _ _ => rfl⟩ n_val (fun a it it' s ha e hs _ => ?_) fun it it' s e => ?_
  · simp only [reflect_loop.body, e, bind_tc_ok]
    refine spec_bind (div_is base_val (by decide)) fun q hq => spec_bind (mul_is (n := a / 128 * 128) (by rw [hq, base_val]) (by omega))
      fun st hs' => spec_bind (rem_is base_val (by decide)) fun j hj => ?_
    refine spec_bind (Pₘ := fun w => (w.val : ℤ) = refl z a % prime g) (ite_spec (fun c => ?_) fun c => ?_) fun w hw =>
      spec_bind (At.slice_set s (by omega) w) fun s' e' => (spec_ok _).2 ⟨_, w, rfl, e', hw⟩
    · have c : j.val ≤ st.val := by scalar_tac
      refine prime_at hg fun p hp => spec_bind (sub_is (n := st - j) (by omega)) fun b hb => spec_bind (At.slice x (by rw [h.1]; omega)) fun y hy => ?_
      have e := h.2 b (by omega)
      rw [← hy] at e
      refine spec_mono (prime_sub hp _ y (by have := @prime_range g; simp; omega) (word_lt e)) fun w hw => ?_
      rw [hw, e, refl, if_pos (by omega), hb, hs', hj]
      rw [show ((0#u64).val : ℤ) = 0 from rfl, zero_sub]
      exact (Int.mod_modEq _ _).neg
    · have c : ¬ j.val ≤ st.val := by scalar_tac
      refine spec_bind (sub_is (n := 16384 - j) (by rw [n_val]; omega)) fun b hb => spec_mono (At.slice x (by rw [h.1]; omega)) fun y hy => ?_
      rw [hy, h.2 b (by omega), refl, if_neg (by omega), hb, hj]
  · simp only [reflect_loop.body, e, bind_tc_ok]; rfl
theorem constants_spec {d : Slice (Array I8 8#usize)} (hd : d.val.length = 16384) {x : Slice I64} {y : ℕ → ℤ} (hx : Ints x.val 16384 y)
    (small : ∀ i < 16384, |y i| ≤ 2 ^ 40) :
    constants d x ⦃ r => ∀ k < 8, (r.val[k]!).val = nega 16384 (fun i => (d.val[i]!.val[k]!).val) y 0 ⦄ := by
  let t (k i : ℕ) : ℤ := if i ≤ 0 then (d.val[i]!.val[k]!).val * y (0 - i) else -((d.val[i]!.val[k]!).val * y (16384 + 0 - i))
  unfold constants
  refine spec_bind (Pₘ := fun r => ∀ k < 8, (r.val[k]!).val ≡ t k 0 [ZMOD 2 ^ 64]) ?_ fun s hs => ?_
  · unfold constants_loop0
    refine index_loop _ (fun j (r : Array I64 8#usize) => ∀ k < j, (r.val[k]!).val ≡ t k 0 [ZMOD 2 ^ 64]) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' r hj e h
      rw [digits_val] at hj
      simp only [constants_loop0.body, e, bind_tc_ok, Std.lift]
      refine spec_bind (At.slice d (by simp [hd])) fun a ha => spec_bind (At.arr a hj) fun b hb => ?_
      refine spec_bind (At.slice x (by simp [hx.1])) fun c hc => spec_bind (At.arr_set r hj _) fun r' hr => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
      rw [hr, set_get _ _ _ (by simpa using hj)]
      split_ifs with q
      · rw [core.num.I64.wrapping_mul_val_eq, widen, hb, ha, hc, q, show (0#usize).val = 0 from rfl, hx.2 0 (by decide)]
        exact bmod64 _
      · exact h k (by omega)
    · intro it it' r e h
      simp only [constants_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun k hk => h k (digits_val ▸ hk)⟩
  unfold constants_loop1
  refine index_loop _ (fun i (r : Array I64 8#usize) => 1 ≤ i ∧ ∀ k < 8, (r.val[k]!).val ≡ ∑ j ∈ range i, t k j [ZMOD 2 ^ 64]) _ _ _ _
    (by rw [n_val]; simp) ⟨le_rfl, by simpa using hs⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h0, h⟩
    rw [n_val] at hi
    simp only [constants_loop1.body, e, bind_tc_ok]
    refine spec_bind (At.slice d (hd ▸ hi)) fun a ha => spec_bind (sub_is (n := 16384 - i) (by rw [n_val]; omega)) fun b hb => ?_
    refine spec_bind (At.slice x (by rw [hx.1]; omega)) fun v hv => ?_
    refine spec_bind (Pₘ := fun r => ∀ k < 8, (r.val[k]!).val ≡ ∑ j ∈ range (i + 1), t k j [ZMOD 2 ^ 64]) ?_ fun r' h' =>
      (spec_ok _).2 ⟨_, rfl, by omega, h'⟩
    unfold constants_loop1_loop0
    refine index_loop _ (fun j (r : Array I64 8#usize) => ∀ k < 8,
      (r.val[k]!).val ≡ ∑ j ∈ range (if k < j then i + 1 else i), t k j [ZMOD 2 ^ 64]) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
    · intro j it it' r hj e h
      rw [digits_val] at hj
      simp only [constants_loop1_loop0.body, e, bind_tc_ok, Std.lift]
      refine spec_bind (At.arr r hj) fun s hs => spec_bind (At.arr a hj) fun c hc => ?_
      refine spec_bind (At.arr_set r hj _) fun r' hr => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
      rw [hr, set_get _ _ _ (by simpa using hj)]
      have := h k hk
      by_cases q : k = j.val
      · rw [if_neg (by omega)] at this
        rw [if_pos q, if_pos (by omega), core.num.I64.wrapping_sub_val_eq, core.num.I64.wrapping_mul_val_eq, widen, sum_range_succ,
          hs, hc, ha, hv, hx.2 _ (by omega), hb, ← q]
        simp only [t]
        rw [if_neg (by omega), ← sub_eq_add_neg]
        exact (bmod64 _).trans (this.sub (bmod64 _))
      · rwa [if_neg q, if_congr (show k < j + 1 ↔ k < j by omega) rfl rfl]
    · intro it it' r e h
      simp only [constants_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun k hk => by simpa [digits_val, hk] using h k hk⟩
  · rintro it it' r e ⟨-, h⟩
    simp only [constants_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    have a : (r.val[k]!).val ≡ nega 16384 (fun i => (d.val[i]!.val[k]!).val) y 0 [ZMOD 2 ^ 64] := by
      have := h k hk; rwa [n_val] at this
    have b := nega_abs_le (x := fun i => (d.val[i]!.val[k]!).val) (a := 128) (fun i _ => by rw [abs_le]; scalar_tac) small
      (show 0 < 16384 by decide)
    have c : -2 ^ 63 ≤ (r.val[k]!).val ∧ (r.val[k]!).val < 2 ^ 63 := by scalar_tac
    rw [abs_le] at b; unfold Int.ModEq at a; push_cast at b; omega

theorem thirds_spec {l : Slice I128} {x : ℕ → ℤ} (h : Ints l.val 16384 x) (small : ∀ i < 16384, |x i| ≤ 2 ^ 118) :
    thirds l ⦃ r => Ints r.val (3 * 16384) fun n => third (n / 16384) (x (n % 16384)) ⦄ := by
  have ones : (do let a ← 1#i64 <<< 40#i32; a - 1#i64) ⦃ v => v.val = 2 ^ 40 - 1 ⦄ := by
    refine spec_bind (I64.ShiftLeft_IScalar_spec _ _ (by decide) (by decide)) fun a ha => ?_
    have : a.val = 2 ^ 40 := by rw [ha.1, I64.size, I64.numBits]; rfl
    exact spec_mono (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun _ e => by rw [e, this]; rfl
  unfold thirds
  refine spec_bind (mul_is (n := 3 * 16384) (by rw [n_val]; rfl) (by decide)) fun n hn => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  rw [secret_new, bind_tc_ok]
  unfold thirds_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec I64) => r.val.length = 3 * 16384 ∧ ∀ n < 3 * 16384, n % 16384 < i →
    (r.val[n]!).val = third (n / 16384) (x (n % 16384))) _ _ _ _ (by simp) ⟨by rw [hv.1, List.length_replicate, hn], by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    rw [n_val] at hi
    have xi : (l.val[i.val]!).val = x i := h.2 i hi
    simp only [thirds_loop.body, e, bind_tc_ok, Std.lift, deref_mut_eq]
    refine spec_bind (At.slice l (h.1 ▸ hi)) fun a ha => ?_
    rw [← LawfulMonad.bind_assoc]
    refine spec_bind ones fun m hm => spec_bind (At.vec_cell r (by omega)) fun ⟨_, k1⟩ ⟨_, e1⟩ => ?_
    refine spec_bind (At.slice l (h.1 ▸ hi)) fun b hb => spec_bind (I128.ShiftRight_IScalar_spec _ _ (by decide) (by decide)) fun b' hb' => ?_
    rw [← LawfulMonad.bind_assoc]
    refine spec_bind ones fun m' hm' => spec_bind (add_is (n := 16384 + i) (by rw [n_val]) (by omega)) fun j hj => ?_
    refine spec_bind (At.vec_cell _ (by rw [e1]; simp; omega)) fun ⟨_, k2⟩ ⟨_, e2⟩ => ?_
    refine spec_bind (At.slice l (h.1 ▸ hi)) fun c hc => spec_bind (I128.ShiftRight_IScalar_spec _ _ (by decide) (by decide)) fun c' hc' => ?_
    refine spec_bind (mul_is (n := 32768) (by rw [n_val]; rfl) (by decide)) fun o ho => ?_
    refine spec_bind (add_is (n := 32768 + i) (by rw [ho]) (by omega)) fun j' hj' => ?_
    refine spec_bind (At.vec_cell _ (by rw [e2, e1]; simp; omega)) fun ⟨_, k3⟩ ⟨_, e3⟩ => (spec_ok _).2 ⟨_, rfl, ?_, fun n lt q => ?_⟩
    · rw [e3, e2, e1]; simpa using h1
    have s := abs_le.1 (small i hi)
    rw [e3, e2, e1, set_get _ _ _ (by simp; omega), set_get _ _ _ (by simp; omega), set_get _ _ _ (by omega)]
    split_ifs with q1 q2 q3
    · rw [show n / 16384 = 2 by omega, show n % 16384 = i by omega, narrow64, hc'.1, hc, xi, Int.shiftRight_eq_div_pow]
      show Int.bmod (x i / (2 ^ 80 : ℕ)) _ = x i / 2 ^ 80
      exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    · rw [show n / 16384 = 1 by omega, show n % 16384 = i by omega, low40 _ _ hm', narrow64, hb'.1, hb, xi, Int.shiftRight_eq_div_pow]
      exact (bmod64 _).of_dvd (by norm_num)
    · rw [show n / 16384 = 0 by omega, show n % 16384 = i by omega, low40 _ _ hm, narrow64, ha, xi]
      exact (bmod64 _).of_dvd (by norm_num)
    · exact h2 n lt (by omega)
  · rintro it it' r e ⟨h1, h2⟩
    simp only [thirds_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun n lt => h2 n lt (by rw [n_val]; omega)⟩
theorem limbs_spec {r : ring.residues.Residues} {x : ℕ → ℤ} (h : Residues r .Q1 16384 x) :
    limbs r ⦃ l => Ints l.val (6 * 16384) fun n => limbOf x (n / 16384) (n % 16384) ⦄ := by
  unfold limbs
  refine spec_bind (mul_is (n := 6 * 16384) (by rw [n_val, limbs_val]) (by decide)) fun n hn => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  unfold limbs_loop0
  refine index_loop _ (fun g (l : alloc.vec.Vec I64) => l.val.length = 6 * 16384 ∧ ∀ n < 16384 * [0, 2, 3, 4, 6][g]!,
    (l.val[n]!).val = limbOf x (n / 16384) (n % 16384)) _ _ _ _ (by simp) ⟨by rw [hv.1, List.length_replicate, hn], by simp⟩ ?_ ?_
  · rintro g it it' l hg e ⟨h1, h2⟩
    have hg : g.val < 4 := hg
    simp only [limbs_loop0.body, e, bind_tc_ok, secret_deref]
    refine spec_bind (centred_row_spec h g 0#usize ring.N ⟨Nat.zero_le _, hg⟩ (by rw [n_val]; rfl)) fun c hc => ?_
    rw [n_val] at hc
    simp only [show (0#usize).val = 0 from rfl, zero_add] at hc
    refine spec_bind (first_limb (by omega)) fun f hf => ?_
    have f4 : f.val ≤ 4 := by rw [hf]; interval_cases g.val <;> decide
    refine spec_bind (mul_is (n := 16384 * f) (by rw [n_val]) (by omega)) fun a ha => ?_
    refine spec_bind (add_is (n := g + 1) rfl (by omega)) fun g' hg' => spec_bind (first_limb (by omega)) fun f' hf' => ?_
    refine spec_bind (first_limb (by omega)) fun f'' hf'' => ?_
    refine spec_bind (sub_is (n := if g.val = 0 ∨ g.val = 3 then 2 else 1) (by rw [hf', hf'', hg']; interval_cases g.val <;> rfl)) fun d hd => ?_
    rw [← hf] at h2
    refine ite_spec (fun q => ?_) fun q => ?_
    · have q : g.val = 1 ∨ g.val = 2 := by by_contra c; rw [if_pos (by omega), q] at hd; simp at hd
      have nx : [0, 2, 3, 4, 6][g.val + 1]! = f.val + 1 := by rw [hf]; rcases q with q | q <;> rw [q] <;> rfl
      refine spec_bind (add_is (n := a + 16384) (by rw [n_val]) (by omega)) fun b hb => ?_
      refine spec_bind (vec_part_mut l hb (by omega)) fun ⟨s, back⟩ ⟨s1, s3⟩ => ?_
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s (alloc.vec.Vec.deref c) (by simpa [hc.1] using s1)) fun s' e' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have p := s3 s' (fun n w => w.val = limbOf x (n / 16384) (n % 16384)) (by simp [e', hc.1]) fun i hi => by
        rw [e', deref_val, hc.2 i hi, ha, (at_row hi).1, (at_row hi).2, hf]
        rcases q with q | q <;> rw [q] <;> rfl
      refine ⟨p.1.trans h1, fun n lt => ?_⟩
      by_cases c : n < a.val
      · exact (congrArg _ (p.2.2 n (.inl c))).trans (h2 n (by omega))
      · exact p.2.1 n (by omega) (by omega)
    · have q : g.val = 0 ∨ g.val = 3 := by by_contra c; rw [if_neg c] at hd; exact q (UScalar.eq_of_val_eq hd)
      have nx : [0, 2, 3, 4, 6][g.val + 1]! = f.val + 2 := by rw [hf]; rcases q with q | q <;> rw [q] <;> rfl
      have lo (i : ℕ) : limbOf x f i = Int.bmod (x i) (prime g) % 2 ^ 25 ∧ limbOf x (f + 1) i = Int.bmod (x i) (prime g) / 2 ^ 25 := by
        rw [hf]; rcases q with q | q <;> rw [q] <;> exact ⟨rfl, rfl⟩
      refine spec_bind (Pₘ := fun l => l.val.length = 6 * 16384 ∧ ∀ n < 16384 * (f.val + 2),
        (l.val[n]!).val = limbOf x (n / 16384) (n % 16384)) ?_ fun l' h' => (spec_ok _).2 ⟨_, rfl, nx ▸ h'⟩
      unfold limbs_loop0_loop0
      refine index_loop _ (fun i (l : alloc.vec.Vec I64) => l.val.length = 6 * 16384 ∧ ∀ n < 16384 * (f.val + 2),
        n < 16384 * f.val ∨ n % 16384 < i → (l.val[n]!).val = limbOf x (n / 16384) (n % 16384)) _ _ _ _ (by simp)
        ⟨h1, fun n _ c => h2 n (by simpa using c)⟩ ?_ ?_
      · rintro i it it' l hi e ⟨h1, h2⟩
        rw [n_val] at hi
        simp only [limbs_loop0_loop0.body, e, bind_tc_ok, secret_deref, Std.lift]
        refine spec_bind (At.vec c (hc.1 ▸ hi)) fun u hu => spec_bind (I64.ShiftLeft_spec _ _ (by unfold LIMB_BITS; decide)) fun o ho => ?_
        have : o.val = 2 ^ 25 := by rw [ho.1, I64.size, I64.numBits]; unfold LIMB_BITS; rfl
        refine spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun m hm => ?_
        refine spec_bind (add_is (n := a + i) rfl (by omega)) fun j hj => spec_bind (At.vec_cell l (by omega)) fun ⟨_, k1⟩ ⟨_, e1⟩ => ?_
        refine spec_bind (At.vec c (hc.1 ▸ hi)) fun u' hu' => spec_bind (I64.ShiftRight_spec _ _ (by unfold LIMB_BITS; decide)) fun w hw => ?_
        refine spec_bind (add_is (n := a + 16384) (by rw [n_val]) (by omega)) fun b hb => ?_
        refine spec_bind (add_is (n := a + 16384 + i) (by rw [hb]) (by omega)) fun j' hj' => ?_
        refine spec_bind (At.vec_cell _ (by rw [e1]; simp; omega)) fun ⟨_, k2⟩ ⟨_, e2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, fun n lt q => ?_⟩
        · rw [e2, e1]; simpa using h1
        rw [e2, e1, set_get _ _ _ (by simp; omega), set_get _ _ _ (by omega)]
        split_ifs with q1 q2
        · rw [show n / 16384 = f + 1 by omega, show n % 16384 = i by omega, (lo i).2, hw.1, hu', hc.2 i hi, Int.shiftRight_eq_div_pow]
          unfold LIMB_BITS; rfl
        · rw [show n / 16384 = f by omega, show n % 16384 = i by omega, (lo i).1, low25 _ _ (by rw [hm, this]; rfl), hu, hc.2 i hi]
        · exact h2 n lt (by omega)
      · rintro it it' l e ⟨h1, h2⟩
        simp only [limbs_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h1, fun n lt => h2 n lt (by rw [n_val]; omega)⟩
  · rintro it it' l e ⟨h1, h2⟩
    simp only [limbs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
end Refine.MoulinUnaided.Engine.Op
