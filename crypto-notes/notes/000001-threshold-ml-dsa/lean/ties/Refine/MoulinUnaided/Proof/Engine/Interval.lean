import Refine.MoulinUnaided.Proof.Engine.Draws
/-! # Interval masks, the test on the inner range, and the nearest integer -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii word)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.sample

theorem outside_spec {iv h m} (hi : IntervalIs iv h m) (hm : m ≤ h ∧ h < 2 ^ 160) (x) (hx : |Ring.big x| < 2 ^ 180) :
    Interval.outside iv x ⦃ r => Mask r (¬ Inner h m (Ring.big x)) ⦄ := by
  obtain ⟨e1, e2⟩ := hi
  have h1 : (m : ℤ) ≤ h := by exact_mod_cast hm.1
  have h2 : (h : ℤ) < 2 ^ 160 := by exact_mod_cast hm.2
  have h0 : (0 : ℤ) ≤ m := Int.natCast_nonneg _
  rw [abs_lt] at hx
  unfold Interval.outside
  refine spec_bind (big_sub _ _) fun inner hin => ?_
  rw [e1, e2, wrap_eq (abs_lt.2 ⟨by omega, by omega⟩)] at hin
  refine spec_bind (big_negate _) fun low hl => ?_
  rw [hin, wrap_eq (abs_lt.2 ⟨by omega, by omega⟩)] at hl
  refine spec_bind (less_spec _ _ (abs_lt.2 ⟨by omega, by omega⟩)) fun a ha => ?_
  refine spec_bind (less_spec _ _ (abs_lt.2 ⟨by omega, by omega⟩)) fun b hb => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec.ret ((ha.or hb.not).congr ?_)
  rw [hl, hin]; unfold Moulin.Engine.Inner; omega
theorem near_spec (x) (hx : |Ring.big x| < 2 ^ 180) {y : U64} {z : Fp} (hy : Word y z) :
    engine.sample.near x y ⦃ r => Ring.big r = Ring.big x + (z - Ring.big x).valMinAbs ⦄ := by
  unfold engine.sample.near
  simp only [fp_value, bind_tc_ok]
  refine spec_bind field_spec fun p hp => spec_bind (of_big_spec hp x) fun a ha => ?_
  have pos : (0 : ℤ) < Moulin.P := by decide
  have la : a.val < Moulin.P := by have := Int.emod_lt_of_pos (Ring.big x) pos; omega
  refine spec_bind field_spec fun p hp => spec_bind (prime_sub hp y a hy.lt la) fun b hb => ?_
  have lb : b.val < Moulin.P := by have := Int.emod_lt_of_pos ((y.val : ℤ) - a.val) pos; omega
  refine spec_bind field_spec fun p hp => spec_bind (prime_centre hp b lb) fun c hc => ?_
  have e : (z - Ring.big x : Fp) = (b.val : ℕ) := by
    rw [← Int.cast_natCast, hb, ha, ZMod.intCast_mod, Int.cast_sub, ZMod.intCast_mod, Int.cast_natCast, hy.cast]
  have v : c.val = (z - Ring.big x : Fp).valMinAbs := by
    rw [e, hc, ZMod.valMinAbs_def_pos, ZMod.val_cast_of_lt lb, Int.bmod_def, Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [Moulin.P] at *
    split_ifs <;> omega
  have := bmod_half (b.val : ℤ) (m := Moulin.P) (by decide)
  refine spec_bind (from_i64_spec c) fun w hw => spec_mono (big_add x w) fun r hr => ?_
  rw [← hc] at this
  rw [hr, hw, ← v, wrap_eq ((abs_add_le _ _).trans_lt (by simp only [Moulin.P] at this; omega))]

/-- The three words of a number, and the number of three words. -/
def piece64 (N j : ℕ) : ℕ := N / 2 ^ (64 * j) % 2 ^ 64
theorem join64 {a b c N : ℕ} (hN : N < 2 ^ 191) (h0 : a = piece64 N 0) (h1 : b = piece64 N 1) (h2 : c = piece64 N 2) :
    (a + 2 ^ 64 * b + 2 ^ 128 * c : ℤ) = N := by
  simp only [piece64, Nat.reduceMul, Nat.reducePow] at *
  omega
theorem big_pieces {x : ring.int192.I192} {N : ℕ} (hN : N < 2 ^ 191) (h : ∀ j < 3, (x.val[j]!).val = piece64 N j) : Ring.big x = N := by
  unfold Ring.big
  simp only [Nat.cast_ofNat]
  rw [join64 hN (h 0 (by norm_num)) (h 1 (by norm_num)) (h 2 (by norm_num))]
  exact wrap_eq (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hN)
theorem pieces_big {x : ring.int192.I192} {N : ℕ} (h : Ring.big x = N) : ∀ j < 3, (x.val[j]!).val = piece64 N j := by
  obtain ⟨a, b, c, rfl⟩ := three x
  have := lt64 a; have := lt64 b; have := lt64 c
  rw [big_three] at h
  intro j hj
  interval_cases j <;> simp only [piece64] <;> split_ifs at h <;> simp <;> omega
theorem masked_spec (a : Array U8 24#usize) {len : Usize} (hl : len.val ≤ 24) {mask} {b : ℕ} (hb : b ≤ 190)
    (hm : Ring.big mask = (2 ^ b - 1 : ℕ)) :
    engine.sample.masked a len mask ⦃ x => Ring.big x = (Rust.number ((bytes a.val).take len.val) % 2 ^ b : ℕ) ⦄ := by
  have la : a.val.length = 24 := a.property
  unfold engine.sample.masked masked_loop
  refine spec_bind (index_loop _ (fun k (x : ring.int192.I192 × Array U64 3#usize) => x.1 = mask ∧
    ∀ j < 3, (x.2.val[j]!).val = piece64 (Rust.number ((bytes a.val).take k) % 2 ^ b) j)
    (fun w => ∀ j < 3, (w.val[j]!).val = piece64 (Rust.number ((bytes a.val).take len.val) % 2 ^ b) j) _ _ _ (by simp)
    ⟨rfl, fun j hj => by interval_cases j <;> simp [piece64, Rust.number]⟩ ?_ ?_) fun w hw =>
    spec.ret (big_pieces ((Nat.mod_lt _ (Nat.two_pow_pos b)).trans (Nat.pow_lt_pow_right (by decide) (by omega))) hw)
  · rintro i it it' ⟨_, w⟩ hi e ⟨rfl, hw⟩
    simp only [masked_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨y, hy⟩
    step as ⟨r, hr⟩
    step as ⟨k, hk⟩
    step as ⟨z, hz⟩
    step as ⟨q, hq⟩
    step as ⟨m, hm'⟩
    step as ⟨q', hq'⟩
    step as ⟨old, ho⟩
    step as ⟨w', hw'⟩
    refine ⟨_, rfl, rfl, fun j hj => ?_⟩
    have cy : (UScalar.cast .U64 y).val = y.val := by scalar_tac
    have y8 : y.val < 2 ^ 8 := by scalar_tac
    have lt := number_lt ((bytes a.val).take i.val)
    rw [List.length_take, bytes_length, la, Nat.min_eq_left (by omega)] at lt
    replace lt := lt.trans_eq (pow_mul 2 8 i.val).symm
    have next : Rust.number ((bytes a.val).take (i.val + 1)) = y.val * 2 ^ (8 * i.val) ||| Rust.number ((bytes a.val).take i.val) := by
      rw [or_add lt, List.take_succ_eq_append_getElem (by rw [bytes_length]; omega), Rust.number, List.map_append,
        Nat.ofDigits_append, ← Rust.number, List.length_map, List.length_take_of_le (by rw [bytes_length]; omega), pow_mul]
      simp [bytes, hy, Nat.mul_comm, Nat.add_comm]
    have mq := pieces_big hm q.val (by omega)
    have oq := hw q'.val (by omega)
    rw [getElem!_pos _ _ (by simp; omega), ← hm'] at mq
    rw [getElem!_pos _ _ (by simp; omega), ← ho] at oq
    have high {t} (ht : 8 ≤ t) : y.val.testBit t = false := Nat.testBit_lt_two_pow (y8.trans_le (Nat.pow_le_pow_right (by decide) ht))
    have new : (w'.val[j]!).val = if q'.val = j then old.val ||| (z.val &&& m.val) else (w.val[j]!).val := by
      rw [hw', getElem!_pos _ j (by simp; omega), getElem!_pos w.val j (by simp; omega)]
      simp only [Array.set_val_eq, List.getElem_set]
      split_ifs <;> simp
    rw [new, next]
    refine Nat.eq_of_testBit_eq fun t => ?_
    split_ifs with c
    · rw [oq, mq, hz, cy, U64.size_eq, Nat.shiftLeft_eq, c, show q.val = j by omega]
      simp only [piece64, Nat.testBit_or, Nat.testBit_and, show 18446744073709551616 = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
      by_cases c1 : k.val ≤ t
      · rw [show t + 64 * j - 8 * i.val = t - k.val by omega, decide_eq_true c1, decide_eq_true (show 8 * i.val ≤ t + 64 * j by omega)]
        cases decide (t < 64) <;> cases decide (t + 64 * j < b) <;> simp [Bool.or_comm]
      · rw [decide_eq_false c1, decide_eq_false (show ¬ 8 * i.val ≤ t + 64 * j by omega)]
        simp
    · rw [hw j hj]
      simp only [piece64, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow]
      by_cases c1 : t < 64 ∧ 8 * i.val ≤ t + 64 * j
      · rw [high (by omega)]; simp
      · by_cases c2 : t < 64
        · rw [decide_eq_false (show ¬ 8 * i.val ≤ t + 64 * j by omega)]; simp
        · simp [c2]
  · rintro it it' ⟨_, w⟩ e ⟨rfl, hw⟩
    simp only [masked_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hw⟩

variable [X : Ext] {H : Calls} (hH : Serves H) {d : Draws} {v : Str} {s : String} (hv : bytes v.val = ascii s)
  (k n : Usize) (hk : k.val < 2 ^ 14) (hn : n.val < 2 ^ 20)
include hH hv hk hn
theorem interval_spec {iv h m} (hi : IntervalIs iv h m) (hh : h = 9 * 2 ^ 152 ∨ h = 3 * 2 ^ 47) :
    engine.sample.interval d v k iv n ⦃ r => Bigs r.val n (Engine.interval H (bytes d.val) h s k) ∧
      ∀ i, |Engine.interval H (bytes d.val) h s k i| ≤ h ⦄ := by
  obtain ⟨b, hb, room, pos, most, small⟩ : ∃ b, Nat.size (2 * h) = b ∧ 2 ^ (8 * ((b + 7) / 8 - 1)) ≤ 2 * h ∧ 0 < b ∧ b ≤ 157 ∧
      h < 2 ^ 156 := by
    rcases hh with rfl | rfl
    exacts [⟨157, size_eq (k := 156) (by decide) (by decide), by decide⟩, ⟨50, size_eq (k := 49) (by decide) (by decide), by decide⟩]
  have small' : (h : ℤ) < 2 ^ 156 := by exact_mod_cast small
  have h0 : (0 : ℤ) ≤ h := Int.natCast_nonneg _
  unfold engine.sample.interval Engine.interval
  refine spec_bind (first_yields (show H = Wire.calls from hH) hv hk) fun st y => ?_
  rw [hb]
  generalize stream H (bytes d.val) s (4 * k) = f at *
  refine spec_bind (shl_spec _ _ (by decide)) fun range hr => ?_
  have hr : Ring.big range = (2 * h : ℕ) := by
    rw [hr, hi.1, wrap_eq (abs_lt.2 ⟨by simp; omega, by simp; omega⟩)]; simp [mul_comm]
  have bits := bits_spec range (by omega)
  rw [hr, Int.toNat_natCast, hb] at bits
  refine spec_bind bits fun i hi' => ?_
  have ci : (UScalar.cast .Usize i).val = i.val := by scalar_tac
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i2, h2⟩
  step as ⟨w, hw⟩
  rw [h2, ci, hi'] at hw
  refine spec_bind bits fun i3 h3 => spec_bind (pow2_spec i3 (by omega)) fun top ht => spec_bind (big_sub _ _) fun mask hm => ?_
  have le : (2 : ℤ) ^ b ≤ 2 ^ 157 := pow_le_pow_right₀ (by decide) most
  have one : (0 : ℤ) < 2 ^ b := by positivity
  have hm : Ring.big mask = (2 ^ b - 1 : ℕ) := by
    rw [hm, ht, h3, big_one, wrap_eq (abs_lt.2 ⟨by omega, by omega⟩), Nat.cast_sub Nat.one_le_two_pow]; simp
  simp only [secret_new, bind_tc_ok]
  have hpos : 0 < h := by rcases hh with rfl | rfl <;> norm_num
  refine spec_mono (P₀ := fun r => Bigs r.val n fun j => kept b (2 * h) f j h - h) ?_ fun r hr => ⟨hr, fun j => by
    have := kept_lt (b := b) (m := 2 * h) (f := f) (z := h) ⟨h0, by push_cast; omega⟩ j
    push_cast at this; exact abs_le.2 ⟨by omega, by omega⟩⟩
  unfold interval_loop
  refine ghost_loop (fun c (x : moulin_core.hash.Stream × Array U8 24#usize × alloc.vec.Vec ring.int192.I192 × Usize) => ∃ t j,
    Yields x.1 (past (after b (2 * h) f j) ((b + 7) / 8 * t)) ∧ j ≤ n.val ∧ Bigs x.2.2.1.val j (fun j => kept b (2 * h) f j h - h) ∧
    t ≤ lastTry b (2 * h) (after b (2 * h) f j) ∧ t + x.2.2.2.val = 1024 ∧ c = (n.val - j) * 1025 + x.2.2.2.val)
    ⟨0, 0, by rwa [Nat.mul_zero, past_zero], Nat.zero_le _, ⟨rfl, nofun⟩, Nat.zero_le _, by simp [tries_val], rfl⟩ ?_
  rintro c ⟨st, a, out, left⟩ ⟨t, j, y, hj, ho, early, cnt, hc⟩
  simp only at y ho cnt hc
  obtain ⟨top', fin, -⟩ := lastTry_facts b (2 * h) (after b (2 * h) f j)
  have value : kept b (2 * h) f j h = if word b (after b (2 * h) f j) (lastTry b (2 * h) (after b (2 * h) f j)) < 2 * h then
      (word b (after b (2 * h) f j) (lastTry b (2 * h) (after b (2 * h) f j)) : ℤ) else h := rfl
  have next : after b (2 * h) f (j + 1) =
      past (after b (2 * h) f j) ((b + 7) / 8 * (lastTry b (2 * h) (after b (2 * h) f j) + 1)) := rfl
  have least {t} := @lastTry_eq b (2 * h) t (after b (2 * h) f j)
  generalize eN : lastTry b (2 * h) (after b (2 * h) f j) = N at *
  generalize eg : after b (2 * h) f j = g at *
  simp only [interval_loop.body, secret_deref, deref_mut_eq, bind_tc_ok, ct.open, Std.uncurry_apply_pair]
  split
  swap
  · rename_i ge
    have : j = n.val := by have := ho.1; scalar_tac
    exact spec.ret (.inr ⟨_, rfl, this ▸ ho⟩)
  rename_i lt
  have lt : j < n.val := by have := ho.1; scalar_tac
  refine spec_bind (Wire.start_mut _ w (by show _ ≤ 24; omega)) ?_
  rintro ⟨u, back⟩ ⟨hu, hback⟩
  have len : a.val.length = 24 := a.property
  have ul : u.val.length = w.val := by rw [show u.val = _ from hu]; simp; omega
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (fill_yields y u) ?_
  rintro ⟨s1, u1⟩ ⟨e1, y1⟩
  rw [ul] at e1 y1
  have l1 : u1.val.length = w.val := by rw [← bytes_length, show bytes u1.val = _ from e1]; simp [moulin_core.Xof.first]
  simp only [Std.uncurry_apply_pair]
  have y1 : Yields s1 (past g ((b + 7) / 8 * (t + 1))) := by rw [Nat.mul_succ, ← past_past, ← hw]; exact hw ▸ y1
  refine spec_bind (masked_spec _ (by omega) (by omega) hm) fun x hx => ?_
  rw [hback u1 l1, bytes_append, List.take_left' (by rw [bytes_length, l1]), show bytes u1.val = _ from e1, hw, ← word_first,
    word_past, Nat.add_zero] at hx
  have wl : (word b g t : ℤ) < 2 ^ 157 := lt_of_lt_of_le (by exact_mod_cast Nat.mod_lt _ (Nat.two_pow_pos b)) le
  have w0 : (0 : ℤ) ≤ word b g t := Int.natCast_nonneg _
  clear le one
  refine spec_bind (less_spec _ _ (by rw [hx, hr, Nat.cast_mul, Nat.cast_ofNat]; exact abs_lt.2 ⟨by linarith, by linarith⟩)) fun i2 h2 => ?_
  rw [hx, hr, Nat.cast_lt] at h2
  have tries := tries_val
  have drop : (n.val - (j + 1)) * 1025 + ring.prime.TRIES.val < c := by clear * - hc lt cnt top' early tries; omega
  step as ⟨left', hl, _⟩
  have drop' : (n.val - j) * 1025 + left'.val < c := by clear * - hc hl cnt top' early; omega
  have push (z : ring.int192.I192) (e : N = t) (hz : Ring.big z = kept b (2 * h) f j h - h) :
      (do let out1 ← moulin_core.secret.SecretVec.push ring.int192.I192.Insts.ZeroizeDefaultIsZeroes out z
          ok (ControlFlow.cont (s1, back u1, out1, ring.prime.TRIES))) ⦃ (r : ControlFlow _ (alloc.vec.Vec ring.int192.I192)) =>
        (∃ s' k, r = .cont s' ∧ k < c ∧ ∃ t j, Yields s'.1 (past (after b (2 * h) f j) ((b + 7) / 8 * t)) ∧ j ≤ n.val ∧
          Bigs s'.2.2.1.val j (fun j => kept b (2 * h) f j h - h) ∧ t ≤ lastTry b (2 * h) (after b (2 * h) f j) ∧ t + s'.2.2.2.val = 1024 ∧
          k = (n.val - j) * 1025 + s'.2.2.2.val) ∨ ∃ y, r = .done y ∧ Bigs y.val n fun j => kept b (2 * h) f j h - h ⦄ :=
    spec_bind (secret_push _ out z (by have := ho.1; scalar_tac)) fun out' e' =>
      spec.ret (.inl ⟨_, _, rfl, drop, 0, j + 1, by rwa [Nat.mul_zero, past_zero, next, e], lt,
        ⟨by simp [e', ho.1], fun i lo => by
          by_cases c : i = j
          · beta_reduce
            rw [e', c, ← ho.1, getElem!_pos _ _ (by simp), List.getElem_concat_length rfl, ho.1, hz]
          · have := ho.1
            rw [e', getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos out.val i (by omega)]
            exact ho.2 i (by omega)⟩, Nat.zero_le _, by simp [tries], rfl⟩)
  split
  · rename_i ne
    have hit : word b g t < 2 * h := not_not.1 fun c => by simp [h2.eq_zero.2 c] at ne
    have e := least early (.inl hit)
    refine spec_bind (big_sub _ _) fun z hz => push z e ?_
    have size := hi.1
    rw [hz, hx, size, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩), value, e, if_pos hit]
  rename_i ne
  have miss : ¬ word b g t < 2 * h := h2.eq_zero.1 (by simpa only [bne_iff_ne, ne_eq, not_not] using ne)
  split
  · have e := least early (.inr (by scalar_tac))
    exact push _ e (by rw [big_zero, value, e, if_neg miss, sub_self])
  · have more : left'.val ≠ 0 := by scalar_tac
    have ne : t ≠ N := fun e => by subst e; have := fin.resolve_left miss; omega
    exact spec.ret (.inl ⟨_, _, rfl, drop', t + 1, j, eg ▸ y1, hj, ho, by rw [eg, eN]; clear * - ne early; omega,
      by dsimp only; clear * - hl cnt top' early; omega, rfl⟩)
end Refine.MoulinUnaided.Engine
