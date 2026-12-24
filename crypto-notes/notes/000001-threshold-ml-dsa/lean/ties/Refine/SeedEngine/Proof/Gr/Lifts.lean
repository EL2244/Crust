import Refine.SeedEngine.Proof.Gr.Scaled
/-! # Lifted bits -/
noncomputable section
namespace Refine.SeedEngine.Proof.Gr
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset
open Roots (set_same set_other sget vget vmut)
variable {R : Type} [CommRing R] {m : ℕ} {z : R}

theorem cut_spec (v : Slice U64) (n : Usize) (h : n.val < 64) : lifts.cut v n ⦃ r => nats r.val = (nats v.val).map (· % 2 ^ n.val) ⦄ := by
  unfold lifts.cut lifts.cut_loop
  refine spec_mono (each_loop _ (fun j (x : U64) => x.val = (v.val[j]!).val % 2 ^ n.val) _ _ (by simp) ?_ ?_) fun r ⟨l, p, _⟩ => ?_
  · rintro i it it' y hi nx l e
    have hi : i.val < v.val.length := by simpa using hi
    simp only [lifts.cut_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k, hk⟩
    simp only [sget y i (by omega), lift, bind_tc_ok]
    step as ⟨t, ht⟩
    refine ⟨_, ?_, by rw [ht]⟩
    rw [Scalar.and_low hk, e]
  · rintro it it' y nx
    simp only [lifts.cut_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · refine List.ext_getElem (by simp [l]) fun j h1 h2 => ?_
    have hj : j < v.val.length := by simpa using h2
    rw [← getElem!_pos (nats r.val) j h1, nats_at, p j (by simpa using hj), List.getElem_map, ← getElem!_pos (nats v.val) j (by simpa using hj), nats_at]

/-- One turn of the rule for the root doubles the precision of the root and of the inverse of the slope. -/
theorem root_step {θ x h h' : R} {k : ℕ} (hk : 1 ≤ k) (ev : 2 ∣ x) (f : (2 : R) ^ k ∣ x ^ 2 + x - θ) (e : (2 : R) ^ k ∣ (1 - (x * 2 + 1) * h) ^ 2)
    (hh : h' = h * (2 - (x * 2 + 1) * h) * (2 - (x * 2 + 1) * (h * (2 - (x * 2 + 1) * h)))) :
    2 ∣ x - (x * x + x - θ) * h' ∧ (2 : R) ^ (2 * k) ∣ (x - (x * x + x - θ) * h') ^ 2 + (x - (x * x + x - θ) * h') - θ ∧
      (2 : R) ^ (2 * k) ∣ (1 - ((x - (x * x + x - θ) * h') * 2 + 1) * h') ^ 2 := by
  obtain ⟨a, ha⟩ := f
  obtain ⟨b, hb⟩ := e
  have e4 : 1 - (x * 2 + 1) * h' = (2 ^ k * b) ^ 2 := by rw [← hb, hh]; ring
  have fx : x * x + x - θ = 2 ^ k * a := by rw [← ha]; ring
  rw [fx, two_mul k, pow_add]
  refine ⟨dvd_sub ev (((dvd_pow_self 2 (by omega)).mul_right _).mul_right _), ⟨a * 2 ^ k * b ^ 2 + a ^ 2 * h' ^ 2, ?_⟩,
    ⟨(2 ^ k * b ^ 2 + 2 * a * h' ^ 2) ^ 2, ?_⟩⟩
  · linear_combination ha + 2 ^ k * a * e4
  · rw [show 1 - ((x - 2 ^ k * a * h') * 2 + 1) * h' = 2 ^ k * (2 ^ k * b ^ 2 + 2 * a * h' ^ 2) by linear_combination e4]; ring

theorem root_spec (two : (2 : R) ^ 64 = 0) (θ : U64) (ev : 2 ∣ (θ.val : R)) : lifts.root θ ⦃ x h =>
    2 ∣ (x.val : R) ∧ (x.val : R) ^ 2 + x.val = θ.val ∧ (-1 - 2 * (x.val : R)) * h.val = 1 ⦄ := by
  unfold lifts.root lifts.root_loop
  refine spec_bind (signed_loop _ 6 (fun k (s : U64 × U64) => 2 ∣ (s.1.val : R) ∧ (2 : R) ^ 2 ^ k ∣ (s.1.val : R) ^ 2 + s.1.val - θ.val ∧
      (2 : R) ^ 2 ^ k ∣ (1 - ((s.1.val : R) * 2 + 1) * s.2.val) ^ 2)
    (fun s => 2 ∣ (s.1.val : R) ∧ (s.1.val : R) ^ 2 + s.1.val - θ.val = 0 ∧ (1 - ((s.1.val : R) * 2 + 1) * s.2.val) ^ 2 = 0)
    _ _ _ rfl rfl ⟨by simp, by simpa using ev, by simp⟩ ?_ ?_) ?_
  · rintro k u it it' ⟨x, h⟩ - - nx ⟨p1, p2, p3⟩
    simp only [lifts.root_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [add64 two, sub64 two, mul64 two, show (2#u64 : U64).val = 2 from rfl, show (1#u64 : U64).val = 1 from rfl, Nat.cast_ofNat, Nat.cast_one]
    rw [pow_succ 2 k, mul_comm (2 ^ k)]
    exact root_step Nat.one_le_two_pow p1 p2 p3 rfl
  · rintro it it' ⟨x, h⟩ nx ⟨p1, p2, p3⟩
    simp only [lifts.root_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show 2 ^ 6 = 64 from rfl, two, zero_dvd_iff] at p2 p3
    exact (spec_ok _).2 ⟨_, rfl, p1, p2, p3⟩
  · rintro ⟨x, h⟩ ⟨p1, p2, p3⟩
    simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
    step as ⟨r, hr⟩
    dsimp only at p1 p2 p3
    refine ⟨p1, sub_eq_zero.1 p2, ?_⟩
    rw [hr, cast_mod two, Nat.cast_sub (show _ ≤ 2 ^ 64 from (UScalar.hBounds (ty := .U64) _).le)]
    simp only [add64 two, sub64 two, mul64 two, show (2#u64 : U64).val = 2 from rfl, show (1#u64 : U64).val = 1 from rfl, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_pow, two]
    linear_combination -p3

theorem bit_spec (kept : Option (Slice U64)) (i : Usize) (h : ∀ e, kept = some e → i.val < 64 * e.val.length) :
    lifts.bit kept i ⦃ r => r.val = (keptBit kept i.val).toNat ⦄ := by
  unfold lifts.bit
  cases kept with
  | none => simp [keptBit]
  | some e =>
    have := h e rfl
    dsimp only
    step as ⟨a, ha⟩
    simp only [sget e a (by omega), bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    rw [UScalar.val_and, hc, keptBit, bit_eq, ha, hb]
    exact bit_val ..

/-- The factor and the constant, for a square whose lowest bit is cleared first. -/
theorem line_spec {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 64) (θ e w : U64) (b : Bool) (he : e.val = b.toNat) : lifts.line θ e w ⦃ f s => Even θ.val →
    (f.val : Zn n) = Ring.inverse (-1 - 2 * evenRoot n θ.val) * (1 - 2 * b.toNat) * w.val ∧ (s.val : Zn n) = b.toNat * w.val - f.val * evenRoot n θ.val ⦄ := by
  have two := two_pow_zero (two_pow_Z n) hn
  unfold lifts.line
  step as ⟨i, hi⟩
  step as ⟨t, ht⟩
  have ti : t.val = θ.val / 2 * 2 := by
    have : i.val = (2 ^ 63 - 1) <<< 1 := by rw [hi]; rfl
    rw [ht, UScalar.val_and, this]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, ← pow_one 2, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
    rcases j with _ | j
    · simp
    by_cases c : j < 63
    · simp [c]
    · have : θ.val < 2 ^ (j + 1) := θ.hBounds.trans_le (Nat.pow_le_pow_right two_pos (by simp [UScalarTy.numBits]; omega))
      simp [c, Nat.testBit_lt_two_pow this]
  refine spec_bind (root_spec two t (by rw [ti]; push_cast; exact dvd_mul_left ..)) ?_
  rintro ⟨x, h⟩ ⟨p1, p2, p3⟩
  have := b.toNat_le
  simp only [Std.uncurry_apply_pair]
  step as ⟨d, hd⟩
  simp only [lift, bind_tc_ok, spec_ok]
  intro ev
  obtain ⟨u, hu⟩ := ev
  rw [show t.val = θ.val by omega] at p2
  rw [← eq_evenRoot h1 p1 p2, inverse_eq p3]
  simp only [sub64 two, mul64 two, hd, he]
  simp

/-- The factor and the constant of lane i. -/
def Line (n : ℕ) (squares : List U64) (kept : Option (Slice U64)) (w : U64) (i : ℕ) (f s : U64) : Prop := Even (squares[i]!).val →
  (f.val : Zn n) = Ring.inverse (-1 - 2 * evenRoot n (squares[i]!).val) * (1 - 2 * (keptBit kept i).toNat) * w.val ∧
  (s.val : Zn n) = (keptBit kept i).toNat * w.val - f.val * evenRoot n (squares[i]!).val

theorem lines_spec {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 64) (sq : Slice U64) (kept : Option (Slice U64)) (w : U64) (f s : alloc.vec.Vec U64)
    (hf : f.val.length = sq.val.length) (hs : s.val.length = sq.val.length) (hk : ∀ e, kept = some e → sq.val.length ≤ 64 * e.val.length) :
    lifts.add_loop0 ⟨0#usize, sq.len⟩ sq kept w 0#u64 f s ⦃ r => (r.1 = 1#u64 ↔ ∃ θ ∈ nats sq.val, Odd θ) ∧ r.2.1.val.length = sq.val.length ∧
      r.2.2.val.length = sq.val.length ∧ ∀ i < sq.val.length, Line n sq.val kept w i r.2.1.val[i]! r.2.2.val[i]! ⦄ := by
  unfold lifts.add_loop0
  refine index_loop _ (fun k (r : U64 × alloc.vec.Vec U64 × alloc.vec.Vec U64) => r.1.val = (if ∃ j < k, Odd (sq.val[j]!).val then 1 else 0) ∧
    r.2.1.val.length = sq.val.length ∧ r.2.2.val.length = sq.val.length ∧ ∀ i < k, Line n sq.val kept w i r.2.1.val[i]! r.2.2.val[i]!) _ _ _ _ (by simp)
    ⟨by simp, hf, hs, by simp⟩ ?_ ?_
  · rintro i it it' ⟨odd, f, s⟩ hi nx ⟨p0, p1, p2, p3⟩
    dsimp only at p0 p1 p2 p3
    have hi : i.val < sq.val.length := by simpa using hi
    simp only [lifts.add_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget sq i hi, lift]
    refine spec_bind (bit_spec kept i fun e he => by have := hk e he; omega) fun b hb => spec_bind (line_spec h1 hn _ b w _ hb) ?_
    rintro ⟨x, y⟩ hl
    simp only [Std.uncurry_apply_pair, vmut f i (by omega), vmut s i (by omega), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simpa using p1, by simpa using p2, fun j hj => ?_⟩
    · rw [UScalar.val_or, UScalar.val_and, p0, show (1#u64 : U64).val = 1 from rfl, Nat.and_one_is_mod]
      simp only [Roots.upto_succ (fun j => Odd (sq.val[j]!).val), Nat.odd_iff (n := (sq.val[i.val]!).val)]
      rcases Nat.mod_two_eq_zero_or_one (sq.val[i.val]!).val with c | c <;> rw [c] <;> by_cases d : ∃ j < i.val, Odd (sq.val[j]!).val <;>
        simp only [d, if_true, if_false, true_or, false_or, or_true] <;> rfl
    · simp only [alloc.vec.Vec.set_val_eq]
      by_cases c : i.val = j
      · subst c; rw [set_same (by omega), set_same (by omega)]; exact hl
      · rw [set_other _ c, set_other _ c]; exact p3 j (by omega)
  · rintro it it' ⟨odd, f, s⟩ nx ⟨p0, p1, p2, p3⟩
    simp only [lifts.add_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_, p1, p2, by simpa using p3⟩
    rw [Roots.mem_nats, UScalar.eq_equiv, p0, Slice.len_val]
    split <;> simp_all

theorem products_spec (two : (2 : R) ^ 64 = 0) (s x y : Slice U64) (h : s.val.length ≤ x.val.length) (h' : s.val.length ≤ y.val.length) :
    lifts.add_products s x y ⦃ r => Added R r.val s.val fun j => (x.val[j]!).val * (y.val[j]!).val ⦄ := by
  unfold lifts.add_products lifts.add_products_loop
  refine spec_mono (each_loop _ (fun j (v : U64) => (v.val : R) = (s.val[j]!).val + (x.val[j]!).val * (y.val[j]!).val) _ _ (by simp) ?_ ?_)
    fun r ⟨l, p, _⟩ => ⟨l, fun j hj => p j (by simpa using hj)⟩
  · rintro i it it' u hi nx l e
    have hi : i.val < s.val.length := by simpa using hi
    simp only [lifts.add_products_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget u i (by omega), sget x i (by omega), sget y i (by omega), lift]
    step as ⟨t, ht⟩
    refine ⟨_, ?_, by rw [ht]⟩
    rw [add64 two, mul64 two, e]
  · rintro it it' u nx
    simp only [lifts.add_products_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

theorem planes_spec (two : (2 : R) ^ 64 = 0) (k count : Usize) (s x : Slice U64) (f : alloc.vec.Vec U64) (hs : s.val.length = k.val * count.val)
    (hx : x.val.length = k.val * count.val) (hf : f.val.length = count.val) : lifts.add_loop1 ⟨0#usize, k⟩ s x count f ⦃ r =>
      r.val.length = s.val.length ∧ ∀ c < k.val, ∀ i < count.val,
        ((r.val[c * count.val + i]!).val : R) = (s.val[c * count.val + i]!).val + (x.val[c * count.val + i]!).val * (f.val[i]!).val ⦄ := by
  unfold lifts.add_loop1
  have big := x.property
  refine index_loop _ (fun t (r : Slice U64) => r.val.length = s.val.length ∧ ∀ c < k.val, ∀ i < count.val, ((r.val[c * count.val + i]!).val : R) =
    (s.val[c * count.val + i]!).val + if c < t then ((x.val[c * count.val + i]!).val : R) * (f.val[i]!).val else 0) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' y hc nx ⟨l, p⟩
    have := plane_le (count := count.val) hc
    simp only [lifts.add_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨u, back, hu, ul, hback⟩
    have : count.val ≤ u.length := by rw [ul]; show _ ≤ y.val.length - _; omega
    step as ⟨v, back', hv, vl, hback'⟩
    step as ⟨i2, e2⟩
    step as ⟨w, hw, wl⟩
    have : count.val ≤ w.length := by rw [wl]; show _ ≤ x.val.length - _; omega
    step as ⟨t, ht, tl⟩
    have vl : v.val.length = count.val := vl
    have tl : t.val.length = count.val := tl
    refine spec_bind (products_spec two v t _ (by omega) (by simp; omega))
      fun r ⟨rl, q⟩ => (spec_ok _).2 ⟨_, rfl, by rw [hback, List.length_setSlice!, l], fun c' hc' i hi => ?_⟩
    have key := in_plane (c := c.val) (c' := c') (a := 0) (len := count.val) hi (by omega)
    rw [add_zero] at key
    rw [hback, hback', hu, write_run (by omega), rl, vl, e1]
    simp only [key]
    split
    · rename_i g
      obtain ⟨rfl, -⟩ := g
      rw [q _ (by omega), hv, List.getElem!_slice _ _ _ _ (by simp [hu]; omega), hu, List.getElem!_drop, if_pos (by omega), Nat.add_sub_cancel_left,
        zero_add, e1, p _ hc i hi, if_neg (by omega), add_zero]
      beta_reduce
      rw [ht, List.getElem!_slice _ _ _ _ (by simp [hw]; omega), hw, List.getElem!_drop, zero_add, e2, deref_val]
    · rw [p c' hc' i hi]
      congr 1
      exact if_congr (by omega) rfl rfl
  · rintro it it' y nx ⟨l, p⟩
    simp only [lifts.add_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun c hc i hi => by rw [p c hc i hi, if_pos hc]⟩

theorem shifts_spec (two : (2 : R) ^ 64 = 0) (count : Usize) (s : Slice U64) (f : alloc.vec.Vec U64) (hs : count.val ≤ s.val.length)
    (hf : f.val.length = count.val) : lifts.add_loop2 ⟨0#usize, count⟩ s f ⦃ r => r.val.length = s.val.length ∧
      ∀ j, ((r.val[j]!).val : R) = (s.val[j]!).val + if j < count.val then ((f.val[j]!).val : R) else 0 ⦄ := by
  unfold lifts.add_loop2
  refine spec_mono (each_loop _ (fun j (v : U64) => (v.val : R) = (s.val[j]!).val + (f.val[j]!).val) _ _ hs ?_ ?_) fun r ⟨l, p, q⟩ => ⟨l, fun j => ?_⟩
  · rintro i it it' u hi nx l e
    simp only [lifts.add_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget u i (by omega), vget f i (by omega), lift]
    step as ⟨t, ht⟩
    refine ⟨_, ?_, by rw [ht]⟩
    rw [add64 two, e]
  · rintro it it' u nx
    simp only [lifts.add_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · split
    · exact p j ‹_›
    · rw [q j (by omega), add_zero]

theorem add_spec {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 64) (hm : Degree m) (into rho sq : Slice U64) (kept : Option (Slice U64)) (w : U64) (h0 : 0 < sq.val.length)
    (hi : into.val.length = m * sq.val.length) (hr : rho.val.length = m * sq.val.length) (hk : ∀ e, kept = some e → sq.val.length ≤ 64 * e.val.length) :
    lifts.add into rho sq kept w ⦃ r => if ∃ θ ∈ nats sq.val, Odd θ then r.1 = .Err .Test ∧ r.2 = into else
      r.1 = .Ok () ∧ r.2.val.length = into.val.length ∧ ∀ i < sq.val.length, laneG m n sq.val.length r.2.val i = laneG m n sq.val.length into.val i +
        (w.val : GR m n) * liftedG (laneG m n sq.val.length rho.val i) ((nats sq.val)[i]! : ℕ) (keptBit kept i) ⦄ := by
  have two : (2 : GR m n) ^ 64 = 0 := two_pow_G m hn
  have hb := hm.bounds
  unfold lifts.add
  have : Slice.len into = Slice.len rho := by rw [UScalar.eq_equiv]; simp; omega
  step
  step as ⟨b, hb'⟩
  have : b = true := by simp [hb', hr]
  step
  step as ⟨f, hf⟩
  step as ⟨s, hs⟩
  refine spec_bind (lines_spec h1 hn sq kept w f s (by simp [hf]) (by simp [hs]) hk) ?_
  rintro ⟨odd, f, s⟩ ⟨p0, p1, p2, p3⟩
  dsimp only at p0 p1 p2 p3
  simp only [Std.uncurry_apply_pair]
  split
  · rw [spec_ok, if_pos (p0.1 ‹_›)]; exact ⟨rfl, rfl⟩
  rename_i g
  rw [p0] at g
  step as ⟨k, hk'⟩
  obtain rfl : m = k.val := by rw [hk', Slice.len_val, Slice.len_val, Slice.length, Slice.length, hr, Nat.mul_div_cancel _ h0]
  refine spec_bind (planes_spec two k _ into rho f (by simpa using hi) (by simpa using hr) (by simpa using p1)) fun u ⟨ul, q1⟩ => ?_
  have := plane_le (count := sq.val.length) (show 0 < k.val by omega)
  refine spec_bind (shifts_spec two _ u s (by simp; omega) (by simpa using p2)) fun v ⟨vl, q2⟩ => ?_
  rw [spec_ok, if_neg g]
  refine ⟨rfl, vl.trans ul, fun i hi => ?_⟩
  simp only [Slice.len_val, Slice.length] at q1 q2
  obtain ⟨e1, e2⟩ := p3 i hi (Nat.not_odd_iff_even.1 fun o => g ((Roots.mem_nats _ _).2 ⟨i, hi, o⟩))
  have e1 := congrArg (AdjoinRoot.of (modulusE k.val Polynomial.X : Polynomial (Zn n))) e1
  have e2 := congrArg (AdjoinRoot.of (modulusE k.val Polynomial.X : Polynomial (Zn n))) e2
  simp only [map_mul, map_sub, map_natCast, map_one, map_ofNat] at e1 e2
  have sum : pt k.val sq.val.length (genG k.val n) v.val i = pt k.val sq.val.length (genG k.val n) into.val i +
      (f.val[i]!).val * pt k.val sq.val.length (genG k.val n) rho.val i + (s.val[i]!).val := by
    have (c : ℕ) (hc : c ∈ range k.val) : ((v.val[c * sq.val.length + i]!).val : GR k.val n) * genG k.val n ^ c =
        (into.val[c * sq.val.length + i]!).val * genG k.val n ^ c + (f.val[i]!).val * ((rho.val[c * sq.val.length + i]!).val * genG k.val n ^ c) +
          if c = 0 then ((s.val[i]!).val : GR k.val n) else 0 := by
      rw [q2, q1 c (mem_range.1 hc) i hi]
      rcases c with _ | c
      · simp [hi]; ring
      · rw [if_neg (by rw [Nat.succ_mul]; omega), if_neg (Nat.succ_ne_zero _)]; ring
    rw [pt, sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos (mem_range.2 (by omega))]; rfl
  rw [laneG_eq, laneG_eq, laneG_eq, sum, e2, e1, liftedG, nats_at]
  ring

theorem lifts_holds : Lifts := ⟨cut_spec, fun m hm into rho sq kept w h0 hi hr hk => by
  refine spec_mono (spec_all (p := fun n => 1 ≤ n ∧ n ≤ 64) 1 (by simp) fun _ hn => add_spec hn.1 hn.2 hm into rho sq kept w h0 hi hr hk) ?_
  rintro ⟨r, out⟩ h
  have h1 := h 1 (by simp)
  show if _ then _ else _
  split
  · rwa [if_pos ‹_›] at h1
  · rw [if_neg ‹_›] at h1
    refine ⟨h1.1, h1.2.1, fun n a b => ?_⟩
    have := h n ⟨a, b⟩
    rw [if_neg ‹_›] at this
    exact this.2.2⟩

end Refine.SeedEngine.Proof.Gr
