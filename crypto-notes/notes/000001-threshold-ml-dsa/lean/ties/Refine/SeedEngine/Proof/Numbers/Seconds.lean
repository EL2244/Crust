import Refine.SeedEngine.Proof.Numbers.TablesP
/-! # Sums of second forms -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {ty : UScalarTy} {inst : draw.kernels.Number (UScalar ty)}

theorem wadd_val {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val < 2 ^ ty.numBits) : (UScalar.wrapping_add x y).val = x.val + y.val := by
  rw [UScalar.wrapping_add_val_eq, Scalar.size_eq, Nat.mod_eq_of_lt h]
theorem wmul_val {ty : UScalarTy} (x y : UScalar ty) (h : x.val * y.val < 2 ^ ty.numBits) : (UScalar.wrapping_mul x y).val = x.val * y.val := by
  rw [UScalar.wrapping_mul_val_eq, Scalar.size_eq, Nat.mod_eq_of_lt h]
theorem add64_val (x y : U64) (h : x.val + y.val < 2 ^ 64) : (core.num.U64.wrapping_add x y).val = x.val + y.val := wadd_val x y h
theorem mul64_val (x y : U64) (h : x.val * y.val < 2 ^ 64) : (core.num.U64.wrapping_mul x y).val = x.val * y.val := wmul_val x y h
theorem add128_val (x y : U128) (h : x.val + y.val < 2 ^ 128) : (core.num.U128.wrapping_add x y).val = x.val + y.val := wadd_val x y h
theorem mul128_val (x y : U128) (h : x.val * y.val < 2 ^ 128) : (core.num.U128.wrapping_mul x y).val = x.val * y.val := wmul_val x y h
theorem and_mask {ty : UScalarTy} {x m : UScalar ty} {n : ℕ} (h : m.val = 2 ^ n - 1) : (x &&& m).val = x.val % 2 ^ n := by
  rw [UScalar.val_and, h, Nat.and_two_pow_sub_one_eq_mod]
/-- One term of a half: the low 17 bits r times a, and its top bit times b. -/
def upTerm (x a b : ℕ) : ℕ := x % 2 ^ 17 * a + x % 2 ^ 17 / 2 ^ 16 * b
theorem upTerm_le {x a b D : ℕ} (ha : a ≤ D) (hb : b ≤ D) : upTerm x a b ≤ 2 ^ 17 * D := by
  have h1 : x % 2 ^ 17 * a ≤ (2 ^ 17 - 1) * D := Nat.mul_le_mul (by omega) ha
  have h2 : x % 2 ^ 17 / 2 ^ 16 * b ≤ 1 * D := Nat.mul_le_mul (by omega) hb
  rw [upTerm]; omega
theorem half_step {s r t a b : U64} {x : ℕ} (hr : r.val = x % 2 ^ 17) (ht : t.val = r.val >>> 16) (h : s.val + upTerm x a.val b.val < 2 ^ 64) :
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul r a)) (core.num.U64.wrapping_mul t b)).val =
      s.val + upTerm x a.val b.val := by
  rw [Nat.shiftRight_eq_div_pow, hr] at ht
  rw [upTerm, ← ht, ← hr] at h ⊢
  have e1 := mul64_val r a (by omega)
  have e2 := mul64_val t b (by omega)
  have e3 := add64_val s (core.num.U64.wrapping_mul r a) (by omega)
  rw [add64_val _ _ (by omega), e3, e1, e2, Nat.add_assoc]
theorem up_loop (hi : Numbers inst) (x : Slice (UScalar ty)) (low high : Slice U64) (a0 a1 b0 b1 : U64) (h1 : x.val.length ≤ low.val.length)
    (h2 : x.val.length ≤ high.val.length) (h3 : ∀ i < x.val.length, (low.val[i]!).val + upTerm (x.val[i]!).val a0.val b0.val < 2 ^ 64 ∧
      (high.val[i]!).val + upTerm (x.val[i]!).val a1.val b1.val < 2 ^ 64) :
    draw.numbers.add_up_loop inst ⟨0#usize, x.len⟩ x low high (Array.make 2#usize [a0, a1]) (Array.make 2#usize [b0, b1]) ⦃ l h =>
      l.val.length = low.val.length ∧ h.val.length = high.val.length ∧ ∀ i < x.val.length,
        (l.val[i]!).val = (low.val[i]!).val + upTerm (x.val[i]!).val a0.val b0.val ∧
        (h.val[i]!).val = (high.val[i]!).val + upTerm (x.val[i]!).val a1.val b1.val ⦄ := by
  unfold draw.numbers.add_up_loop
  refine index_loop _ (fun k (s : Slice U64 × Slice U64) => s.1.val.length = low.val.length ∧ s.2.val.length = high.val.length ∧ ∀ i,
    (s.1.val[i]!).val = (low.val[i]!).val + (if i < k then upTerm (x.val[i]!).val a0.val b0.val else 0) ∧
    (s.2.val[i]!).val = (high.val[i]!).val + if i < k then upTerm (x.val[i]!).val a1.val b1.val else 0) _ _ _ _ (by simp) ⟨rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨l, h⟩ hx e ⟨l1, l2, p⟩
    have hx : i.val < x.val.length := by simpa using hx
    dsimp only at l1 l2 p
    obtain ⟨p1, p2⟩ := p i.val
    rw [if_neg (Nat.lt_irrefl _), Nat.add_zero] at p1 p2
    simp only [draw.numbers.add_up_loop.body, e, bind_tc_ok, Gr.aget _ 0#usize (show _ < (2#usize : Usize).val by simp),
      Gr.aget _ 1#usize (show _ < (2#usize : Usize).val by simp), lift]
    step with Residue.slice_at_spec x i hx as ⟨t, ht⟩
    step with hi.wide t as ⟨v, hv⟩
    step as ⟨m, hm⟩
    have hr : (v &&& m).val = (x.val[i.val]!).val % 2 ^ 17 := by rw [and_mask hm, hv, ht]
    step with Residue.slice_at_spec l i (by omega) as ⟨u, hu⟩
    step as ⟨top, htop⟩
    step as ⟨l', hl'⟩
    step with Residue.slice_at_spec h i (by omega) as ⟨w, hw⟩
    step as ⟨top', htop'⟩
    step as ⟨h', hh'⟩
    refine ⟨(l', h'), rfl, by simp [hl', l1], by simp [hh', l2], fun j => ?_⟩
    dsimp only
    rw [hl', hh', Slice.set_val_eq, Slice.set_val_eq, table_set _ _ _ _ (by omega), table_set _ _ _ _ (by omega)]
    by_cases c : j = i.val
    · subst c
      rw [if_pos rfl, if_pos rfl, if_pos (by omega), if_pos (by omega), ← p1, ← p2, ← hu, ← hw]
      exact ⟨half_step (a := a0) (b := b0) hr htop (by rw [hu, p1]; exact (h3 _ hx).1),
        half_step (a := a1) (b := b1) hr htop' (by rw [hw, p2]; exact (h3 _ hx).2)⟩
    · rw [if_neg c, if_neg c, (p j).1, (p j).2]
      exact ⟨congrArg _ (if_congr (by omega) rfl rfl), congrArg _ (if_congr (by omega) rfl rfl)⟩
  · rintro it it' ⟨l, h⟩ e ⟨l1, l2, p⟩
    simp only [draw.numbers.add_up_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l1, l2, fun i hx => ?_⟩
    simpa [hx] using p i

/-- The two halves hold the sums T of c terms, on count places. -/
def Halves (room count c : ℕ) (l : List U64) (T : ℕ → Fp) : Prop := l.length = 2 * room ∧ ∀ i < count,
  (l[i]!).val ≤ c * 2 ^ 41 ∧ (l[room + i]!).val ≤ c * (2 ^ 17 * (wideP / 2 ^ 24)) ∧ (((l[i]!).val + 2 ^ 24 * (l[room + i]!).val : ℕ) : Fp) = T i
theorem add_up_spec (hi : Numbers inst) (halves : Slice U64) (x : Slice (UScalar ty)) (weight : U64) {room c T y}
    (h : Halves room x.val.length c halves.val T) (hx : x.val.length ≤ room) (hc : c < 2 ^ 22) (hy : IsP weight y) :
    draw.numbers.add_up inst halves x weight ⦃ r => Halves room x.val.length (c + 1) r.val fun i => T i + y * upOf (x.val[i]!).val ⦄ := by
  obtain ⟨hl, h⟩ := h
  have pv := wideP_eq
  unfold draw.numbers.add_up
  step with primeP_spec as ⟨p, hp⟩
  step as ⟨p', hp'⟩
  have hp' : p'.val = 330 * q := by rw [hp', hp]; decide
  refine spec_bind (mulP weight p' hy (isP_of_val hp' (by decide))) fun s hs => ?_
  step as ⟨n, hn⟩
  have hn : n.val = room := by rw [hn]; simp [hl]
  refine spec_bind (core.slice.Slice.split_at_mut.spec halves n (by simp only [Slice.length]; omega)) ?_
  rintro ⟨⟨low, high⟩, back⟩ ⟨l1, l2, e1, e2, hback⟩
  simp only [Slice.length] at l1 l2 e1 e2 hback
  have g1 (i : ℕ) (c : i < room) : low.val[i]! = halves.val[i]! := by rw [e1]; simp_lists
  have g2 (i : ℕ) : high.val[i]! = halves.val[room + i]! := by rw [e2, drop_get, hn]
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  step as ⟨m, hm⟩
  step as ⟨a1, ha1⟩
  step as ⟨m', hm'⟩
  step as ⟨b1, hb1⟩
  have a0 : (s &&& m).val = s.val % 2 ^ 24 := and_mask hm
  have b0 : (weight &&& m').val = weight.val % 2 ^ 24 := and_mask hm'
  have ha1 : a1.val = s.val / 2 ^ 24 := by rw [ha1, Nat.shiftRight_eq_div_pow]
  have hb1 : b1.val = weight.val / 2 ^ 24 := by rw [hb1, Nat.shiftRight_eq_div_pow]
  have t0 (v : ℕ) : upTerm v (s &&& m).val (weight &&& m').val ≤ 2 ^ 17 * (2 ^ 24 - 1) := upTerm_le (by omega) (by omega)
  have t1 (v : ℕ) : upTerm v a1.val b1.val ≤ 2 ^ 17 * (wideP / 2 ^ 24) :=
    upTerm_le (ha1 ▸ Nat.div_le_div_right hs.1.le) (hb1 ▸ Nat.div_le_div_right hy.1.le)
  have d : wideP / 2 ^ 24 = 21605762 := by decide
  refine spec_bind (up_loop hi x low high _ a1 _ b1 (by omega) (by omega) fun i c => ?_) fun ⟨l, r⟩ ⟨q1, q2, q3⟩ => ?_
  · obtain ⟨u1, u2, -⟩ := h i c
    have := t0 (x.val[i]!).val
    have := t1 (x.val[i]!).val
    rw [g1 i (by omega), g2]
    rw [d] at *
    omega
  obtain ⟨w1, w2⟩ := hback l r (by omega) (by omega)
  refine (spec_ok _).2 ⟨w2.trans hl, fun i c => ?_⟩
  obtain ⟨u1, u2, u3⟩ := h i c
  obtain ⟨v1, v2⟩ := q3 i c
  have := t0 (x.val[i]!).val
  have := t1 (x.val[i]!).val
  rw [w1, List.getElem!_append_left _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega),
    show room + i - l.val.length = i by omega, v1, v2, g1 i (by omega), g2]
  refine ⟨by omega, by rw [Nat.add_mul]; omega, ?_⟩
  have e : (halves.val[i]!).val + upTerm (x.val[i]!).val (s &&& m).val (weight &&& m').val +
      2 ^ 24 * ((halves.val[room + i]!).val + upTerm (x.val[i]!).val a1.val b1.val) =
      (halves.val[i]!).val + 2 ^ 24 * (halves.val[room + i]!).val + upTerm (x.val[i]!).val s.val weight.val := by
    conv_rhs => rw [← Nat.mod_add_div s.val (2 ^ 24), ← Nat.mod_add_div weight.val (2 ^ 24)]
    simp only [upTerm, a0, b0, ha1, hb1]; ring
  rw [e, Nat.cast_add, u3]
  simp only [upTerm, upOf]
  have f1 : (s.val : Fp) = y * (330 * q : ℕ) := hs.2
  have f2 : (weight.val : Fp) = y := hy.2
  push_cast at f1 ⊢
  rw [f1, f2]; ring
theorem join_up_spec (halves out : Slice U64) {room : ℕ} (hl : halves.val.length = 2 * room) (ho : room ≤ out.val.length) :
    draw.numbers.join_up halves out ⦃ r => r.val.length = out.val.length ∧ ∀ i, (r.val[i]!).val =
      if i < room then ((halves.val[i]!).val + 2 ^ 24 * (halves.val[room + i]!).val) % wideP else (out.val[i]!).val ⦄ := by
  have big := halves.property
  unfold draw.numbers.join_up
  step as ⟨n, hn⟩
  have hn : n.val = room := by rw [hn]; simp [hl]
  unfold draw.numbers.join_up_loop
  refine spec_mono (Gr.each_loop _ (fun i (v : U64) => v.val = ((halves.val[i]!).val + 2 ^ 24 * (halves.val[room + i]!).val) % wideP) n out
    (by omega) ?_ ?_) fun r ⟨l, p, o⟩ => ⟨l, fun i => ?_⟩
  · rintro i it it' y hi e ly -
    simp only [draw.numbers.join_up_loop.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step with Residue.slice_at_spec halves j (by omega) as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step with Residue.slice_at_spec halves i (by omega) as ⟨w, hw⟩
    have b1 : u.val < 2 ^ 64 := u.hBounds
    have b2 : w.val < 2 ^ 64 := w.hBounds
    have hv : v.val = 2 ^ 24 * u.val := by
      rw [hv, U64.cast_U128_val_eq, Nat.shiftLeft_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits], Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have s : (core.num.U128.wrapping_add v (UScalar.cast .U128 w)).val = w.val + 2 ^ 24 * u.val := by
      rw [add128_val _ _ (by rw [U64.cast_U128_val_eq]; omega), U64.cast_U128_val_eq, hv, Nat.add_comm]
    step with reduceP_spec _ (by rw [s]; omega) as ⟨z, hz⟩
    step as ⟨y', hy'⟩
    exact ⟨z, by rw [hz, s, hw, hu, hj, hn], by rw [hy']⟩
  · rintro it it' y e
    simp only [draw.numbers.join_up_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · split
    · exact p i (by omega)
    · rw [o i (by omega)]
/-- The two halves hold the sums of c terms modulo P and modulo q, on count places. The later places hold small numbers. -/
def Smalls (room count c : ℕ) (l : List U128) (T : ℕ → Fp) (T' : ℕ → Fq) : Prop := l.length = 2 * room ∧ ∀ i < room,
  (l[i]!).val ≤ c * 2 ^ 75 ∧ (l[room + i]!).val ≤ c * 2 ^ 49 ∧ (i < count → ((l[i]!).val : Fp) = T i ∧ ((l[room + i]!).val : Fq) = T' i)
theorem add_small_spec (hi : Numbers inst) (both : Slice U128) (x : Slice (UScalar ty)) (a : U64) (b : U32) {room c T T' y y'}
    (h : Smalls room x.val.length c both.val T T') (hx : x.val.length ≤ room) (hc : c < 2 ^ 22) (hy : IsP a y) (hy' : IsQ b y') :
    draw.numbers.add_small inst both x a b ⦃ r => Smalls room x.val.length (c + 1) r.val
      (fun i => T i + y * ((x.val[i]!).val % 2 ^ 26 : ℕ)) fun i => T' i + y' * ((x.val[i]!).val % 2 ^ 26 : ℕ) ⦄ := by
  obtain ⟨hl, h⟩ := h
  have big := both.property
  have pa : a.val < 2 ^ 49 := hy.1.trans (by decide)
  have pb : b.val < 2 ^ 23 := hy'.1.trans (by decide)
  unfold draw.numbers.add_small
  step as ⟨n, hn⟩
  have hn : n.val = room := by rw [hn]; simp [hl]
  unfold draw.numbers.add_small_loop
  refine index_loop _ (fun k (s : Slice U128) => s.val.length = 2 * room ∧ ∀ i < room,
    (s.val[i]!).val = (both.val[i]!).val + (if i < k then (x.val[i]!).val % 2 ^ 26 * a.val else 0) ∧
    (s.val[room + i]!).val = (both.val[room + i]!).val + if i < k then (x.val[i]!).val % 2 ^ 26 * b.val else 0) _ _ _ _ (by simp)
    ⟨hl, by simp⟩ ?_ ?_
  · rintro i it it' s hx' e ⟨l, p⟩
    have hx' : i.val < x.val.length := by simpa using hx'
    obtain ⟨p1, p2⟩ := p i.val (by omega)
    obtain ⟨u1, u2, -⟩ := h i.val (by omega)
    rw [if_neg (Nat.lt_irrefl _), Nat.add_zero] at p1 p2
    simp only [draw.numbers.add_small_loop.body, e, bind_tc_ok, lift]
    step with Residue.slice_at_spec x i hx' as ⟨t, ht⟩
    step with hi.wide t as ⟨v, hv⟩
    step as ⟨m, hm⟩
    have hr : (v &&& m).val = (x.val[i.val]!).val % 2 ^ 26 := by rw [and_mask hm, hv, ht]
    have m1 : (v &&& m).val * a.val ≤ 2 ^ 26 * 2 ^ 49 := Nat.mul_le_mul (by omega) pa.le
    have m2 : (v &&& m).val * b.val ≤ 2 ^ 26 * 2 ^ 23 := Nat.mul_le_mul (by omega) pb.le
    step with Residue.slice_at_spec s i (by omega) as ⟨u, hu⟩
    step as ⟨s1, hs1⟩
    have l1 : s1.val.length = 2 * room := by simp [hs1, l]
    step as ⟨j, hj⟩
    step with Residue.slice_at_spec s1 j (by omega) as ⟨w, hw⟩
    step as ⟨j', hj'⟩
    step as ⟨s2, hs2⟩
    rw [hs1, Slice.set_val_eq, table_set _ _ _ _ (by omega), if_neg (by omega), hj, hn] at hw
    have e1 := mul_words (v &&& m) a (by omega)
    have e2 : (core.num.U64.wrapping_mul (v &&& m) (UScalar.cast .U64 b)).val = (v &&& m).val * b.val := by
      rw [mul64_val _ _ (by rw [U32.cast_U64_val_eq]; omega), U32.cast_U64_val_eq]
    refine ⟨_, rfl, by simp [hs2, l1], fun g hg => ?_⟩
    rw [hs2, hs1, Slice.set_val_eq, Slice.set_val_eq, table_set _ _ _ _ (by simp; omega), table_set _ _ _ _ (by omega),
      table_set _ _ _ _ (by simp; omega), table_set _ _ _ _ (by omega), if_neg (by omega), if_neg (c := room + g = i.val) (by omega)]
    by_cases c' : g = i.val
    · subst c'
      rw [if_pos rfl, if_pos (by omega), if_pos (by omega), if_pos (by omega), add128_val _ _ (by rw [e1, hu, p1]; omega),
        add128_val _ _ (by rw [U64.cast_U128_val_eq, e2, hw, p2]; omega), U64.cast_U128_val_eq, e1, e2, hu, hw, p1, p2, hr]
      exact ⟨rfl, rfl⟩
    · rw [if_neg c', if_neg (c := room + g = j'.val) (by omega), (p g hg).1, (p g hg).2]
      exact ⟨congrArg _ (if_congr (by omega) rfl rfl), congrArg _ (if_congr (by omega) rfl rfl)⟩
  · rintro it it' s e ⟨l, p⟩
    simp only [draw.numbers.add_small_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, fun i hi' => ?_⟩
    obtain ⟨p1, p2⟩ := p i hi'
    obtain ⟨u1, u2, u3⟩ := h i hi'
    have m1 : (x.val[i]!).val % 2 ^ 26 * a.val ≤ 2 ^ 26 * 2 ^ 49 := Nat.mul_le_mul (by omega) pa.le
    have m2 : (x.val[i]!).val % 2 ^ 26 * b.val ≤ 2 ^ 26 * 2 ^ 23 := Nat.mul_le_mul (by omega) pb.le
    refine ⟨by split at p1 <;> omega, by split at p2 <;> omega, fun c' => ?_⟩
    have f1 : (a.val : Fp) = y := hy.2
    have f2 : (b.val : Fq) = y' := hy'.2
    rw [p1, p2, if_pos (by simpa using c'), if_pos (by simpa using c'), Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      (u3 c').1, (u3 c').2, f1, f2]
    exact ⟨by ring, by ring⟩
theorem join_small_spec (both : Slice U128) (p : Slice U64) (low : Slice U32) {count c T T'} (h : Smalls low.val.length count c both.val T T')
    (hc : c ≤ 2 ^ 22) (hp : low.val.length ≤ p.val.length) : draw.numbers.join_small both p low ⦃ p' low' =>
      p'.val.length = p.val.length ∧ low'.val.length = low.val.length ∧ (∀ i, low.val.length ≤ i → p'.val[i]! = p.val[i]!) ∧
      ∀ i < low.val.length, i < count → IsP p'.val[i]! (T i) ∧ IsQ low'.val[i]! (T' i) ⦄ := by
  obtain ⟨hl, h⟩ := h
  have big := both.property
  have qp : 0 < q := by decide
  unfold draw.numbers.join_small draw.numbers.join_small_loop
  refine index_loop _ (fun k (s : Slice U64 × Slice U32) => s.1.val.length = p.val.length ∧ s.2.val.length = low.val.length ∧
    (∀ i, low.val.length ≤ i → s.1.val[i]! = p.val[i]!) ∧
    ∀ i < k, IsP s.1.val[i]! (both.val[i]!).val ∧ IsQ s.2.val[i]! (both.val[low.val.length + i]!).val) _ _ _ _ (by simp)
    ⟨rfl, rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, t⟩ hi e ⟨l1, l2, o, g⟩
    have hi : i.val < low.val.length := by simpa using hi
    dsimp only at l1 l2 o g
    obtain ⟨u1, u2, -⟩ := h i.val hi
    simp only [draw.numbers.join_small_loop.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    have hj : j.val = low.val.length + i.val := by simpa using hj
    step with Residue.slice_at_spec both j (by omega) as ⟨v, hv⟩
    rw [hj] at hv
    step as ⟨top, htop⟩
    have htop : top.val = v.val / 2 ^ 32 := by rw [htop, Nat.shiftRight_eq_div_pow]
    have vb : v.val ≤ 2 ^ 71 := by rw [← hv] at u2; omega
    step with reduce_word_spec as ⟨a, ha⟩
    have ha : IsQ a (v.val / 2 ^ 32 : ℕ) := by
      rw [UScalar.cast_val_eq, htop, Nat.mod_eq_of_lt (a := v.val / 2 ^ 32) (b := 2 ^ UScalarTy.U64.numBits) (show _ < 2 ^ 64 by omega)] at ha
      exact ⟨ha ▸ Nat.mod_lt _ qp, by rw [res, ha, ZMod.natCast_mod]⟩
    refine spec_bind (mulQ_spec a 4193792#u32 ha (Residue.isQ_of_val (n := 4193792) (by simp) (by decide))) fun hi' hhi => ?_
    step with Residue.slice_at_spec both i (by omega) as ⟨w, hw⟩
    refine spec_bind (reduceP w (by rw [← hw] at u1; omega)) fun z hz => ?_
    step as ⟨s', hs'⟩
    step as ⟨j', hj'⟩
    have hj' : j'.val = low.val.length + i.val := by simpa using hj'
    step with Residue.slice_at_spec both j' (by omega) as ⟨v', hv'⟩
    rw [hj', ← hv] at hv'
    subst hv'
    have lo : (UScalar.cast .U64 (UScalar.cast .U32 v')).val = v'.val % 2 ^ 32 := by rw [U32.cast_U64_val_eq, UScalar.cast_val_eq]; rfl
    step with Refine.Mldsa.reduce_spec _ (by rw [lo]; omega) as ⟨b, hb⟩
    have hb : IsQ b (v'.val % 2 ^ 32 : ℕ) := by
      rw [lo] at hb
      exact ⟨hb ▸ Nat.mod_lt _ qp, by rw [res, hb]; exact ZMod.natCast_mod _ _⟩
    refine spec_bind (addQ_spec hi' b hhi hb) fun y hy => ?_
    step as ⟨t', ht'⟩
    have two : ((4193792 : ℕ) : Fq) = (2 ^ 32 : ℕ) := (ZMod.natCast_eq_natCast_iff' ..).2 (by decide)
    rw [two, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod'] at hy
    refine ⟨(s', t'), rfl, by simp [hs', l1], by simp [ht', l2], fun k hk => ?_, fun k hk => ?_⟩
    · dsimp only
      rw [hs', Slice.set_val_eq, table_set _ _ _ _ (by omega), if_neg (by omega), o k hk]
    · dsimp only
      rw [hs', ht', Slice.set_val_eq, Slice.set_val_eq, table_set _ _ _ _ (by omega), table_set _ _ _ _ (by omega)]
      split
      · subst k; exact ⟨hw ▸ hz, hv ▸ hy⟩
      · exact g k (by omega)
  · rintro it it' ⟨s, t⟩ e ⟨l1, l2, o, g⟩
    simp only [draw.numbers.join_small_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l1, l2, o, fun i hi hc' => ?_⟩
    obtain ⟨-, -, u⟩ := h i hi
    rw [← (u hc').1, ← (u hc').2]
    exact g i (by simpa using hi)

end Refine.SeedEngine.Batch.Proof.Num
