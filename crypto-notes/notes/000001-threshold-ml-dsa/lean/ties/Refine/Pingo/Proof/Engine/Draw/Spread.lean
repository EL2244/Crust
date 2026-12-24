import Refine.Pingo.Proof.Engine.Draw.Planes
/-! # From slots to wires -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Dr
/-- Bit k of plane c of wire i. -/
def wb (o : List small.Wire) (W i c k : ℕ) : Bool := ((o[i]!).val[c * W + k / 64]!).val.testBit (k % 64)
def Shaped (o : List small.Wire) (A W : ℕ) : Prop := o.length = 13 * A ∧ ∀ i < 13 * A, (o[i]!).val.length = 8 * W
theorem bits13 : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
variable (hw : Words64) {A : ℕ} (hA : A ≤ 17) (W : Usize) (hW : W.val ≤ 2 ^ 10)
include hw hA hW
theorem put_slot (o : alloc.vec.Vec small.Wire) (ho : Shaped o.val A W.val) (c k a : Usize) (hc : c.val < 8) (hk : k.val < 64 * W.val) (ha : a.val < A) (x : U64) :
    draw.spread_loop1_loop0_loop0_loop0 ⟨0#usize, params.SCORE_BITS⟩ W o c k a x ⦃ r => Shaped r.val A W.val ∧ ∀ a' < A, ∀ l < 13, ∀ c' < 8, ∀ k' < 64 * W.val,
      wb r.val W.val (13 * a' + l) c' k' = (wb o.val W.val (13 * a' + l) c' k' || (decide (a' = a.val ∧ c' = c.val ∧ k' = k.val) && x.val.testBit l)) ⦄ := by
  have big := hw.max
  have s13 := bits13
  have b1 : c.val * W.val ≤ 7 * W.val := Nat.mul_le_mul_right _ (by omega)
  unfold draw.spread_loop1_loop0_loop0_loop0
  refine index_loop _ (fun n (r : alloc.vec.Vec small.Wire) => Shaped r.val A W.val ∧ ∀ a' < A, ∀ l < 13, ∀ c' < 8, ∀ k' < 64 * W.val,
    wb r.val W.val (13 * a' + l) c' k' = (wb o.val W.val (13 * a' + l) c' k' || (decide (a' = a.val ∧ c' = c.val ∧ k' = k.val ∧ l < n) && x.val.testBit l))) _ _ _ _
    (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro l it it' r hl e ⟨⟨h0, h1⟩, h2⟩
    simp only [draw.spread_loop1_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    have q := low_bit x y (y &&& 1#u64) l.val hy 1#u64 rfl rfl
    step as ⟨i2, g2⟩
    have : i2.val < 64 := by omega
    step as ⟨v, hv⟩
    step as ⟨i4, g4⟩
    rw [s13] at g4
    step as ⟨i, hi⟩
    step with vmut r i (by omega) as ⟨w, back, hw', hb⟩
    step as ⟨i6, g6⟩
    step as ⟨i7, g7⟩
    step as ⟨j, hj⟩
    have lw : w.val.length = 8 * W.val := hw' ▸ h1 _ (by omega)
    step with vmut w j (by omega) as ⟨z, back1, hz, hb1⟩
    have at' (i') : (back (back1 (z ||| v))).val[i']! = if i' = i.val then back1 (z ||| v) else r.val[i']! := by rw [hb, set_bang _ _ _ _ (by omega)]
    refine ⟨_, rfl, ⟨by simp [hb, h0], fun i' hi' => ?_⟩, fun a' ha' l' hl' c' hc' k' hk' => ?_⟩
    · rw [at']; split_ifs
      · rw [hb1, List.length_set, lw]
      · exact h1 _ hi'
    · have := h2 a' ha' l' hl' c' hc' k' hk'
      unfold wb at this ⊢
      rw [at']
      by_cases d : 13 * a' + l' = i.val
      · have e1 : a' = a.val := by omega
        have e2 : l' = l.val := by omega
        subst e1 e2
        rw [if_pos d, hb1, set_bang _ _ _ _ (by omega)]
        rw [d, ← hw'] at this
        by_cases d' : c' * W.val + k' / 64 = j.val
        · have e3 : c' = c.val := by
            have a := congrArg (· / W.val) (d'.trans (hj.trans (by rw [g6, g7])))
            simp only [Nat.mul_comm _ W.val, Nat.mul_add_div (show W.val > 0 by omega), Nat.div_eq_of_lt (show k' / 64 < W.val by omega),
              Nat.div_eq_of_lt (show k.val / 64 < W.val by omega)] at a; omega
          subst e3
          rw [if_pos d', UScalar.val_or, Nat.testBit_or, hz, ← d', this, hv, q, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow,
            Nat.testBit_shiftLeft, decide_eq_true (show k' % 64 < 64 by omega), decide_eq_false (by omega), g2, Bool.false_and, Bool.or_false, ← d, Nat.testBit_bool_toNat]
          congr 1
          by_cases e4 : k' = k.val
          · subst e4; simp
          · rw [decide_eq_false (p := _ ∧ _ ∧ _ ∧ _) (by omega), Bool.false_and, Bool.true_and]
            by_cases e5 : k' % 64 ≥ k.val % 64
            · rw [decide_eq_false (show ¬ k' % 64 - k.val % 64 = 0 by omega)]; simp
            · simp [e5]
        · rw [if_neg d', this, ← d, decide_eq_false (by omega), decide_eq_false fun h => d' (by rw [h.2.1, h.2.2.1]; omega)]
      · rw [if_neg d, this]; congr 3; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [draw.spread_loop1_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, fun a' ha' l hl c' hc' k' hk' => by rw [h2 a' ha' l hl c' hc' k' hk', s13]; simp [hl]⟩
/-- The bit that spread moves to wire 13 a + l, plane c and attempt k. -/
def aim (pl : List U64) (A S e w a l c k : ℕ) : Bool :=
  (pl[c * w + (k / S * e + (k % S * A + a) / 4)]!).val.testBit (16 * ((k % S * A + a) % 4) + l)
variable (pl : Slice U64) (A' B S n e w : Usize) (hA' : A'.val = A) (h0 : 0 < A) (hn : n.val = S.val * A) (he : e.val = (n.val + 3) / 4) (hw' : w.val = e.val * B.val)
  (hp : pl.val.length = 8 * w.val) (hc : B.val * S.val ≤ 64 * W.val) (hS : 0 < S.val)
include hA' h0 hn he hw' hp hc hS
theorem put_block (o : alloc.vec.Vec small.Wire) (ho : Shaped o.val A W.val) (c b : Usize) (h8 : c.val < 8) (hb : b.val < B.val) :
    draw.spread_loop1_loop0_loop0 ⟨0#usize, n⟩ A' S pl e w W o c b ⦃ r => Shaped r.val A W.val ∧ ∀ a < A, ∀ l < 13, ∀ c' < 8, ∀ k < 64 * W.val,
      wb r.val W.val (13 * a + l) c' k = (wb o.val W.val (13 * a + l) c' k || (decide (c' = c.val ∧ k / S.val = b.val) && aim pl.val A S.val e.val w.val a l c' k)) ⦄ := by
  have big := hw.max
  have big' := pl.property
  have b1 : c.val * w.val ≤ 7 * w.val := Nat.mul_le_mul_right _ (by omega)
  have b2 : (b.val + 1) * e.val ≤ w.val := by rw [hw', mul_comm]; exact Nat.mul_le_mul_left _ hb
  have b3 : (b.val + 1) * S.val ≤ B.val * S.val := Nat.mul_le_mul_right _ hb
  rw [add_mul, one_mul] at b2 b3
  unfold draw.spread_loop1_loop0_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec small.Wire) => Shaped r.val A W.val ∧ ∀ a < A, ∀ l < 13, ∀ c' < 8, ∀ k < 64 * W.val, wb r.val W.val (13 * a + l) c' k =
    (wb o.val W.val (13 * a + l) c' k || (decide (c' = c.val ∧ k / S.val = b.val ∧ k % S.val * A + a < j) && aim pl.val A S.val e.val w.val a l c' k))) _ _ _ _
    (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro s it it' r hs e0 ⟨h1, h2⟩
    have d1 : s.val / A < S.val := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have d2 := Nat.mod_lt s.val h0
    have d3 := Nat.div_add_mod' s.val A
    simp only [draw.spread_loop1_loop0_loop0.body, e0, bind_tc_ok]
    step as ⟨i2, g2⟩
    step as ⟨i3, g3⟩
    rw [hA'] at g3
    step as ⟨k, hk⟩
    step as ⟨a, ha⟩
    rw [hA'] at ha
    step as ⟨i4, g4⟩
    step as ⟨i5, g5⟩
    step as ⟨i6, g6⟩
    step as ⟨i7, g7⟩
    step as ⟨i8, g8⟩
    step with sget pl i8 (by omega) as ⟨y, hy⟩
    step as ⟨i10, g10⟩
    step as ⟨i11, g11⟩
    have : i11.val < 64 := by omega
    step as ⟨x, hx⟩
    step with put_slot hw hA W hW r h1 c k a h8 (by omega) (by omega) x as ⟨r', q1, q2⟩
    have k1 : k.val / S.val = b.val := by rw [hk, g2, g3, mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt d1, add_zero]
    have k2 : k.val % S.val = s.val / A := by rw [hk, g2, g3, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt d1]
    refine ⟨_, rfl, q1, fun a' ha' l hl c' hc' k' hk' => ?_⟩
    rw [q2 a' ha' l hl c' hc' k' hk', h2 a' ha' l hl c' hc' k' hk', Bool.or_assoc]
    congr 1
    by_cases q : a' = a.val ∧ c' = c.val ∧ k' = k.val
    · obtain ⟨rfl, rfl, rfl⟩ := q
      have sl : k.val % S.val * A + a.val = s.val := by rw [k2, ha]; exact d3
      rw [decide_eq_false (by omega), decide_eq_true ⟨rfl, rfl, rfl⟩, decide_eq_true ⟨rfl, k1, by omega⟩, hx, Nat.testBit_shiftRight, aim, sl, k1, hy, g11, g10, g8, g7, g6, g5, g4,
        add_assoc]
      simp
    · rw [decide_eq_false q, Bool.false_and, Bool.or_false]
      congr 2
      refine propext ⟨fun h => by omega, fun h => ⟨h.1, h.2.1, ?_⟩⟩
      by_contra z
      have z : k' % S.val * A + a' = s.val := by omega
      have z1 : s.val / A = k' % S.val := by rw [← z, mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt ha', add_zero]
      have z2 : s.val % A = a' := by rw [← z, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha']
      have := Nat.div_add_mod k' S.val
      have := Nat.div_add_mod k.val S.val
      rw [h.2.1] at *
      exact q ⟨by omega, h.1, by rw [k1] at *; omega⟩
  · rintro it it' r e0 ⟨h1, h2⟩
    simp only [draw.spread_loop1_loop0_loop0.body, e0, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, h1, fun a ha l hl c' hc' k hk => ?_⟩
    have : (k % S.val + 1) * A ≤ S.val * A := Nat.mul_le_mul_right _ (Nat.mod_lt _ hS)
    rw [add_mul, one_mul] at this
    rw [h2 a ha l hl c' hc' k hk]; congr 3; exact propext ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by omega⟩⟩
theorem put_plane (o : alloc.vec.Vec small.Wire) (ho : Shaped o.val A W.val) (c : Usize) (h8 : c.val < 8) :
    draw.spread_loop1_loop0 ⟨0#usize, B⟩ A' S pl n e w W o c ⦃ r => Shaped r.val A W.val ∧ ∀ a < A, ∀ l < 13, ∀ c' < 8, ∀ k < 64 * W.val,
      wb r.val W.val (13 * a + l) c' k = (wb o.val W.val (13 * a + l) c' k || (decide (c' = c.val ∧ k / S.val < B.val) && aim pl.val A S.val e.val w.val a l c' k)) ⦄ := by
  unfold draw.spread_loop1_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec small.Wire) => Shaped r.val A W.val ∧ ∀ a < A, ∀ l < 13, ∀ c' < 8, ∀ k < 64 * W.val, wb r.val W.val (13 * a + l) c' k =
    (wb o.val W.val (13 * a + l) c' k || (decide (c' = c.val ∧ k / S.val < j) && aim pl.val A S.val e.val w.val a l c' k))) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro b it it' r hb e0 ⟨h1, h2⟩
    simp only [draw.spread_loop1_loop0.body, e0, bind_tc_ok]
    step with put_block hw hA W hW pl A' B S n e w hA' h0 hn he hw' hp hc hS r h1 c b h8 hb as ⟨r', q1, q2⟩
    refine ⟨_, rfl, q1, fun a ha l hl c' hc' k hk => ?_⟩
    rw [q2 a ha l hl c' hc' k hk, h2 a ha l hl c' hc' k hk, Bool.or_assoc, ← Bool.and_or_distrib_right, ← Bool.decide_or]
    congr 3; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · rintro it it' r e0 h
    simp only [draw.spread_loop1_loop0.body, e0, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem put_all (o : alloc.vec.Vec small.Wire) (ho : Shaped o.val A W.val) (hz : ∀ i < 13 * A, ∀ c < 8, ∀ k < 64 * W.val, wb o.val W.val i c k = false) :
    draw.spread_loop1 ⟨0#usize, 8#usize⟩ A' B S pl n e w W o ⦃ r => Shaped r.val A W.val ∧ ∀ a < A, ∀ l < 13, ∀ c < 8, ∀ k < B.val * S.val,
      wb r.val W.val (13 * a + l) c k = aim pl.val A S.val e.val w.val a l c k ⦄ := by
  unfold draw.spread_loop1
  refine index_loop _ (fun j (r : alloc.vec.Vec small.Wire) => Shaped r.val A W.val ∧ ∀ a < A, ∀ l < 13, ∀ c < 8, ∀ k < B.val * S.val,
    wb r.val W.val (13 * a + l) c k = (decide (c < j) && aim pl.val A S.val e.val w.val a l c k)) _ _ _ _ (by simp)
    ⟨ho, fun a ha l hl c h8 k hk => by rw [hz _ (by omega) c h8 k (by omega)]; simp⟩ ?_ ?_
  · rintro c it it' r h8 e0 ⟨h1, h2⟩
    simp only [draw.spread_loop1.body, e0, bind_tc_ok]
    step with put_plane hw hA W hW pl A' B S n e w hA' h0 hn he hw' hp hc hS r h1 c (by simpa using h8) as ⟨r', q1, q2⟩
    refine ⟨_, rfl, q1, fun a ha l hl c' hc' k hk => ?_⟩
    have : k / S.val < B.val := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)
    rw [q2 a ha l hl c' hc' k (by omega), h2 a ha l hl c' hc' k hk, ← Bool.and_or_distrib_right, ← Bool.decide_or]
    congr 2; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · rintro it it' r e0 ⟨h1, h2⟩
    simp only [draw.spread_loop1.body, e0, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, fun a ha l hl c h8 k hk => by rw [h2 a ha l hl c h8 k hk, decide_eq_true (by simpa using h8), Bool.true_and]⟩
omit hA' h0 hn he hw' hp hc hS hW
theorem spread_spec (row : params.Row) (hr : row.active.val = A) (h0 : 0 < A) (ℓ : Layout) (h1 : 0 < ℓ.blocks.val * ℓ.attempts.val)
    (h2 : ℓ.blocks.val * ℓ.attempts.val ≤ 2 ^ 16) (pl : Slice U64) (hp : pl.val.length = 8 * ((ℓ.attempts.val * A + 3) / 4 * ℓ.blocks.val)) :
    draw.spread row ℓ pl ⦃ r => let n := ℓ.blocks.val * ℓ.attempts.val
      Shaped r.val A ((n + 63) / 64) ∧ ∀ a < A, ∀ l < 13, ∀ c < 8, ∀ k < n, wb r.val ((n + 63) / 64) (13 * a + l) c k =
        aim pl.val A ℓ.attempts.val ((ℓ.attempts.val * A + 3) / 4) ((ℓ.attempts.val * A + 3) / 4 * ℓ.blocks.val) a l c k ⦄ := by
  have big := hw.max
  have big' := pl.property
  have s13 := bits13
  have p1 : 0 < ℓ.attempts.val := Nat.pos_of_mul_pos_left h1
  have p2 : ℓ.attempts.val ≤ 2 ^ 16 := (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h1)).trans h2
  have p3 : ℓ.attempts.val * A ≤ 2 ^ 16 * 17 := Nat.mul_le_mul p2 hA
  have p4 : ℓ.attempts.val * row.active.val ≤ 2 ^ 16 * 17 := hr ▸ p3
  unfold draw.spread Layout.count
  step as ⟨n, hn⟩
  rw [hr] at hn
  step as ⟨e, he⟩
  have he : e.val = (n.val + 3) / 4 := by simpa using he
  have p5 : e.val * ℓ.blocks.val ≤ Usize.max := by rw [he, hn]; omega
  step as ⟨w, hw'⟩
  step as ⟨m, hm⟩
  step as ⟨V, hV⟩
  have hV : V.val = (ℓ.blocks.val * ℓ.attempts.val + 63) / 64 := by simpa [hm] using hV
  step as ⟨i1, g1⟩
  step as ⟨i2, g2⟩
  have zero : draw.spread_loop0 ⟨0#usize, i2⟩ V (alloc.vec.Vec.with_capacity small.Wire i1) ⦃ r => r.val.length = i2.val ∧
      ∀ i < i2.val, (r.val[i]!).val = .replicate (8 * V.val) 0#u64 ⦄ := by
    unfold draw.spread_loop0
    refine index_loop _ (fun j (r : alloc.vec.Vec small.Wire) => r.val.length = j ∧ ∀ i < j, (r.val[i]!).val = .replicate (8 * V.val) 0#u64) _ _ _ _ (by simp)
      ⟨rfl, by simp⟩ ?_ ?_
    · rintro j it it' r hj e0 ⟨q1, q2⟩
      simp only [draw.spread_loop0.body, e0, bind_tc_ok, small.Wire.zero]
      step as ⟨k, hk⟩
      step as ⟨z, hz, _⟩
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, by simp [hr', q1], fun i hi => ?_⟩
      rw [hr']
      by_cases c : i < j.val
      · rw [← q2 i c, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), getElem!_pos]
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega), List.getElem_singleton, hz, hk]
    · rintro it it' r e0 h
      simp only [draw.spread_loop0.body, e0, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h⟩
  step with zero as ⟨o, o1, o2⟩
  have l13 : i2.val = 13 * A := by rw [g2, hr, s13, mul_comm]
  refine spec_mono (put_all hw hA V (by omega) pl row.active ℓ.blocks ℓ.attempts n e w hr h0 hn he hw' (by rw [hp, hw', he, hn]) (by omega) p1 o
    ⟨o1.trans l13, fun i hi => by rw [o2 i (by omega), List.length_replicate]⟩ fun i hi c h8 k hk => ?_) fun r h => by rw [hV, hw', he, hn] at h; exact h
  have : c * V.val ≤ 7 * V.val := Nat.mul_le_mul_right _ (by omega)
  rw [wb, o2 i (by omega), rep_bang _ _ _ (by omega)]; simp

end Dr
end Refine.Pingo.Eng
