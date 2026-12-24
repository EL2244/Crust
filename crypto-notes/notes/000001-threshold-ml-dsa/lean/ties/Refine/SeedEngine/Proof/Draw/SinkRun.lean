import Refine.SeedEngine.Proof.Draw.SinkMend
/-! # A run of words joins the sums -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {OWN : Bool} {len n a : ℕ} {σ : ℕ → ℕ} {s0 : draw.Sums OWN}

/-- The strings of the first k of n words are added, times c. -/
def Halves (σ : ℕ → ℕ) (a n k : ℕ) (c : ZMod (2 ^ 64)) (low high low' high' : Slice U64) : Prop :=
  low'.val.length = n ∧ high'.val.length = n ∧ ∀ w < n,
    ((low'.val[w]!).val : ZMod (2 ^ 64)) = (low.val[w]!).val + (if w < k then (σ (2 * (a + w)) : ZMod (2 ^ 64)) else 0) * c ∧
    ((high'.val[w]!).val : ZMod (2 ^ 64)) = (high.val[w]!).val + (if w < k then (σ (2 * (a + w) + 1) : ZMod (2 ^ 64)) else 0) * c
theorem Halves.next {c low high x y x' y'} {k : Usize} (h : Halves σ a n k.val c low high x y) (hk : k.val < n) {u v : U64}
    (hx : x' = x.set k u) (hy : y' = y.set k v) (hu : (u.val : ZMod (2 ^ 64)) = (x.val[k.val]!).val + σ (2 * (a + k.val)) * c)
    (hv : (v.val : ZMod (2 ^ 64)) = (y.val[k.val]!).val + σ (2 * (a + k.val) + 1) * c) : Halves σ a n (k.val + 1) c low high x' y' := by
  obtain ⟨l1, l2, p⟩ := h
  refine ⟨by simp [hx, l1], by simp [hy, l2], fun w hw => ?_⟩
  obtain ⟨p1, p2⟩ := p w hw
  by_cases d : w = k.val
  · subst d
    rw [if_neg (by omega), zero_mul, add_zero] at p1 p2
    rw [show x'.val[k.val]! = u by rw [hx]; simp_lists, show y'.val[k.val]! = v by rw [hy]; simp_lists, hu, hv, p1, p2,
      if_pos (by omega), if_pos (by omega)]
    exact ⟨rfl, rfl⟩
  · rw [show x'.val[w]! = x.val[w]! by rw [hx]; simp_lists, show y'.val[w]! = y.val[w]! by rw [hy]; simp_lists, p1, p2]
    simp only [show w < k.val + 1 ↔ w < k.val by omega, and_self]
theorem low_half {both : U64} {x : U32} {y : U64} {lo hi : ℕ} (hb : both.val = lo + 2 ^ 32 * hi) (hl : lo < 2 ^ 23)
    (hx : x = UScalar.cast .U32 both) (hy : y = UScalar.cast .U64 x) : y.val = lo := by
  rw [hy, U32.cast_U64_val_eq, hx, UScalar.cast_val_eq, hb, show UScalarTy.U32.numBits = 32 from rfl]; omega
theorem high_half {both y : U64} {lo hi : ℕ} (hb : both.val = lo + 2 ^ 32 * hi) (hl : lo < 2 ^ 23) (hy : y.val = both.val >>> 32) :
    y.val = hi := by
  rw [hy, hb, Nat.shiftRight_eq_div_pow]; omega

theorem run_weighed (b : Slice U8) (stop : Usize) (hb : Carries b σ a stop.val) (weight : U64) (low high : Slice U64)
    (l1 : low.val.length = stop.val) (l2 : high.val.length = stop.val) :
    draw.Sums.run_loop0 ⟨0#usize, stop⟩ b weight 0#u64 low high ⦃ r => Halves σ a stop.val stop.val weight.val low high r.2.1 r.2.2 ∧
      ∀ j, 2 * a ≤ j → j < 2 * (a + stop.val) → q ≤ σ j → r.1.val.testBit (23 + 32 * (j % 2)) = true ⦄ := by
  unfold draw.Sums.run_loop0
  refine index_loop _ (fun k (r : U64 × Slice U64 × Slice U64) => Halves σ a stop.val k weight.val low high r.2.1 r.2.2 ∧
      ∀ j, 2 * a ≤ j → j < 2 * (a + k) → q ≤ σ j → r.1.val.testBit (23 + 32 * (j % 2)) = true) _ _ _ _ (by simp)
    ⟨⟨l1, l2, by simp⟩, fun j => by simp; omega⟩ ?_ ?_
  · rintro w it it' ⟨o, x, y⟩ hw e ⟨p1, p2⟩
    have m1 := p1.1
    have m2 := p1.2.1
    dsimp only at p1 p2 m1 m2
    simp only [draw.Sums.run_loop0.body, e, bind_tc_ok]
    step with hb.2.2 w hw as ⟨v, hv⟩
    step as ⟨both, e1⟩
    step as ⟨i1, e2⟩
    step as ⟨o1, e3⟩
    step with Residue.slice_at_spec x w (by omega) as ⟨i2, e4⟩
    step as ⟨i3, e5⟩
    step as ⟨i4, e6⟩
    step as ⟨i5, e7⟩
    step as ⟨i6, e8⟩
    step as ⟨x1, e9⟩
    step with Residue.slice_at_spec y w (by omega) as ⟨i7, e10⟩
    step as ⟨i8, e11⟩
    step as ⟨i9, e12⟩
    step as ⟨i10, e13⟩
    step as ⟨y1, e14⟩
    obtain ⟨g1, g2⟩ := gap_bits (e1.trans hv) (hb.2.1 _) (hb.2.1 _) e2
    refine ⟨_, rfl, p1.next hw e9 e14 ?_ ?_, fun j h1 h2 h3 => ?_⟩
    · rw [e8, cast_add, e7, cast_mul, e4, low_half (e1.trans hv) (hb.2.1 _) e5 e6]
    · rw [e13, cast_add, e12, cast_mul, e10, high_half (e1.trans hv) (hb.2.1 _) e11]
    · show o1.val.testBit _ = true
      rw [e3, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
      by_cases c : j < 2 * (a + w.val)
      · exact .inl (p2 j h1 c h3)
      · obtain rfl | rfl : j = 2 * (a + w.val) ∨ j = 2 * (a + w.val) + 1 := by omega
        · exact .inr (by rw [show 2 * (a + w.val) % 2 = 0 by omega]; exact g1 h3)
        · exact .inr (by rw [show (2 * (a + w.val) + 1) % 2 = 1 by omega]; exact g2 h3)
  · rintro it it' ⟨o, x, y⟩ e I
    simp only [draw.Sums.run_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem run_plain (b : Slice U8) (stop : Usize) (hb : Carries b σ a stop.val) (low high : Slice U64)
    (l1 : low.val.length = stop.val) (l2 : high.val.length = stop.val) :
    draw.Sums.run_loop1 ⟨0#usize, stop⟩ b low high ⦃ r => Halves σ a stop.val stop.val 1 low high r.1 r.2 ⦄ := by
  unfold draw.Sums.run_loop1
  refine index_loop _ (fun k (r : Slice U64 × Slice U64) => Halves σ a stop.val k 1 low high r.1 r.2) _ _ _ _ (by simp)
    ⟨l1, l2, by simp⟩ ?_ ?_
  · rintro w it it' ⟨x, y⟩ hw e p1
    have m1 := p1.1
    have m2 := p1.2.1
    dsimp only at p1 m1 m2
    simp only [draw.Sums.run_loop1.body, e, bind_tc_ok]
    step with hb.2.2 w hw as ⟨v, hv⟩
    step as ⟨both, e1⟩
    step with Residue.slice_at_spec x w (by omega) as ⟨i1, e4⟩
    step as ⟨i2, e5⟩
    step as ⟨i3, e6⟩
    step as ⟨i4, e8⟩
    step as ⟨x1, e9⟩
    step with Residue.slice_at_spec y w (by omega) as ⟨i5, e10⟩
    step as ⟨i6, e11⟩
    step as ⟨i7, e13⟩
    step as ⟨y1, e14⟩
    refine ⟨_, rfl, p1.next hw e9 e14 ?_ ?_⟩
    · rw [e8, cast_add, e4, low_half (e1.trans hv) (hb.2.1 _) e5 e6, mul_one]
    · rw [e13, cast_add, e10, high_half (e1.trans hv) (hb.2.1 _) e11, mul_one]
  · rintro it it' ⟨x, y⟩ e I
    simp only [draw.Sums.run_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem pair_back {p : draw.Pair} {low high low' high' : Slice U64} {r r1 : draw.Room} {c}
    (g : ∀ t < n, low.val[t]! = roomAt p.low (a + t)) (g1 : ∀ t < n, high.val[t]! = roomAt p.high (a + t))
    (b : RoomOk r len ∧ ∀ w < len, roomAt r w = if a ≤ w ∧ w < a + n then low'.val[w - a]! else roomAt p.low w)
    (b1 : RoomOk r1 len ∧ ∀ w < len, roomAt r1 w = if a ≤ w ∧ w < a + n then high'.val[w - a]! else roomAt p.high w)
    (h : Halves σ a n n c low high low' high') :
    PairAdds p ⟨r, r1⟩ len fun j => (if 2 * a ≤ j ∧ j < 2 * (a + n) then (σ j : ZMod (2 ^ 64)) else 0) * c := by
  refine ⟨⟨b.1, b1.1⟩, fun j hj => ?_⟩
  unfold pairAt
  by_cases d : 2 * a ≤ j ∧ j < 2 * (a + n)
  · have := h.2.2 (j / 2 - a) (by omega)
    rw [g _ (by omega), g1 _ (by omega), if_pos (by omega), if_pos (by omega), show a + (j / 2 - a) = j / 2 by omega] at this
    by_cases e : j % 2 = 0
    · simp only [if_pos e, if_pos d]; rw [b.2 _ (by omega), if_pos (by omega), this.1, show 2 * (j / 2) = j by omega]
    · simp only [if_neg e, if_pos d]; rw [b1.2 _ (by omega), if_pos (by omega), this.2, show 2 * (j / 2) + 1 = j by omega]
  · by_cases e : j % 2 = 0
    · simp only [if_pos e, if_neg d]; rw [b.2 _ (by omega), if_neg (by omega), zero_mul, add_zero]
    · simp only [if_neg e, if_neg d]; rw [b1.2 _ (by omega), if_neg (by omega), zero_mul, add_zero]
theorem At.raw {s s1 : draw.Sums OWN} (h : At σ s0 s len (2 * a) (· < 2 * a))
    (h1 : Adds s s1 len fun j => if 2 * a ≤ j ∧ j < 2 * (a + n) then (σ j : ZMod (2 ^ 64)) else 0) (h2 : s1.refused = s.refused) :
    At σ s0 s1 len (2 * (a + n)) (· < 2 * a) := by
  refine ⟨h.1.trans h1 fun j _ => ?_, h2 ▸ h.2.1, fun j c => by omega⟩
  by_cases c : j < 2 * a
  · simp [c, show j < 2 * (a + n) by omega, show ¬ 2 * a ≤ j by omega]
  · simp [c, show 2 * a ≤ j by omega]

theorem mend_or_not (W : Words64) (b : Slice U8) (a : Usize) (hb : Carries b σ a.val n) (hn : n ≤ 128) (hl : a.val + n ≤ len)
    (hc : a.val + n < 2 ^ 58) (s : draw.Sums OWN) (h : At σ s0 s len (2 * (a.val + n)) (· < 2 * a.val)) (x : U64)
    (hx : ∀ j, 2 * a.val ≤ j → j < 2 * (a.val + n) → q ≤ σ j → x.val.testBit (23 + 32 * (j % 2)) = true) :
    (do let i1 ← lift (x &&& draw.OVER)
        let o ← ct.open core.core.marker.CopyBool (i1 != 0#u64)
        if o then draw.Sums.mend s a b else ok s) ⦃ s' => At σ s0 s' len (2 * (a.val + n)) (· < 2 * (a.val + n)) ⦄ := by
  step as ⟨i1, e1⟩
  step as ⟨o, e2⟩
  split
  · exact mend_spec W b a hb hn hl hc s h
  · rename_i c
    have c : i1.val = 0 := by_contra fun d => c (e2 ▸ (nums.2.2.2.2.2.1 i1 0#u64).2 d)
    refine (spec_ok _).2 (h.congr (fun j hj => ⟨fun d => by_contra fun d' => ?_, fun d => by omega⟩) fun j d => d)
    have : i1.val.testBit (23 + 32 * (j % 2)) = true := by
      rw [e1, UScalar.val_and, Nat.testBit_and, hx j (by omega) d hj, (over_bit _).2 (by omega)]; rfl
    simp [c] at this

theorem run_spec (W : Words64) (b : Slice U8) (a : Usize) (hb : Carries b σ a.val n) (hn : n ≤ 128) (hl : a.val + n ≤ len)
    (hc : a.val + n < 2 ^ 58) (s : draw.Sums OWN) (h : At σ s0 s len (2 * a.val) (· < 2 * a.val)) :
    draw.Sums.run s a b ⦃ s' => At σ s0 s' len (2 * (a.val + n)) (· < 2 * (a.val + n)) ⦄ := by
  have lb := hb.1
  obtain ⟨⟨k1, k2⟩, k3⟩ := h.1.1
  unfold draw.Sums.run
  step as ⟨stop, e1⟩
  obtain rfl : n = stop.val := by simp only [Slice.len_val, Slice.length] at e1; omega
  step as ⟨weight, e2⟩
  have e2 : weight.val = s.weight.val := by rw [e2, U32.cast_U64_val_eq]
  step with room_part_spec W _ k1 a stop hl as ⟨low, back, l1, g1, b1⟩
  step with room_part_spec W _ k2 a stop hl as ⟨high, back1, l2, g2, b2⟩
  refine spec_bind (run_weighed b stop hb weight low high l1 l2) ?_
  rintro ⟨x, low1, high1⟩ ⟨p1, p2⟩
  obtain ⟨w1, w2⟩ := pair_back g1 g2 (b1 low1 p1.1) (b2 high1 p1.2.1) p1
  rw [e2] at w2
  show (if OWN = true then _ else _) ⦃ _ ⦄
  split
  · rename_i o
    have k4 := k3
    rw [if_pos o] at k4
    step with room_part_spec W _ k4.1 a stop hl as ⟨low2, back2, l3, g3, b3⟩
    step with room_part_spec W _ k4.2 a stop hl as ⟨high2, back3, l4, g4, b4⟩
    refine spec_bind (run_plain b stop hb low2 high2 l3 l4) ?_
    rintro ⟨low3, high3⟩ p3
    obtain ⟨w3, w4⟩ := pair_back g3 g4 (b3 low3 p3.1) (b4 high3 p3.2.1) p3
    exact mend_or_not W b a hb hn hl hc { s with weighed := ⟨back low1, back1 high1⟩, plain := ⟨back2 low3, back3 high3⟩ }
      (h.raw ⟨⟨w1, by rw [if_pos o]; exact w3⟩, rfl, fun j hj => ⟨w2 j hj, fun _ => (w4 j hj).trans (by simp only [mul_one])⟩⟩ rfl) x p2
  · rename_i o
    exact mend_or_not W b a hb hn hl hc { s with weighed := ⟨back low1, back1 high1⟩ }
      (h.raw ⟨⟨w1, k3⟩, rfl, fun j hj => ⟨w2 j hj, fun c => absurd c o⟩⟩ rfl) x p2

end Refine.SeedEngine.Batch.Proof.Draw
