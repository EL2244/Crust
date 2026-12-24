import Refine.SeedEngine.Proof.Draw.TensSinkBits
/-! # Refused strings of ten bits leave the sums again -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw.Tens
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {len N n : ℕ} {σ : ℕ → ℕ} {s0 : draw.tens.Sums} {B : ℕ → Prop}

/-- The first n of 32 groups hold the strings from number 3 a on, and the others hold no refused string. -/
def Holds32 (b : List U8) (σ : ℕ → ℕ) (a n : ℕ) : Prop := 128 ≤ b.length ∧ n ≤ 32 ∧ ∀ i < 32, ∀ k < 3,
  (i < n → tenOf b i k = σ (3 * (a + i) + k)) ∧ (n ≤ i → tenOf b i k < 1021)

theorem ne_zero32 (x : U32) : (x != 0#u32) = true ↔ x.val ≠ 0 := by
  rw [bne_iff_ne, Ne, Ne, UScalar.eq_equiv]; rfl

/-- Bit 32 k + i marks string k of group i. -/
theorem mend_marks (b : Slice U8) (lb : 128 ≤ b.val.length) : draw.tens.Sums.mend_loop0 ⟨0#usize, 3#usize⟩ b 0#u128 ⦃ m =>
    ∀ v, m.val.testBit v = decide (v < 96 ∧ 1021 ≤ tenOf b.val (v % 32) (v / 32)) ⦄ := by
  have run := run_val
  unfold draw.tens.Sums.mend_loop0
  refine index_loop _ (fun k (m : U128) => ∀ v, m.val.testBit v = decide (v < 32 * k ∧ 1021 ≤ tenOf b.val (v % 32) (v / 32))) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro k it it' m hk e I
    have hk : k.val < 3 := hk
    simp only [draw.tens.Sums.mend_loop0.body, e, bind_tc_ok]
    step with refused_spec b k lb hk as ⟨x, hx⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨m1, e4⟩
    refine ⟨_, rfl, fun v => ?_⟩
    rw [e4, UScalar.val_or, Nat.testBit_or, I v, e3, U128.size, U128.numBits, show UScalarTy.U128.numBits = 128 from rfl,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, e1, U32.cast_U128_val_eq, hx, e2, run, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    by_cases c : v / 32 = k.val
    · rw [show v - 32 * k.val = v % 32 by omega, c]; omega
    · omega
  · intro it it' m e I
    simp only [draw.tens.Sums.mend_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem mend_spec (W : Words64) (b : Slice U8) (a : Usize) (hb : Holds32 b.val σ a.val n)
    (hN : 3 * (a.val + n) ≤ N) (hl : N ≤ 3 * len) (hc : N < 2 ^ 60) (s : draw.tens.Sums) (h : At σ s0 s len N B)
    (hB : ∀ j, 3 * a.val ≤ j → j < 3 * (a.val + n) → ¬ B j) :
    draw.tens.Sums.mend s a b ⦃ s' => At σ s0 s' len N fun j => B j ∨ (3 * a.val ≤ j ∧ j < 3 * (a.val + n)) ⦄ := by
  have um := umax W
  have run := run_val
  have lb := hb.1
  unfold draw.tens.Sums.mend
  step as ⟨i, e1⟩
  step as ⟨c, e2, e3⟩
  obtain ⟨lc, n32, hb⟩ : Holds32 c.val σ a.val n := by
    have e : c.val = b.val.take 128 := by rw [e2, show i.val = 128 by omega]; simp [List.slice]
    refine ⟨by rw [e, List.length_take]; omega, hb.2.1, fun i hi k hk => ?_⟩
    rw [e, tenOf_take _ (by omega)]; exact hb.2.2 i hi k hk
  step with mend_marks c lc as ⟨m, hm⟩
  step as ⟨y, e4⟩
  subst e4
  unfold draw.tens.Sums.mend_loop1
  refine loop.spec_decr_nat (fun z => z.2.val) (fun z =>
    (∀ v, z.2.val.testBit v = true → v < 96 ∧ v % 32 < n ∧ 1021 ≤ σ (3 * (a.val + v % 32) + v / 32)) ∧
    At σ s0 z.1 len N fun j => B j ∨ (3 * a.val ≤ j ∧ j < 3 * (a.val + n) ∧ z.2.val.testBit (32 * (j % 3) + (j / 3 - a.val)) = false))
    _ _ _ ?_ ⟨fun v hv => ?_, h.congr (fun j hj => ⟨fun c => c.elim id fun c => ?_, .inl⟩) fun j c => c.elim (h.2.2 j) fun c => by omega⟩
  rotate_left
  · rw [hm v, decide_eq_true_eq] at hv
    obtain ⟨p1, p2⟩ := hb (v % 32) (by omega) (v / 32) (by omega)
    have : v % 32 < n := by_contra fun c => by have := p2 (by omega); omega
    exact ⟨hv.1, this, p1 this ▸ hv.2⟩
  · exfalso
    obtain ⟨c1, c2, c4⟩ := c
    have := (hb (j / 3 - a.val) (by omega) (j % 3) (by omega)).1 (by omega)
    rw [show 3 * (a.val + (j / 3 - a.val)) + j % 3 = j by omega] at this
    rw [hm, show (32 * (j % 3) + (j / 3 - a.val)) % 32 = j / 3 - a.val by omega, show (32 * (j % 3) + (j / 3 - a.val)) / 32 = j % 3 by omega,
      this, decide_eq_false_iff_not] at c4
    exact c4 ⟨by omega, hj⟩
  rintro ⟨s, x⟩ ⟨q1, q2⟩
  dsimp only at q1 q2
  simp only [draw.tens.Sums.mend_loop1.body]
  split
  · rename_i d
    have d : x.val ≠ 0 := (nums.2.2.2.2.2.1 x 0#u128).1 d
    obtain ⟨z1, z2, z3⟩ := low_bit d (show x.val < 2 ^ 128 from x.hBounds)
    step as ⟨v, ev⟩
    step as ⟨i1, f1⟩
    step as ⟨i2, f2⟩
    step as ⟨v', ev'⟩
    step as ⟨i4, f4⟩
    step as ⟨k, f5⟩
    rw [← ev] at z1 z2 z3 ev'
    obtain ⟨z0, z4, z5⟩ := q1 _ z2
    have f2 : i2.val = v.val % 32 := by rw [f2, f1, run, U32.cast_Usize_val_eq]
    have f5 : k.val = v.val / 32 := by rw [f5, f4, run, U32.cast_Usize_val_eq, ev']
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step with group_spec c i2 (by omega) as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    have e7 : i7.val = 3 * (a.val + v.val % 32) + v.val / 32 := by omega
    have t8 : i11.val = σ (3 * (a.val + v.val % 32) + v.val / 32) := by
      rw [e11, and_1023, e10, e8, e9, f2, f5, Nat.shiftRight_eq_div_pow]; exact (hb _ (by omega) _ (by omega)).1 z4
    step with add_spec s q2.1.1 i7 (by omega) i12 as ⟨s1, a1, a2⟩
    step as ⟨i13, e13⟩
    step as ⟨i14, e14⟩
    step as ⟨i15, e15⟩
    have ll := q2.2.1.length (N := N) fun j c => q2.2.2 j c.1
    rw [nats_length, ← a2] at ll
    step as ⟨r, e16⟩
    step as ⟨i16, e17⟩
    step as ⟨x1, e18⟩
    have z6 : ∀ w, x1.val.testBit w = (x.val.testBit w && decide (w ≠ v.val)) := fun w => by rw [e18, UScalar.val_and, e17, z3]
    refine ⟨fun w hw => q1 w (by rw [z6] at hw; simp at hw; exact hw.1), q2.check (i := 3 * (a.val + v.val % 32) + v.val / 32) (by omega) ?_ z5
      (e7 ▸ a1) (cast_neg32 (t8 ▸ i11.hBounds) (t8 ▸ e12)) ?_ fun j => ?_, ?_⟩
    · rintro (d | d)
      · exact hB _ (by omega) (by omega) d
      · rw [show 32 * ((3 * (a.val + v.val % 32) + v.val / 32) % 3) + ((3 * (a.val + v.val % 32) + v.val / 32) / 3 - a.val) = v.val by omega,
          z2] at d
        exact absurd d.2.2 (by simp)
    · rw [e16, a2, nats_append, show nats [i15] = [3 * (a.val + v.val % 32) + v.val / 32] by simp [nats]; omega]
    · simp only [z6, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not]
      constructor
      · rintro (d | ⟨d1, d2, d | d⟩)
        · exact .inl (.inl d)
        · exact .inl (.inr ⟨d1, d2, d⟩)
        · exact .inr (by omega)
      · rintro ((d | ⟨d1, d2, d⟩) | d)
        · exact .inl d
        · exact .inr ⟨d1, d2, .inl d⟩
        · exact .inr ⟨by omega, by omega, .inr (by omega)⟩
    · have : x1.val ≤ i16.val := by rw [e18, UScalar.val_and]; exact Nat.and_le_right
      show x1.val < x.val
      omega
  · rename_i d
    have d : x.val = 0 := by_contra fun e => d ((nums.2.2.2.2.2.1 x 0#u128).2 e)
    exact (spec_ok _).2 (q2.congr (fun j _ => by simp [d]) fun j d => d.elim (h.2.2 j) fun d => by omega)

end Refine.SeedEngine.Batch.Proof.Draw.Tens
