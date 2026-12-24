import Refine.MoulinHelped.Core.Proof.Gauss.ScanDigitsTurn
namespace Refine.Helped.Scan
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss

def digitAt (o : List U64) (a k : ℕ) : ℕ :=
  let w := a % 8 + 8 * k
  let s := 8 * (a % 64 / 8) + 4 * (a / 64)
  nib (bit o w s) (bit o w (s + 1)) (bit o w (s + 2)) (bit o w (s + 3))
def Done (o : List U64) (m : ℕ) (bits : Array U64 512#usize) (below : Array U64 2176#usize) : Prop :=
  (∀ n < 512, ∀ k < 64, bit bits.val n k = if n % 64 < 8 ∧ 8 * (n / 64) + n % 64 < m then bit o (n % 64 + 8 * k) (8 * (n / 64))
    else bit o (n % 64 + 64 * (k / 8)) (8 * (n / 64) + k % 8)) ∧ Ends below ∧
  ∀ n, 1 ≤ n / 128 → n / 128 < 16 → n % 64 < m → ∀ k < 64, bit below.val n k = decide (digitAt o (n % 128) k < n / 128)

theorem word_at (w : Array U64 8#usize) (i : Usize) (h : i.val < 8) :
    Array.index_usize w i ⦃ x => ∀ k, x.val.testBit k = bit w.val i.val k ⦄ :=
  spec_mono (at_spec w i h) fun _ e _ => by rw [e]; rfl
theorem bytes_spec {o : List U64} (bits : Array U64 512#usize) (below : Array U64 2176#usize) (block : Usize)
    (hb : block.val < 8) (h : Done o (8 * block.val) bits below) :
    scan.bytes bits below block ⦃ r => Done o (8 * (block.val + 1)) r.1 r.2 ⦄ := by
  unfold scan.bytes scan.bytes_loop
  refine span_loop _ (fun p (r : Array U64 512#usize × Array U64 2176#usize) => Done o (8 * block.val + p) r.1 r.2)
    _ _ _ _ (by simp) h ?_ ?_
  · rintro x it it' ⟨r, u⟩ _ hx e ⟨h1, h2, h3⟩
    have hx : x.val < 8 := hx
    dsimp only at h1 h2 h3
    unfold scan.bytes_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    step with eight_spec as ⟨w, ew⟩
    obtain ⟨w1, q1, e1⟩ := spec_imp_exists (step_spec 4#usize 4#u32 w (by decide))
    obtain ⟨w2, q2, e2⟩ := spec_imp_exists (step_spec 2#usize 2#u32 w1 (by decide))
    obtain ⟨w3, q3, e3⟩ := spec_imp_exists (step_spec 1#usize 1#u32 w2 (by decide))
    simp only [q1, q2, q3, bind_tc_ok]
    have t : ∀ b < 8, ∀ k < 64, bit w3.val b k = bit o (x.val + 8 * k) (8 * block.val + b) := by
      intro b hb k hk
      rw [turn_bits e1 e2 e3 b hb k hk, bit, ew _ (by omega), ← bit, h1 _ (by omega) _ (by omega), if_neg (by omega)]
      congr 1 <;> omega
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    step with word_at as ⟨a0, f0⟩
    step with word_at as ⟨a1, f1⟩
    step with word_at as ⟨a2, f2⟩
    step with word_at as ⟨a3, f3⟩
    step with digit_spec as ⟨u1, g1⟩
    step as ⟨i8, ei8⟩
    step as ⟨i9, ei9⟩
    step as ⟨i10, ei10⟩
    step with word_at as ⟨a4, f4⟩
    step with word_at as ⟨a5, f5⟩
    step with word_at as ⟨a6, f6⟩
    step with word_at as ⟨a7, f7⟩
    step with digit_spec as ⟨u2, g2⟩
    step with word_at as ⟨b0, f8⟩
    step as ⟨i16, ei16⟩
    step as ⟨i17, ei17⟩
    step with set_spec as ⟨s, es⟩
    have p3 : i3.val = 8 * block.val + x.val := by omega
    have p10 : i10.val = 8 * block.val + x.val + 64 := by omega
    have p17 : i17.val = 64 * block.val + x.val := by omega
    refine ⟨_, rfl, fun n hn k hk => ?_, fun n hn k hk => ?_, fun n n1 n2 n3 k hk => ?_⟩
    · dsimp only
      by_cases c : n = i17.val
      · rw [bit, es, if_pos c, f8, t _ (by decide) k hk, if_pos (by omega)]; congr 1 <;> omega
      · rw [bit, es, if_neg c, ← bit, h1 n hn k hk]
        exact if_congr (by omega) rfl rfl
    · dsimp only
      rw [g2 _ k hk, if_neg (by omega), g1 _ k hk, if_neg (by omega), g2 _ k hk, if_neg (by omega), g1 _ k hk, if_neg (by omega)]
      exact h2 n hn k hk
    · dsimp only
      rw [g2 _ k hk]
      split
      · rw [f4, f5, f6, f7, t _ (by decide) k hk, t _ (by decide) k hk, t _ (by decide) k hk, t _ (by decide) k hk, digitAt,
          show n % 128 % 8 = x.val by omega, show n % 128 % 64 / 8 = block.val by omega, show n % 128 / 64 = 1 by omega]
      · rw [g1 _ k hk]
        split
        · rw [f0, f1, f2, f3, t _ (by decide) k hk, t _ (by decide) k hk, t _ (by decide) k hk, t _ (by decide) k hk, digitAt,
            show n % 128 % 8 = x.val by omega, show n % 128 % 64 / 8 = block.val by omega, show n % 128 / 64 = 0 by omega]
        · exact h3 n n1 n2 (by omega) k hk
  · rintro it it' ⟨r, u⟩ e hI
    unfold scan.bytes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem dig_nib (x p : ℕ) : dig x p =
    nib (x.testBit (4 * p)) (x.testBit (4 * p + 1)) (x.testBit (4 * p + 2)) (x.testBit (4 * p + 3)) := by
  have f : ∀ z < 16, z = nib (z.testBit 0) (z.testBit 1) (z.testBit 2) (z.testBit 3) := by decide +kernel
  have g (i) (hi : i < 4) : (dig x p).testBit i = x.testBit (4 * p + i) := by
    rw [dig, show 16 = 2 ^ 4 from rfl, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i]
    simp [hi]
  rw [f _ (dig_lt x p), g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide)]; rfl
theorem drawIn_bit (o : List U64) (j d : ℕ) {s : ℕ} (hs : s < 128) :
    (drawIn o j d).testBit s = bit o (8 * d + 4 * (s / 64) + j) (s % 64) := by
  have lt : (o[8 * d + j]!).val < 2 ^ 64 := (o[8 * d + j]!).bv.isLt
  rw [drawIn, Nat.add_comm, Nat.testBit_two_pow_mul_add _ lt]
  split
  · rw [show s / 64 = 0 by omega, show s % 64 = s by omega]; rfl
  · rw [show s / 64 = 1 by omega, show s % 64 = s - 64 by omega]; rfl

theorem place_bits : ∀ p < 32, ∀ j < 4, ∀ i < 4, (placeAt p + j) % 8 = 4 * ((4 * p + i) / 64) + j ∧
    8 * ((placeAt p + j) % 64 / 8) + 4 * ((placeAt p + j) / 64) + i = (4 * p + i) % 64 := by decide +kernel
@[step] theorem digits_spec (bits : Array U64 512#usize) (below : Array U64 2176#usize) (h : Ends below) :
    scan.digits bits below ⦃ r => Ends r.2 ∧ Sorted r.2 (drawIn bits.val) ∧
      ∀ j < 4, ∀ d < 64, bit r.1.val j d = (drawIn bits.val j d).testBit 0 ⦄ := by
  unfold scan.digits scan.digits_loop1
  step with digits_loop0_spec as ⟨b, hb⟩
  refine span_loop _ (fun p (r : Array U64 512#usize × Array U64 2176#usize) => Done bits.val (8 * p) r.1 r.2)
    _ _ _ _ (by simp) ⟨fun n hn k hk => (hb n hn k hk).trans (if_neg fun c => Nat.not_lt_zero _ c.2).symm, h,
      fun n _ _ c => absurd c (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro x it it' ⟨r, u⟩ _ hx e hI
    unfold scan.digits_loop1.body
    simp only [e, bind_tc_ok]
    step with bytes_spec as ⟨r1, u1, g⟩
    exact ⟨_, rfl, g⟩
  · rintro it it' ⟨r, u⟩ e hI
    unfold scan.digits_loop1.body
    simp only [e, bind_tc_ok]
    obtain ⟨h1, h2, h3⟩ : Done bits.val 64 r u := hI
    refine (spec_ok _).2 ⟨_, rfl, h2, fun v hv p hp j hj d hd => ?_, fun j hj d hd => ?_⟩
    · have pa : placeAt p = 64 * (p % 2) + 8 * (p / 2 % 8) + 4 * (p / 16) := rfl
      have dl := dig_lt (drawIn bits.val j d) p
      dsimp only
      by_cases v0 : v = 0
      · subst v0; rw [Nat.mul_zero, Nat.zero_add, (h2 _ (by omega) d hd).1]; simp
      by_cases v16 : v = 16
      · subst v16; rw [Nat.add_assoc, (h2 _ (by omega) d hd).2]; simp [dl]
      rw [h3 _ (by omega) (by omega) (by omega) d hd, dig_nib, drawIn_bit _ _ _ (by omega), drawIn_bit _ _ _ (by omega),
        drawIn_bit _ _ _ (by omega), drawIn_bit _ _ _ (by omega), digitAt, show (128 * v + placeAt p + j) / 128 = v by omega]
      rw [show (128 * v + placeAt p + j) % 128 = placeAt p + j by omega]
      have f := place_bits p hp j hj
      have f0 := f 0 (by decide); have f1 := f 1 (by decide); have f2 := f 2 (by decide); have f3 := f 3 (by decide)
      congr 3 <;> congr 1 <;> omega
    · dsimp only
      rw [h1 j (by omega) d hd, if_pos (by omega), drawIn_bit _ _ _ (by omega)]; congr 1 <;> omega
end Refine.Helped.Scan
