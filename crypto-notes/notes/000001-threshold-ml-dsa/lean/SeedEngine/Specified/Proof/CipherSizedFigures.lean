import SeedEngine.Specified.Proof.CipherSizedClosed
import SeedEngine.Specified.Proof.CipherCalls
import SeedEngine.Specified.Proof.CipherSparesFigures
/-! The price of a label for a program, sums over batches, figures, and both set-ups at size. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Dealing
open Setup.Setting (reorder unhedged)

theorem sizePriced : SizePriced := by
  intro E Y S P L N o z caps a b h
  have := sum_caps (long := L.long) (cap := fun b => N.cap (b, o)) (x := Fintype.card L.Blk) (by exact_mod_cast a) b _ caps h
  rwa [List.map_ofFn, List.sum_ofFn] at this

theorem sum_batches {ι : Type} (s : Finset ι) {l w : ι → ℝ} {n B : ℕ} (hw : ∀ x, 2 * w x ≤ (l x + l x / 128 + 771) ^ 2 / 2 ^ 128)
    (hn : #s ≤ n) (h : ∑ x ∈ s, l x ^ 2 ≤ n * B ^ 2) : ∑ x ∈ s, w x ≤ batchesPrice n B / 2 := by
  have c : (#s : ℝ) ≤ n := by exact_mod_cast hn
  have a : ∑ x ∈ s, l x ≤ n * B := abs_le_of_sq_le_sq' (sq_sum_le_card_mul_sum_sq.trans
    ((mul_le_mul c h (sum_nonneg fun _ _ => sq_nonneg _) n.cast_nonneg).trans (le_of_eq (by ring)))) (by positivity) |>.2
  have e : ∑ x ∈ s, (l x + l x / 128 + 771) ^ 2 =
      (129 / 128) ^ 2 * ∑ x ∈ s, l x ^ 2 + 2 * 771 * (129 / 128) * ∑ x ∈ s, l x + #s * 771 ^ 2 := by
    rw [mul_sum, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have k := sum_le_sum fun x (_ : x ∈ s) => hw x
  rw [← mul_sum, ← sum_div, e] at k
  rw [batchesPrice, le_div_iff₀' two_pos, ← mul_div_assoc]
  refine k.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  nlinarith

theorem squaresSum : SquaresSum := by
  intro E _ Y S P X B α RB A β a b c n B₀ h few sums
  generalize (∅ : Finset E.Name) = s at few sums ⊢
  induction A generalizing s with
  | ret _ =>
    refine sum_batches s (l := fun x => ((X.parse x).map fun y => (a y.prog + b y.prog + c y.prog : ℝ)).getD 0) (fun x => ?_) few
      (le_of_eq_of_le (sum_congr rfl fun x _ => by rcases e : X.parse x with _ | y <;> simp [e]) sums)
    rcases e : X.parse x with _ | y
    · simp only [Option.map_none, Option.getD_none, mul_zero]; positivity
    · exact (h x y e).trans (namePrice_le le_rfl)
  | draw p k ih => exact fun x => ih x s (few x) (sums x)
  | ask x k ih => exact fun r => ih r _ (few r) (sums r)

theorem over_batches (s n : ℕ) {x y : ℝ} (hn : s * n ≤ 10 * 2 ^ 64 + s) (hs : 0 < s) (hx : 0 ≤ x) (k : (10 * 2 ^ 64 / s + 1) * x < y) :
    n * x < y := by
  have p : (0 : ℝ) < s := by exact_mod_cast hs
  have x : (n : ℝ) ≤ 10 * 2 ^ 64 / s + 1 := by
    rw [div_add_one p.ne', le_div_iff₀' p]
    exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right x hx).trans_lt k

set_option exponentiation.threshold 500 in
theorem seedFigures : SeedFigures := by
  refine ⟨fun x hx => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl | rfl | rfl <;> norm_num [namePrice, capQ]
  · rcases hx with rfl | rfl | rfl <;> exact over_batches _ n hn (by norm_num) (by positivity) (by norm_num)
  · rcases hx with rfl | rfl <;> exact over_batches _ n hn (by norm_num) (by norm_num [namePrice, capQ]) (by norm_num [namePrice, capQ])

set_option exponentiation.threshold 500 in
theorem sizeFigures : SizeFigures := by
  refine ⟨fun x hx n hn => ?_, fun n hn => over_batches 91 n hn (by norm_num) (by norm_num [namePrice, capQ]) (by norm_num [namePrice, capQ])⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact over_batches _ n hn (by norm_num) (by positivity) (by norm_num)

set_option exponentiation.threshold 600 in
theorem sizeAtSize : SizeAtSize := by
  intro E _ Y S P ok T X M C z h hC I L N β γ sp K p m o V V' pos c two hb hl c₁ c₂ c₃ c₄ hE hK hD
  obtain ⟨fresh, dealt⟩ := wholeSize E Y S P ok T X M C z h hC I L N β γ sp K p m o _ V V' hb hl
  have k : (1 + 2 ^ 24) * K.calls E + 2 ^ 24 * Fintype.card E.Sets * m + K.salts + p ≤ 2 ^ 184 :=
    calc _ ≤ (1 + 2 ^ 24) * 2 ^ 128 + 2 ^ 24 * 2 ^ 31 * 2 ^ 128 + 2 ^ 128 + 2 ^ 128 := by gcongr <;> omega
      _ ≤ _ := by norm_num
  generalize (1 + 2 ^ 24) * K.calls E + 2 ^ 24 * Fintype.card E.Sets * m + K.salts + p = q₀ at fresh dealt k
  have k' : (#C : ℝ) * (V + V' + 2 * q₀ ^ 2 / Fintype.card E.Dg) ≤ 2 * (V + V') + 1 / 2 ^ 140 := by
    have x : (q₀ : ℝ) ≤ 2 ^ 184 := by exact_mod_cast k
    have y : (#C : ℝ) ≤ 2 := by exact_mod_cast two
    rw [hE]
    refine le_trans (b := 2 * (V + V' + 2 * (2 ^ 184) ^ 2 / ((2 ^ 512 : ℕ) : ℝ))) (by gcongr) ?_
    rw [mul_add]
    exact add_le_add le_rfl (by norm_num)
  refine ⟨fun W D A hn hN hf hF hc hb hq => ?_, fun D A hF hc hb hd hq => ?_⟩
  · have a := fresh W D A (2 ^ 128) (2 ^ 128) hc hb
      (hq.of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> first | rfl | cases h))
      (hq.of_le (by rintro (((_ | _) | _) | _) h <;> first | rfl | cases h))
    have b := Setup.atSize P W (unhedged D ((above T X I L.fn A).via (reorder D))) (2 ^ 128) hK hD hn hN hf le_rfl
    have n : (Fintype.card P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
    have e : ((2 : ℝ) ^ 128 + Fintype.card P.Id) * Fintype.card P.Id / 2 ^ 512 ≤ (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 := by gcongr
    have f : (1 : ℝ) / 2 ^ 125 + (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 + (1 / 2 ^ 120 + 1 / 2 ^ 128) + 1 / 2 ^ 140 ≤ 1 / 2 ^ 119 := by norm_num
    dsimp only at a ⊢
    rw [hF, Nat.cast_pow 2 512, Nat.cast_pow 2 128, Nat.cast_ofNat] at a
    linarith
  · have a := dealt D A _ _ hc hb hd hq
    have f : (2 : ℝ) ^ 64 * (2 ^ 128 + 2 ^ 64) / 2 ^ 512 + (2 ^ 64) ^ 2 / 2 ^ 512 + (1 / 2 ^ 120 + 1 / 2 ^ 128) + 1 / 2 ^ 140 ≤ 1 / 2 ^ 119 := by
      norm_num
    dsimp only at a ⊢
    rw [dealtCost, hF, hD, Nat.cast_pow 2 512, Nat.cast_pow 2 128, Nat.cast_pow 2 64, Nat.cast_ofNat] at a
    generalize dealtTerms D _ _ = t at a ⊢
    linarith

end SeedEngine.Specified.Proof
