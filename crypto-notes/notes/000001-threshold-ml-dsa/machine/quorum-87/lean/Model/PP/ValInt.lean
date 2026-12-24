import Model.Lighter.Rows87p
/-! The mixing matrix by units, and the entries without the division. -/
namespace E2E.PP.Val
open Sig Sig.Had
theorem pop_add (n : Nat) : ∀ k x, popcount (n + k) x = popcount k x + popcount n (x / 2 ^ k)
  | 0, x => by simp [popcount]
  | k + 1, x => by
    rw [← Nat.add_assoc, popcount, popcount, pop_add n k, Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.add_assoc]
theorem pop_mod : ∀ k x, popcount k (x % 2 ^ k) = popcount k x
  | 0, _ => rfl
  | k + 1, x => by
    rw [popcount, popcount, Nat.pow_succ', Nat.mod_mul_right_div_self, pop_mod k, Nat.mod_mul_right_mod]
theorem sgnN_split {a b l l' : Nat} (h : l < 256) (h' : l' < 256) :
    sgnN 16 ((256 * a + l) &&& (256 * b + l')) = sgnN 16 ((256 * a) &&& (256 * b)) * H256 l l' := by
  have e : ∀ a b l l', l < 256 → l' < 256 →
      popcount 16 ((256 * a + l) &&& (256 * b + l')) = popcount 8 (l &&& l') + popcount 8 (a &&& b) := fun a b l l' h h' => by
    rw [show 16 = 8 + 8 from rfl, pop_add, ← pop_mod 8 (_ &&& _), Nat.and_mod_two_pow, Nat.and_div_two_pow,
      show (256 * a + l) % 2 ^ 8 = l by omega, show (256 * b + l') % 2 ^ 8 = l' by omega,
      show (256 * a + l) / 2 ^ 8 = a by omega, show (256 * b + l') / 2 ^ 8 = b by omega]
  have z := e a b 0 0 (by omega) (by omega)
  rw [Nat.add_zero, Nat.add_zero, show popcount 8 (0 &&& 0) = 0 by decide] at z
  rw [H256, ← sgn_eq]
  unfold Had.sgn sgnN
  rw [e a b l l' h h', z]
  split <;> split <;> split <;> omega
theorem mix_split (p : Lighter.Part) (hp : p.lw = 11 ∨ p.lw = 16) (u u' : Nat) {l l' : Nat} (h : l < 256) (h' : l' < 256) :
    p.mix (256 * u + l) (256 * u' + l') = p.mix (256 * u) (256 * u') * H256 l l' := by
  unfold Lighter.Part.mix
  rcases hp with e | e <;> rw [e]
  · rw [show (256 * u + l) / 2 ^ 11 = 256 * u / 2 ^ 11 by omega, show (256 * u' + l') / 2 ^ 11 = 256 * u' / 2 ^ 11 by omega,
      show (256 * u + l) % 2 ^ 11 = 256 * (u % 8) + l by omega, show (256 * u' + l') % 2 ^ 11 = 256 * (u' % 8) + l' by omega,
      show 256 * u % 2 ^ 11 = 256 * (u % 8) by omega, show 256 * u' % 2 ^ 11 = 256 * (u' % 8) by omega, sgnN_split h h', Int.mul_assoc]
  · rw [show (256 * u + l) / 2 ^ 16 = 256 * u / 2 ^ 16 by omega, show (256 * u' + l') / 2 ^ 16 = 256 * u' / 2 ^ 16 by omega,
      show (256 * u + l) % 2 ^ 16 = 256 * (u % 256) + l by omega, show (256 * u' + l') % 2 ^ 16 = 256 * (u' % 256) + l' by omega,
      show 256 * u % 2 ^ 16 = 256 * (u % 256) by omega, show 256 * u' % 2 ^ 16 = 256 * (u' % 256) by omega, sgnN_split h h', Int.mul_assoc]

/-- Four equal rows r, n first signs, the divisor 4, and the parities that make the division exact. -/
structure Even4 (p : Lighter.Part) (n : Nat) : Prop where
  len : p.a.length = n
  rl : p.rows.length = 4
  rows : ∀ e, e < 4 → p.rows.getD e [] = p.rows.getD 0 []
  den : p.den = 4
  a : ∀ s : Nat → Int, (∀ i, s i % 2 = 1) → sumTo n (fun i => p.a.getD i 0 * s i) % 4 = 0
  r : ∀ s : Nat → Int, (∀ i, s i % 2 = 1) → sumTo n (fun i => (p.rows.getD 0 []).getD i 0 * s i) % 2 = 0
theorem even1 : Even4 Lighter.row87p.p1 4 := ⟨rfl, rfl, by decide, rfl, fun s h => by
    have := h 0; have := h 1; have := h 2; have := h 3
    simp [sumTo, Lighter.row87p]; omega, fun s h => by
    have := h 0; have := h 1; have := h 2; have := h 3
    simp [sumTo, Lighter.row87p]; omega⟩
theorem even2 : Even4 Lighter.row87p.p2 9 := ⟨rfl, rfl, by decide, rfl, fun s h => by
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7; have := h 8
    simp [sumTo, Lighter.row87p]; omega, fun s h => by
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7; have := h 8
    simp [sumTo, Lighter.row87p]; omega⟩
theorem entry_four {p : Lighter.Part} {n : Nat} (h : Even4 p n) (b : Nat → Bool) :
    4 * p.entry b = sumTo n (fun i => p.a.getD i 0 * E2E.sgn (b i)) +
      sumTo n (fun i => (p.rows.getD 0 []).getD i 0 * E2E.sgn (b i)) * sumTo 4 fun e => E2E.sgn (b (n + e)) := by
  have o : ∀ i, E2E.sgn (b i) % 2 = 1 := fun i => by unfold E2E.sgn; split <;> decide
  have ring : ∀ s a r C : Int, s * (a + r * C) = a * s + r * s * C := fun _ _ _ _ => by grind
  have ha := h.a _ o
  have hr := h.r _ o
  have hc : sumTo 4 (fun e => E2E.sgn (b (n + e))) % 2 = 0 := by
    have := o (n + 0); have := o (n + 1); have := o (n + 2); have := o (n + 3)
    simp only [sumTo]; omega
  unfold Lighter.Part.entry
  rw [h.len, h.rl, h.den, ← sumTo_mul_right, ← sumTo_add, sumTo_congr (g := fun i => p.a.getD i 0 * E2E.sgn (b i) +
    (p.rows.getD 0 []).getD i 0 * E2E.sgn (b i) * sumTo 4 fun e => E2E.sgn (b (n + e))) fun i _ => by
      rw [sumTo_congr fun e he => by rw [h.rows e he], sumTo_mul_left]; exact ring _ _ _ _]
  rw [sumTo_add, sumTo_mul_right]
  generalize sumTo n (fun i => p.a.getD i 0 * E2E.sgn (b i)) = A at *
  generalize sumTo n (fun i => (p.rows.getD 0 []).getD i 0 * E2E.sgn (b i)) = B at *
  generalize sumTo 4 (fun e => E2E.sgn (b (n + e))) = C at *
  obtain ⟨x, rfl⟩ := Int.dvd_of_emod_eq_zero hr
  obtain ⟨y, rfl⟩ := Int.dvd_of_emod_eq_zero hc
  rw [show 2 * x * (2 * y) = 4 * (x * y) by grind]
  generalize x * y = z
  show 4 * ((A + 4 * z) / 4) = _
  omega
end E2E.PP.Val
