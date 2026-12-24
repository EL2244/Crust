import Nunatak.Statement.Adder
/-! # The adder is correct

Bits of a sum: the bit at place `i` of `x + y` is the sum of the two bits and of the carry into place `i`. The evaluators'
shares of the carry into each place add up to the carry of `a + r`, place by place, so the bits that they output are those
of `a + r = I_A + I_B + I_C + 1`. -/
noncomputable section
namespace Nunatak.Adder
open Classical Common Finset

/-- The carry into place `i` of `x + y`, as a number: 0 or 1. -/
def carryNat (x y i : ℕ) : ℕ := (x % 2 ^ i + y % 2 ^ i) / 2 ^ i

theorem carryNat_le (x y i : ℕ) : carryNat x y i ≤ 1 := by
  unfold carryNat
  have h1 := Nat.mod_lt x (Nat.two_pow_pos i)
  have h2 := Nat.mod_lt y (Nat.two_pow_pos i)
  have h3 : x % 2 ^ i + y % 2 ^ i < 2 ^ i * 2 := by omega
  have := Nat.div_lt_of_lt_mul h3
  omega

theorem add_div_pow (x y i : ℕ) : (x + y) / 2 ^ i = x / 2 ^ i + y / 2 ^ i + carryNat x y i := by
  unfold carryNat
  have hx := Nat.div_add_mod x (2 ^ i)
  have hy := Nat.div_add_mod y (2 ^ i)
  have hp := Nat.two_pow_pos i
  have e : x + y = (x % 2 ^ i + y % 2 ^ i) + 2 ^ i * (x / 2 ^ i + y / 2 ^ i) := by
    conv_lhs => rw [← hx, ← hy]
    ring
  rw [e, Nat.add_mul_div_left _ _ hp]
  ring

theorem carryNat_succ (x y i : ℕ) :
    carryNat x y (i + 1) = (x / 2 ^ i % 2 + y / 2 ^ i % 2 + carryNat x y i) / 2 := by
  unfold carryNat
  have hp := Nat.two_pow_pos i
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, pow_succ, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [show x % 2 ^ i + 2 ^ i * (x / 2 ^ i % 2) + (y % 2 ^ i + 2 ^ i * (y / 2 ^ i % 2)) =
      (x % 2 ^ i + y % 2 ^ i) + 2 ^ i * (x / 2 ^ i % 2 + y / 2 ^ i % 2) by ring, Nat.add_mul_div_left _ _ hp]
  ring

theorem bit_eq_mod (x i : ℕ) : bit x i = ((x / 2 ^ i % 2 : ℕ) : Bit) := by
  unfold bit; rw [ZMod.natCast_mod]

theorem maj_cast (a b c : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    maj a b c = (((a + b + c) / 2 : ℕ) : Bit) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

theorem carries_eq (x y i : ℕ) : carries (bit x) (bit y) i = (carryNat x y i : Bit) := by
  induction i with
  | zero => simp [carries, carryNat, Nat.mod_one]
  | succ i ih =>
    have hc := carryNat_le x y i
    rw [carries, ih, bit_eq_mod, bit_eq_mod, carryNat_succ,
      maj_cast _ _ _ (Nat.mod_lt _ two_pos) (Nat.mod_lt _ two_pos) (by omega)]

/-- The bit at place `i` of a sum is the sum of the two bits and of the carry into place `i`. -/
theorem bit_add (x y i : ℕ) : bit (x + y) i = bit x i + bit y i + carries (bit x) (bit y) i := by
  rw [carries_eq]; unfold bit; rw [add_div_pow]; push_cast; ring

theorem aBits_eq (iA iB : ℕ) : aBits iA iB = bit (iA + iB) := by
  funext i; rw [aBits, bit_add]

theorem two_eq_zero (x : Bit) : x + x = 0 := by revert x; decide

section Shares
variable (S : Shape) (r : ℕ → Bit) (L₁ L₂ : Local S.n)

theorem shares_low {p : ℕ} (hp : p ≤ S.w) : shares S r L₁ L₂ p = (L₁.firstDigit r S.w, L₂.firstDigit r S.w) := by
  cases p with
  | zero => rfl
  | succ p => simp only [shares, if_pos hp]

theorem shares_step {p : ℕ} (hwp : S.w ≤ p) (hpb : p < S.b) : shares S r L₁ L₂ (p + 1) =
    (L₁.step r p ((shares S r L₁ L₂ p).1 + maskAt L₁.half p + ((shares S r L₁ L₂ p).2 + maskAt L₂.half p)),
     L₂.step r p ((shares S r L₁ L₂ p).1 + maskAt L₁.half p + ((shares S r L₁ L₂ p).2 + maskAt L₂.half p))) := by
  simp only [shares, if_neg (show ¬ p + 1 ≤ S.w by omega), if_pos hpb]

theorem shares_top {p : ℕ} (hwp : S.w ≤ p) (hbp : S.b ≤ p) : shares S r L₁ L₂ (p + 1) =
    (L₁.topCarry r p (L₁.top r p (shares S r L₁ L₂ p).1 + L₂.top r p (shares S r L₁ L₂ p).2) (shares S r L₁ L₂ p).1,
     L₂.topCarry r p (L₁.top r p (shares S r L₁ L₂ p).1 + L₂.top r p (shares S r L₁ L₂ p).2) (shares S r L₁ L₂ p).2) := by
  simp only [shares, if_neg (show ¬ p + 1 ≤ S.w by omega), if_neg (show ¬ p < S.b by omega)]

theorem first2_id (a0 a1 r0 r1 : Bit) :
    r1 * a1 + r0 * r1 * a0 + r0 * (a0 * a1) = maj a1 r1 (maj a0 r0 0) := by
  revert a0 a1 r0 r1; decide

theorem first3_id (a0 a1 a2 r0 r1 r2 : Bit) :
    r0 * r1 * r2 * a0 + r1 * r2 * a1 + r2 * a2 + r0 * r2 * (a0 * a1) + r0 * r1 * (a0 * a2) + r1 * (a1 * a2) +
      r0 * (a0 * a1 * a2) = maj a2 r2 (maj a1 r1 (maj a0 r0 0)) := by
  revert a0 a1 a2 r0 r1 r2; decide

theorem step_id (a r C M : Bit) : (r + (C + M)) * a + r * M + M * a + r * (C + M) * 1 = maj a r C := by
  revert a r C M; decide

theorem top_id (a r C : Bit) : (a + r + C + r) * r * 1 + (1 + (a + r + C) + r) * C = maj a r C := by
  revert a r C; decide

/-- The shares of the carry into each place from `w` to `n` add up to the carry of `a + r`, if the two evaluators' values
add up to the dealer's: the shares of `a`, the halves of the masks and of the dealt products, and the constant 1. -/
theorem shares_sum (a m : ℕ → Bit) (hw : S.w = 2 ∨ S.w = 3)
    (ha : ∀ i < S.n, L₁.a i + L₂.a i = a i)
    (hm : ∀ p, S.w ≤ p → p < S.b → maskAt L₁.half p + maskAt L₂.half p = m p)
    (hd : ∀ p, S.w ≤ p → p < S.b → prodAt L₁.half p + prodAt L₂.half p = m p * a p)
    (hf : ∀ j : Fin 4, j.val < firstCount S.w → L₁.half (.first j) + L₂.half (.first j) = firstProducts a j)
    (h1 : L₁.one + L₂.one = 1) :
    ∀ p, S.w ≤ p → p ≤ S.n → (shares S r L₁ L₂ p).1 + (shares S r L₁ L₂ p).2 = carries a r p := by
  intro p hwp
  induction p, hwp using Nat.le_induction with
  | base =>
    intro _
    rw [shares_low S r L₁ L₂ le_rfl]
    dsimp only
    rcases hw with h | h
    · have e : L₁.firstDigit r S.w + L₂.firstDigit r S.w = r 1 * (L₁.a 1 + L₂.a 1) +
          r 0 * r 1 * (L₁.a 0 + L₂.a 0) + r 0 * (L₁.half (.first 0) + L₂.half (.first 0)) := by
        simp only [Local.firstDigit, if_pos h]; ring
      rw [e, ha 1 (by omega), ha 0 (by omega), hf 0 (by rw [h]; decide), h]
      exact first2_id _ _ _ _
    · have e : L₁.firstDigit r S.w + L₂.firstDigit r S.w = r 0 * r 1 * r 2 * (L₁.a 0 + L₂.a 0) +
          r 1 * r 2 * (L₁.a 1 + L₂.a 1) + r 2 * (L₁.a 2 + L₂.a 2) +
          r 0 * r 2 * (L₁.half (.first 0) + L₂.half (.first 0)) + r 0 * r 1 * (L₁.half (.first 1) + L₂.half (.first 1)) +
          r 1 * (L₁.half (.first 2) + L₂.half (.first 2)) + r 0 * (L₁.half (.first 3) + L₂.half (.first 3)) := by
        simp only [Local.firstDigit, if_neg (show S.w ≠ 2 by omega)]; ring
      have hc : ∀ j : Fin 4, j.val < firstCount S.w := fun j => by rw [h]; unfold firstCount; omega
      rw [e, ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), hf 0 (hc 0), hf 1 (hc 1), hf 2 (hc 2), hf 3 (hc 3), h]
      exact first3_id _ _ _ _ _ _
  | succ p hwp ih =>
    intro hpn
    have ih := ih (by omega)
    by_cases hpb : p < S.b
    · rw [shares_step S r L₁ L₂ hwp hpb]
      dsimp only
      have e : ∀ E : Bit, L₁.step r p E + L₂.step r p E = (r p + E) * (L₁.a p + L₂.a p) +
          r p * (maskAt L₁.half p + maskAt L₂.half p) + (prodAt L₁.half p + prodAt L₂.half p) + r p * E * (L₁.one + L₂.one) := by
        intro E; simp only [Local.step]; ring
      have eE : (shares S r L₁ L₂ p).1 + maskAt L₁.half p + ((shares S r L₁ L₂ p).2 + maskAt L₂.half p) =
          carries a r p + m p := by
        rw [← ih, ← hm p hwp hpb]; ring
      rw [e, eE, ha p (by omega), hm p hwp hpb, hd p hwp hpb, h1, carries]
      exact step_id _ _ _ _
    · rw [shares_top S r L₁ L₂ hwp (by omega)]
      dsimp only
      have es : L₁.top r p (shares S r L₁ L₂ p).1 + L₂.top r p (shares S r L₁ L₂ p).2 = a p + r p + carries a r p := by
        simp only [Local.top]
        rw [← ha p (by omega), ← ih]
        linear_combination (r p) * h1
      have e : ∀ s : Bit, L₁.topCarry r p s (shares S r L₁ L₂ p).1 + L₂.topCarry r p s (shares S r L₁ L₂ p).2 =
          (s + r p) * r p * (L₁.one + L₂.one) + (1 + s + r p) * ((shares S r L₁ L₂ p).1 + (shares S r L₁ L₂ p).2) := by
        intro s; simp only [Local.topCarry]; ring
      rw [e, es, h1, ih, carries]
      exact top_id _ _ _

/-- At a top place the two bits exchanged add up to the sum bit `a_p + r_p + c_p`. -/
theorem top_sum (a : ℕ → Bit) (p : ℕ) (ha : L₁.a p + L₂.a p = a p) (h1 : L₁.one + L₂.one = 1) (c₁ c₂ : Bit) :
    L₁.top r p c₁ + L₂.top r p c₂ = a p + r p + (c₁ + c₂) := by
  simp only [Local.top]; rw [← ha]; linear_combination (r p) * h1
end Shares

section Run
variable (S : Shape) (iA iB iC : ℕ) (sA sB : Seed S.n)

/-- The dealer's message to the second evaluator in `run`. -/
def toE₂Of : Slot S.n → Bit := fun l =>
  if Dealt S l then dealtValue (aBits iA iB) (carries (bit iA) (bit iB)) (fun i => maskAt sA i + maskAt sB i) l + sA l
  else 0
/-- The first evaluator's values in `run`. -/
def L₁Of : Local S.n := ⟨bit iA, sA, 1⟩
/-- The second evaluator's values in `run`. -/
def L₂Of : Local S.n := ⟨bit iB, fun l => match l with | .mask i => sB (.mask i) | l => toE₂Of S iA iB sA sB l, 0⟩

theorem toE₂Of_dealt {l : Slot S.n} (h : Dealt S l) : toE₂Of S iA iB sA sB l =
    dealtValue (aBits iA iB) (carries (bit iA) (bit iB)) (fun i => maskAt sA i + maskAt sB i) l + sA l := by
  simp only [toE₂Of, if_pos h]

theorem run_dealer : (run S iA iB iC sA sB).dealer = toE₂Of S iA iB sA sB := rfl
theorem run_fromE₁ (p : Fin S.n) : (run S iA iB iC sA sB).fromE₁ p =
    (L₁Of S iA sA).sends (bit (iC + 1)) S p (shares S (bit (iC + 1)) (L₁Of S iA sA) (L₂Of S iA iB sA sB) p).1 := rfl
theorem run_fromE₂ (p : Fin S.n) : (run S iA iB iC sA sB).fromE₂ p =
    (L₂Of S iA iB sA sB).sends (bit (iC + 1)) S p (shares S (bit (iC + 1)) (L₁Of S iA sA) (L₂Of S iA iB sA sB) p).2 := rfl

theorem maskAt_L₂ (p : ℕ) : maskAt (L₂Of S iA iB sA sB).half p = maskAt sB p := by
  unfold maskAt; split <;> rfl

theorem ha_run (i : ℕ) (hi : i < S.n) : (L₁Of S iA sA).a i + (L₂Of S iA iB sA sB).a i = bit (iA + iB) i := by
  simp only [Local.a, L₁Of, L₂Of, carryAt]
  by_cases h : 0 < i
  · rw [dif_pos ⟨h, hi⟩, dif_pos ⟨h, hi⟩]
    rw [toE₂Of_dealt S iA iB sA sB (show Dealt S (.carry ⟨i, hi⟩) from h)]
    simp only [dealtValue, bit_add]
    linear_combination two_eq_zero (sA (.carry ⟨i, hi⟩))
  · have h0 : i = 0 := by omega
    subst h0
    rw [dif_neg (by omega), dif_neg (by omega), bit_add]
    simp [carries]

theorem hm_run (p : ℕ) : maskAt (L₁Of S iA sA).half p + maskAt (L₂Of S iA iB sA sB).half p = maskAt sA p + maskAt sB p := by
  rw [maskAt_L₂]; rfl

theorem hd_run (p : ℕ) (hwp : S.w ≤ p) (hpb : p < S.b) (hbn : S.b ≤ S.n) :
    prodAt (L₁Of S iA sA).half p + prodAt (L₂Of S iA iB sA sB).half p = (maskAt sA p + maskAt sB p) * bit (iA + iB) p := by
  simp only [prodAt, L₁Of, L₂Of, dif_pos (show p < S.n by omega)]
  rw [toE₂Of_dealt S iA iB sA sB (show Dealt S (.prod ⟨p, by omega⟩) from ⟨hwp, hpb⟩)]
  simp only [dealtValue, aBits_eq]
  linear_combination two_eq_zero (sA (.prod ⟨p, by omega⟩))

theorem hf_run (j : Fin 4) (hj : j.val < firstCount S.w) :
    (L₁Of S iA sA).half (.first j) + (L₂Of S iA iB sA sB).half (.first j) = firstProducts (bit (iA + iB)) j := by
  simp only [L₁Of, L₂Of]
  rw [toE₂Of_dealt S iA iB sA sB (show Dealt S (.first j) from hj)]
  simp only [dealtValue, aBits_eq]
  linear_combination two_eq_zero (sA (.first j))

/-- In every run the shares of the carry into each place from `w` to `n` add up to the carry of `(I_A + I_B) + (I_C + 1)`. -/
theorem run_shares (hS : S.Ok) (p : ℕ) (hwp : S.w ≤ p) (hpn : p ≤ S.n) :
    (shares S (bit (iC + 1)) (L₁Of S iA sA) (L₂Of S iA iB sA sB) p).1 +
      (shares S (bit (iC + 1)) (L₁Of S iA sA) (L₂Of S iA iB sA sB) p).2 = carries (bit (iA + iB)) (bit (iC + 1)) p :=
  shares_sum S _ _ _ _ (fun p => maskAt sA p + maskAt sB p) hS.1 (ha_run S iA iB sA sB) (fun p _ _ => hm_run S iA iB sA sB p)
    (fun p h1 h2 => hd_run S iA iB sA sB p h1 h2 hS.2.2) (hf_run S iA iB sA sB) (by simp [L₁Of, L₂Of]) p hwp hpn

theorem out_run (hS : S.Ok) (p : Fin S.n) (hbp : S.b ≤ p.val) :
    (run S iA iB iC sA sB).out p = bit (iA + iB + iC + 1) p := by
  rw [Run.out, run_fromE₁, run_fromE₂]
  simp only [Local.sends, if_neg (show ¬ (S.w ≤ p.val ∧ p.val < S.b) by omega), if_pos hbp]
  rw [top_sum _ _ _ _ (bit (iA + iB)) p (ha_run S iA iB sA sB p p.2) (by simp [L₁Of, L₂Of]),
    run_shares S iA iB iC sA sB hS p (by have := hS.2.1; omega) p.2.le,
    show iA + iB + iC + 1 = (iA + iB) + (iC + 1) by ring, bit_add (iA + iB) (iC + 1)]
end Run

theorem correct : Correct := fun S iA iB iC sA sB hS p hbp => out_run S iA iB iC sA sB hS p hbp
