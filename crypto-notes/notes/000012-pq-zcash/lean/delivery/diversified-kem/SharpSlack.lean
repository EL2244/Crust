/- Non-vacuity at slack 2^12, and a control: at slack 4092 the decoder fails. -/
import Loops
set_option linter.deprecated false
namespace DiversifiedKem

def four (a b c d : ℤ) (i : ℕ) : ℤ :=
  if i = 0 then a else if i = 1 then b else if i = 128 then c else if i = 129 then d else 0
theorem four_small (a b c d : ℤ) : Small4 256 (|a| + |b| + |c| + |d|) (four a b c d) := by
  have v : ∀ i, (i = 0 ∧ |four a b c d i| = |a|) ∨ (i = 1 ∧ |four a b c d i| = |b|) ∨
      (i = 128 ∧ |four a b c d i| = |c|) ∨ (i = 129 ∧ |four a b c d i| = |d|) ∨
      |four a b c d i| = 0 := fun i => by
    unfold four; split_ifs <;> simp_all
  intro i j k l _ _ _ _ _ _ _ _ _ _
  have := v i; have := v j; have := v k; have := v l
  have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c; have := abs_nonneg d
  omega

/-- a seed with bits of both kinds -/
def mu1 (j : ℕ) : Bool := decide (j % 3 = 0 ∧ j < 247)
/-- noise on the boundary: one coefficient is -2^31 (a full flip), the four sum to q - 2^12 -/
def N1 : ℕ → ℤ := four (-2 ^ 31) (2 ^ 30 + 5000) (-(2 ^ 29)) (2 ^ 29 - 9096)
theorem N1_good : Small4 256 (2 ^ 32 - 2 ^ 12) N1 := four_small _ _ _ _
theorem N1_tight : |N1 0| + |N1 1| + |N1 128| + |N1 129| = 2 ^ 32 - 2 ^ 12 := by decide
theorem instance_decodes :
    (dec 6 (fun i => inp (cen (2 ^ 31 * bit (C mu1 6 i) + N1 i)))).1 = mu1 :=
  good_decodes _ (by norm_num) mu1 (fun j h => by unfold mu1; simp; omega) N1 N1_good
/-- the value z = -2^31 occurs in it, and two inputs have the wrong sign -/
theorem instance_wraps : (∃ i, i < 256 ∧ cen (2 ^ 31 * bit (C mu1 6 i) + N1 i) = -2 ^ 31) ∧
    (∀ i, i < 2 → sg (C mu1 6 i) (inp (cen (2 ^ 31 * bit (C mu1 6 i) + N1 i))) < 0) := by
  decide +kernel

/-- control: the four largest sizes sum to q - 4092, the seed is 0 and bit 120 decodes to 1 -/
def N2 : ℕ → ℤ := four (2 ^ 30 - 2047) (2 ^ 30 + 1) (2 ^ 30 - 1023) (2 ^ 30 - 1023)
theorem N2_small : Small4 256 (2 ^ 32 - 4092) N2 := four_small _ _ _ _
theorem xr_false : ∀ n, xr (fun _ => false) n = false
  | 0 => rfl
  | n + 1 => by simp only [xr, xr_false n]; rfl
theorem C_zero : ∀ k i, C (fun _ => false) k i = false
  | 0, _ => rfl
  | k + 1, i => by simp [C, step, gEnc, xr_false, C_zero k]
/-- its inputs: y_0 = 1 and y_1 = -1 tie in the last step, and the least index is the wrong one -/
def L2 (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i = 1 then -1 else if i = 128 then 0 else if i = 129 then 0 else 2 ^ 20
theorem L2_eq : (fun i => inp (cen (2 ^ 31 * bit (C (fun _ => false) 6 i) + N2 i))) = L2 := by
  funext i; rw [C_zero]; unfold N2 four L2; split_ifs <;> decide +kernel
theorem dec_bits (k : ℕ) (L : ℕ → ℤ) (j : ℕ) : (dec (k + 1) L).1 j =
    if pos k ≤ j ∧ j < pos k + len k - 1 then gDec (len k) L (dec k (down (len k) L)).2 (j - pos k)
    else (dec k (down (len k) L)).1 j := rfl
theorem control_bit :
    (dec 6 (fun i => inp (cen (2 ^ 31 * bit (C (fun _ => false) 6 i) + N2 i)))).1 120 = true := by
  have l5 : len 5 = 128 := by decide
  have p5 : 120 - pos 5 = 0 := by decide
  have v : ∀ i, i < 128 → 0 ≤ down 128 L2 i ∧ (i = 0 ∨ i = 1 ∨ 0 < down 128 L2 i) := by
    decide +kernel
  have hw := (dec_correct (fun _ => false) 5 (down 128 L2) (by
    rw [l5]; intro a b c d ha hb hc hd _ _ _ _ _ _
    have := v a ha; have := v b hb; have := v c hc; have := v d hd
    simp only [C_zero, sg, Bool.false_eq_true, if_false]; omega)).2
  rw [L2_eq, dec_bits 5, if_pos (by decide), p5, l5]
  simp only [C_zero, l5] at hw
  generalize (dec 5 (down 128 L2)).2 = w at hw
  have hy0 : ∀ i, i < 128 → L2 (128 + i) + sg false (L2 i) =
      if i = 0 then 1 else if i = 1 then -1 else 2 ^ 21 := by decide +kernel
  have hy : ∀ i, i < 128 → L2 (128 + i) + sg (w i) (L2 i) =
      if i = 0 then 1 else if i = 1 then -1 else 2 ^ 21 := fun i hi => by rw [hw i hi, hy0 i hi]
  unfold gDec
  generalize hY : (fun i => L2 (128 + i) + sg (w i) (L2 i)) = y
  have hy' : ∀ i, i < 128 → y i = if i = 0 then 1 else if i = 1 then -1 else 2 ^ 21 := by
    subst hY; exact hy
  have hpar : xr (fun i => decide (y i < 0)) 128 = true := by
    rw [xr_one (g := fun _ => false) (m := 1) (by simp [hy' 1]) 128 (by omega) (fun i hi e => by
      rw [hy' i hi]; split_ifs <;> simp), xr_false]; rfl
  have harg : 0 = argmin y (128 - 1) := by
    obtain ⟨a, -, c⟩ := argmin_spec y (128 - 1)
    by_contra e
    have := c 0 (by omega)
    rw [hy' 0 (by omega), if_pos rfl, hy' _ (by omega)] at this
    revert this; split_ifs <;> decide
  subst hY
  exact (if_pos ⟨hpar, harg⟩).trans (by rw [hy' 0 (by omega)]; rfl)
/-- the slack 4093 of good_decodes cannot be lowered -/
theorem slack_sharp : ¬ ∀ (mu : ℕ → Bool), (∀ j, 247 ≤ j → mu j = false) → ∀ N : ℕ → ℤ,
    Small4 256 (2 ^ 32 - 4092) N →
    (dec 6 (fun i => inp (cen (2 ^ 31 * bit (C mu 6 i) + N i)))).1 = mu := fun h => by
  have := control_bit
  rw [h _ (fun _ _ => rfl) N2 N2_small] at this
  exact Bool.false_ne_true this

#print axioms instance_decodes
#print axioms instance_wraps
#print axioms slack_sharp
end DiversifiedKem
