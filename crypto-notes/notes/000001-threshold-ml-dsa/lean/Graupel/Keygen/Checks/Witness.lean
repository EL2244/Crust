import Graupel.Keygen.Checks.Main
/-! # The checks after the MPC: witnesses and controls

The layout of the real table meets the premises, and an upload with short errors passes all tests on all coins. Each of
four weaker sets of tests lets a false upload pass with chance 1. Nothing here shows that an honest upload at real sizes
passes the tests on lengths. -/
noncomputable section
namespace Graupel.Keygen.Checks
open Classical Common Common.Projection Finset Polynomial
open scoped ENNReal

/-- The 55 groups of the table, as level, number of special primes and squared bound: 51 long groups, three seed groups
and the test on the rounding of Γ. -/
def kinds : List (ℕ × ℕ × ℕ) :=
  ([(6, 29, 5), (6, 6, 2), (6, 29, 5), (6, 29, 5), (3, 9, 4), (7, 29, 5), (2, 18, 5), (3, 27, 5), (5, 8, 0), (1, 6, 0),
    (1, 6, 0), (5, 6, 2)].flatMap fun k => List.replicate k.1 (k.2.1, k.2.2, 42193 ^ 2)) ++
  List.replicate 3 (29, 0, 2665511 ^ 2) ++ [(3, 0, 2 ^ 75)]
/-- The layout of the real table. Group b takes the masks 512 b to 512 b + 511, and the last group takes two limbs. -/
def table : Layout where
  G := 55
  X := 222784
  holds b := univ.filter fun l => l.val < (kinds.getD b 0).1 ∨ 29 ≤ l.val ∧ l.val < 29 + (kinds.getD b 0).2.1
  boundSq b := (kinds.getD b 0).2.2
  pick b r i := if i.val = 512 * b + r then 1 else if b.val = 54 ∧ i.val = 512 * 55 + r then 2 ^ 16 else 0
  key := ⟨fun j => ⟨122880 + j, by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
theorem table_fits : table.Fits := by
  have h : ∀ b : Fin 55, 0 < (kinds.getD b 0).2.2 ∧ 16 * (kinds.getD b 0).2.2 ≤ (∏ l ∈ univ.filter fun l : Fin 34 =>
      l.val < (kinds.getD b 0).1 ∨ 29 ≤ l.val ∧ l.val < 29 + (kinds.getD b 0).2.1, prime l) ^ 2 := by decide +kernel
  exact h

/-- An upload whose errors are ct, with all else 0. -/
def plain (L : Layout) (ct : Fin L.G → Fin 61440 → ℤ) : Upload L where
  secret := 0; centre := 0; u := 0; mask := 0; mask₂ := 0; mask₃ := 0; ct := ct; lin := 0; t := 0; A := 0
  honest := ∅; point := 0; d := 0; digitMask := 0; digitMaskT := 0; digitMaskS := 0; maskPoint := 0

variable {L : Layout} (T : ℕ) (ct : Fin L.G → Fin 61440 → ℤ)
theorem centred_zero {n : ℕ} : centred (0 : Fin n → ZMod P') = 0 := funext fun _ => by simp [centred]
theorem padded_zero {n : ℕ} : padded (0 : Fin n → ℤ) = 0 := funext fun _ => by simp [padded]
theorem values_plain : (plain L ct).values = 0 := funext fun i => by
  cases i <;> simp [Upload.values, plain, centred_zero]
theorem error_plain (b : Fin L.G) : (plain L ct).error b = ct b := funext fun j => by
  simp [Upload.error, values_plain]; rfl
theorem digitSum_zero {p : ℕ} {ι : Type} [Fintype ι] (w : ι → ZMod p) : digitSum (P' := P') w 0 0 = 0 :=
  funext fun _ => by simp [digitSum]
theorem small_zero {K : ℕ} : Small T (0 : Fin K → ZMod P') := fun _ => by simp
theorem joined_zero {K : ℕ} : joined (0 : Fin K → ZMod P') = 0 := by simp [joined]
theorem sized_plain : (plain L ct).Sized := ⟨by simp [plain], by simp [plain]⟩
theorem masks_plain (bits : Bits) (B : ℤ) (hB : 0 ≤ B) {n : ℕ} :
    128 * normSq P' (Projection.image bits (padded (centred (0 : Fin n → ZMod P'))) (centred (0 : Fin 512 → ZMod P'))) ≤ B := by
  simpa [centred_zero, padded_zero, normSq, Projection.image] using hB
theorem key_plain (w : Weights L) : Key T (plain L ct) w := fun k => by
  change Small T (digitSum _ 0 0) ∧ ((joined (digitSum _ 0 0) : ℤ) : ZMod q) = ∑ r, w.2.1 k r * 0
  rw [digitSum_zero, joined_zero]; exact ⟨small_zero T, by simp⟩
theorem shares_plain (w : Weights L) : Shares T (plain L ct) w := fun l k => by
  change Small T (digitSum _ 0 0) ∧ OnPoly T ∅ (((joined (digitSum _ 0 0) : ℤ) : ZMod (primeQ l)) - ∑ j, w.2.2 l k j * ((0 : ℤ) : ZMod (primeQ l))) _
  rw [digitSum_zero, joined_zero]; exact ⟨small_zero T, 0, by simp, by simp, by simp⟩
theorem groups_plain (bits : Bits) (w : Weights L) :
    Groups T (plain L ct) bits (fun b => Projection.image bits (ct b) 0) w := fun l k => by
  have e : Sum.elim (plain L ct).values (centred (plain L ct).mask) = 0 := by
    rw [values_plain]; funext i; cases i <;> simp [plain, centred_zero]
  change Small T (digitSum _ _ 0) ∧ ((joined (digitSum _ _ 0) : ℤ) : ZMod (prime l)) = _
  rw [e, digitSum_zero, joined_zero]
  exact ⟨small_zero T, by simp [groupTotal, plain]⟩

/-- An error with one entry 1. -/
def spike (j : Fin 61440) : ℤ := if j = 0 then 1 else 0
theorem spike_short (bits : Bits) : lenSq (Projection.image bits spike 0) ≤ 512 := by
  have h : ∀ r, Projection.image bits spike 0 r ^ 2 ≤ 1 := fun r => by
    have : Projection.image bits spike 0 r = ternary (bits r 0) := by simp [Projection.image, spike]
    rw [this]; generalize bits r 0 = x; revert x; decide
  exact (Finset.sum_le_sum fun r _ => h r).trans (by simp)

/-- On the real layout, an upload with an error in each group passes all tests on all coins. -/
theorem met (c : Bits × Weights table) :
    Passes 17 (plain table fun _ => spike) (fun bits _ => Projection.image bits spike 0) c := by
  refine ⟨⟨fun b => ?_, masks_plain _ _ (by positivity), masks_plain _ _ (by positivity)⟩, groups_plain _ _ _ _,
    key_plain _ _ _, shares_plain _ _ _⟩
  have h : ∀ b : Fin 55, 1000 ≤ (kinds.getD b 0).2.2 := by decide +kernel
  have h1 : (1000 : ℤ) ≤ table.boundSq b := by exact_mod_cast h b
  have := spike_short c.1
  push_cast; linarith

/-- One group modulo the first prime, with the bound 1. -/
def tiny : Layout := ⟨1, 15360, fun _ => {0}, fun _ => 1, 0, Function.Embedding.refl _⟩
theorem tiny_fits : tiny.Fits := fun _ => ⟨one_pos, by simp [tiny, Layout.modulus, prime]⟩
theorem tiny_false : (plain tiny fun _ => spike).False 1 := by
  refine Or.inr (Or.inr (Or.inl ⟨⟨0, one_pos⟩, ?_⟩))
  have hm : tiny.modulus ⟨0, one_pos⟩ = 232798721 := by simp [tiny, Layout.modulus, prime]
  rw [error_plain, hm]
  have h : ((spike 0 : ℤ) : ZMod 232798721).valMinAbs ^ 2 ≤ normSq 232798721 spike :=
    Finset.single_le_sum (f := fun i => ((spike i : ℤ) : ZMod 232798721).valMinAbs ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0)
  have h1 : ((spike 0 : ℤ) : ZMod 232798721).valMinAbs = 1 := by decide +kernel
  rw [h1] at h
  change ((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) ≤ _
  push_cast; linarith
theorem odds_true {α : Type} (d : PMF α) {E : α → Prop} (h : ∀ a, E a) : odds d E = 1 := by
  unfold odds; simp only [h, if_true]; exact mean_const d 1

/-- Control: with the claims on ciphertexts left out, a long error passes by showing 0. -/
theorem no_claims {ε : ℝ≥0∞} (h : SoundAt (fun T U answer c => Lengths T U c.1 (answer c.1) ∧ Key T U c.2 ∧ Shares T U c.2) ε) :
    1 ≤ ε := by
  have := h tiny 1 (plain tiny fun _ => spike) (fun _ => 0) tiny_fits le_rfl (by norm_num) (sized_plain _) tiny_false
  rwa [odds_true _ fun c => ⟨⟨fun b => by simp [lenSq], masks_plain _ _ (by positivity), masks_plain _ _ (by positivity)⟩,
    key_plain _ _ _, shares_plain _ _ _⟩] at this
/-- Control: with the tests on lengths left out, a long error passes by showing its true projection. -/
theorem no_lengths {ε : ℝ≥0∞} (h : SoundAt (fun T U answer c => Groups T U c.1 (answer c.1) c.2 ∧ Key T U c.2 ∧ Shares T U c.2) ε) :
    1 ≤ ε := by
  have := h tiny 1 (plain tiny fun _ => spike) (fun bits _ => Projection.image bits spike 0) tiny_fits le_rfl (by norm_num)
    (sized_plain _) tiny_false
  rwa [odds_true _ fun c => ⟨groups_plain _ _ _ _, key_plain _ _ _, shares_plain _ _ _⟩] at this

/-- An upload with a false t, and one with a false share. -/
def badT : Upload tiny := { plain tiny (fun _ => 0) with t := fun _ => 1 }
def badS : Upload tiny := { plain tiny (fun _ => 0) with honest := {1}, point := fun _ _ _ => 1 }

theorem badT_false : badT.False 1 := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
  intro h
  have := congrFun h 0
  simp [badT, plain] at this
  all_goals exact absurd this (by decide)

theorem badS_false : badS.False 1 := by
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨0, fun h => ?_⟩)))
  obtain ⟨f, hd, h0, h1⟩ := h ⟨0, by decide⟩
  have hf : f = C (f.coeff 0) := eq_C_of_degree_le_zero (by
    have : f.degree < 1 := by exact_mod_cast hd
    exact Nat.WithBot.lt_one_iff_le_zero.mp this)
  have h1' := h1 1 (by simp [badS])
  rw [hf, eval_C] at h0 h1'
  have h0' : f.coeff 0 = 0 := by simpa [badS, plain] using h0
  have h2 : f.coeff 0 = 1 := h1'
  rw [h0'] at h2
  exact absurd h2 (by decide)

theorem len0 (T : ℕ) (bits : Bits) (b : Fin tiny.G) :
    128 * lenSq (Projection.image bits (0 : Fin 61440 → ℤ) (0 : Fin 512 → ℤ)) ≤ 88 * T * tiny.boundSq b := by
  simp [lenSq, Projection.image]; positivity

/-- Control: with the claims on t left out, a false t passes. -/
theorem no_key {ε : ℝ≥0∞} (h : SoundAt (fun T U answer c => Lengths T U c.1 (answer c.1) ∧ Groups T U c.1 (answer c.1) c.2 ∧ Shares T U c.2) ε) :
    1 ≤ ε := by
  have := h tiny 1 badT (fun bits _ => Projection.image bits 0 0) tiny_fits le_rfl (by norm_num) (sized_plain (fun _ => 0)) badT_false
  rwa [odds_true _ fun c => ⟨⟨fun b => len0 1 c.1 b, masks_plain _ _ (by positivity), masks_plain _ _ (by positivity)⟩,
    groups_plain 1 (fun _ => 0) c.1 c.2, shares_plain 1 (fun _ => 0) c.2⟩] at this

/-- Control: with the claims on shares left out, a false share passes. -/
theorem no_shares {ε : ℝ≥0∞} (h : SoundAt (fun T U answer c => Lengths T U c.1 (answer c.1) ∧ Groups T U c.1 (answer c.1) c.2 ∧ Key T U c.2) ε) :
    1 ≤ ε := by
  have := h tiny 1 badS (fun bits _ => Projection.image bits 0 0) tiny_fits le_rfl (by norm_num) ⟨by simp [badS, plain], by simp [badS]⟩ badS_false
  rwa [odds_true _ fun c => ⟨⟨fun b => len0 1 c.1 b, masks_plain _ _ (by positivity), masks_plain _ _ (by positivity)⟩,
    groups_plain 1 (fun _ => 0) c.1 c.2, key_plain 1 (fun _ => 0) c.2⟩] at this
end Graupel.Keygen.Checks
