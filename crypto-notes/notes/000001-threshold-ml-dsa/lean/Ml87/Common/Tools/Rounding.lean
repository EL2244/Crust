import Ml87.Common.Tools.Norm
-- A copy of `Common.Tools.Rounding` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Decompose, hints and Power2Round -/
noncomputable section
namespace Common
open Classical Finset Function
variable {n : ℕ}

theorem val_of_int {x : Fq} {m : ℤ} (hx : x = (m : Fq)) (h0 : 0 ≤ m) (h1 : m < 8380417) : (x.val : ℤ) = m := by
  rw [hx, ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1

/-! ## Decompose -/
theorem decompose_int (r : Fq) : 0 ≤ (decompose r).1 ∧ (decompose r).1 < 16 ∧
    |(decompose r).2| ≤ 261889 ∧ r = ((decompose r).1 * 523776 + (decompose r).2 : ℤ) := by
  have hr : r.val < 8380417 := ZMod.val_lt r
  have e : ∀ y : ℤ, (8380417 : ℤ) ∣ y - r.val → r = (y : ℤ) := fun y h => by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub r.val y q).2 h
    simpa using this
  simp only [decompose_form, modpm, q]
  split_ifs with h1 h2 h2 <;> refine ⟨by omega, by omega, by rw [abs_le]; omega, e _ (by omega)⟩

theorem same_high {r r' : Fq} (h : useHint false r = useHint false r') : ∃ z : ℤ, |z| ≤ 523778 ∧ r - r' = z := by
  obtain ⟨a1, a2, a3, a4⟩ := decompose_int r
  obtain ⟨b1, b2, b3, b4⟩ := decompose_int r'
  simp only [useHint_form, Bool.false_eq_true, if_false] at h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 16).1 h
  have e : (decompose r).1 = (decompose r').1 := by push_cast at hd; omega
  refine ⟨(decompose r).2 - (decompose r').2, by rw [abs_le] at *; omega, ?_⟩
  rw [e] at a4
  generalize decompose r = d at *
  generalize decompose r' = d' at *
  push_cast at a4 b4 ⊢
  linear_combination a4 - b4

/-- A value is 523,776 times its high part plus a low part of size at most gamma2. -/
theorem high_low (w : Fq) : ∃ r : ℤ, -261888 ≤ r ∧ r ≤ 261888 ∧ w = 523776 * ((useHint false w).val : Fq) + r := by
  have hlt : (w.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt w
  have h0 : (0 : ℤ) ≤ w.val := Int.natCast_nonneg _
  have key : ∀ j r : ℤ, 523776 * (j % 16) + r = w.val ∨ 523776 * (j % 16) + r + 8380417 = w.val →
      w = 523776 * (((j : ZMod 16)).val : Fq) + r := by
    intro j r h
    have hj : (((j : ZMod 16).val : ℤ)) = j % 16 := ZMod.val_intCast j
    rw [← hj] at h
    have hw : w = ((w.val : ℤ) : Fq) := by simp
    rcases h with h | h <;> rw [hw, ← h] <;> push_cast <;> simp [q_zero]
  refine ⟨(decompose w).2, ?_, ?_, key (decompose w).1 _ ?_⟩ <;> (rewrite [decompose_fun]; beta_reduce; unfold modpm) <;>
    simp only [q, Nat.cast_ofNat] <;> split_ifs <;> simp only at * <;> omega

/-! ## Hints -/
/-- An integer near r, j a multiple of 523,776 below q or near q: the centred size is at most B. -/
theorem near_of_int (r : Fq) (j : ℤ) (e : ℤ) (B : ℕ) (he : e.natAbs ≤ B)
    (h : 523776 * (j % 16) - r.val = e ∨ 523776 * (j % 16) - r.val = e - 8380417 ∨
      523776 * (j % 16) - r.val = e + 8380417) :
    ((523776 * ((j : ZMod 16)).val : Fq) - r).valMinAbs.natAbs ≤ B := by
  refine size_le_of_int (e := e) ?_ he
  have hj : (((j : ZMod 16).val : ℤ)) = j % 16 := ZMod.val_intCast j
  have hq : ((8380417 : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have h1 : (523776 * ((j : ZMod 16)).val : Fq) - r = ((523776 * (j % 16) - r.val : ℤ) : Fq) := by
    rw [← hj]; push_cast; simp
  rw [h1]
  rcases h with h | h | h <;> rw [h]
  · rw [Int.cast_sub, hq, sub_zero]
  · rw [Int.cast_add, hq, add_zero]

/-- 523,776 times the hinted high part lies within 523,777 of r, mod q. -/
theorem useHint_near (h : Bool) (r : Fq) : ((523776 * (useHint h r).val : Fq) - r).valMinAbs.natAbs ≤ 523777 := by
  have hr : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
  have hr0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
  have key : ∀ j : ℤ, (523776 * (j % 16) - r.val).natAbs ≤ 523777 ∨
      (523776 * (j % 16) - r.val + 8380417).natAbs ≤ 523777 ∨
      (523776 * (j % 16) - r.val - 8380417).natAbs ≤ 523777 →
      ((523776 * ((j : ZMod 16)).val : Fq) - r).valMinAbs.natAbs ≤ 523777 := by
    intro j hj
    rcases hj with hj | hj | hj
    · exact near_of_int r j _ _ hj (.inl rfl)
    · exact near_of_int r j _ _ hj (.inr (.inl (by ring)))
    · exact near_of_int r j _ _ hj (.inr (.inr (by ring)))
  have plus : ∀ j : ℤ, (j : ZMod 16) + 1 = ((j + 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
  have minus : ∀ j : ℤ, (j : ZMod 16) - 1 = ((j - 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
  (rewrite [useHint_fun]; beta_reduce; rewrite [decompose_fun]; beta_reduce; unfold modpm)
  simp only [plus, minus, q]
  split_ifs <;> apply key <;> simp only [Nat.cast_ofNat] at * <;> omega

/-- If r lies within 523,775 of 523,776 w, the hint that marks a wrong high part brings UseHint back to w. -/
theorem useHint_back {r : Fq} {w : ZMod 16} {e : ℤ} {h : Bool} (hr : r = 523776 * (w.val : Fq) + e)
    (e0 : -523776 < e) (e1 : e < 523776) (hh : h = true ↔ useHint false r ≠ w) : useHint h r = w := by
  cases h with
  | false => by_contra c; simpa using hh.2 c
  | true =>
    have ne := hh.1 rfl
    have hw : w.val < 16 := ZMod.val_lt w
    have hv : (r.val : ℤ) = 523776 * w.val + e ∨ (r.val : ℤ) = 523776 * w.val + e + 8380417 := by
      by_cases c : 0 ≤ 523776 * (w.val : ℤ) + e
      · exact .inl (val_of_int (by push_cast; exact hr) c (by omega))
      · refine .inr (val_of_int ?_ (by omega) (by omega))
        push_cast; rw [q_zero, add_zero]; exact hr
    have hlt : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
    have cast : ∀ j : ℤ, (j : ZMod 16) = w ↔ j % 16 = w.val := fun j => by
      rw [← ZMod.val_injective 16 |>.eq_iff, ← Int.natCast_inj, ZMod.val_intCast]; rfl
    have plus : ∀ j : ℤ, (j : ZMod 16) + 1 = ((j + 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
    have minus : ∀ j : ℤ, (j : ZMod 16) - 1 = ((j - 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
    (rewrite [useHint_fun] at ne ⊢; beta_reduce at ne ⊢; rewrite [decompose_fun] at ne ⊢; beta_reduce at ne ⊢; unfold modpm at ne ⊢)
    simp only [plus, minus, q, if_true, Bool.false_eq_true, if_false, ne_eq, cast, Nat.cast_ofNat] at ne ⊢
    split_ifs at ne ⊢ <;> rw [cast] <;> simp only at * <;> omega

/-- The hint bit changes the result at every r. -/
theorem useHint_ne (r : Fq) : useHint true r ≠ useHint false r := by
  have key : ∀ x : ZMod 16, x + 1 ≠ x ∧ x - 1 ≠ x := by decide
  (rewrite [useHint_fun]; beta_reduce)
  simp only [if_true, Bool.false_eq_true, if_false]
  split_ifs
  · exact (key _).1
  · exact (key _).2

theorem useHint_inj {a b : Bool} {r : Fq} (h : useHint a r = useHint b r) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h.symm (useHint_ne r)
  · exact absurd h (useHint_ne r)
  · rfl

/-- The hint for a change `s` of size below `γ₂` recovers the high part of `r + s` from `r`. -/
theorem useHint_makeHint (r : Fq) (s : ℤ) (hs : s.natAbs < 261888) :
    useHint (useHint false r ≠ useHint false (r + s)) r = useHint false (r + s) := by
  obtain ⟨e, e0, e1, he⟩ := high_low (r + s)
  exact useHint_back (e := e - s) (by push_cast; linear_combination he) (by omega) (by omega) (by simp)

/-! ## The same for vectors -/
/-- `UseHint(MakeHint(z, r), r) = HighBits(r + z)` for `‖z‖ < γ₂`. -/
theorem useHint_makeHint_vec {z r : Vec 8 Fq} (hz : size (centred z) < 261888) :
    (fun i => useHint (makeHint z r i) (r i)) = highBits (r + z) := funext fun i => by
  have h2 := natAbs_le_size (centred z) i
  have := useHint_makeHint (r i) (z i).valMinAbs (by simp only [centred] at h2; omega)
  rw [ZMod.coe_valMinAbs] at this
  simp only [makeHint_form, highBits_form]
  exact this
/-- Any hint gives a `w₁` with `‖2 γ₂ w₁ - r‖ ≤ 2 γ₂ + 1`. -/
theorem size_useHint_near (h : Vec 8 Bool) (r : Vec 8 Fq) :
    size (centred ((fun i => (523776 * (useHint (h i) (r i)).val : Fq)) - r)) ≤ 523777 :=
  size_le_iff.2 fun _ => useHint_near _ _
/-! ## Power2Round -/
theorem high_val (t : Vec 8 Fq) (i : Fin (8 * 256)) : ((high t i).val : ℤ) * 8192 = (t i).val - low t i := by
  have hr0 : (0 : ℤ) ≤ (t i).val := Int.natCast_nonneg _
  have hr1 : ((t i).val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt (t i)
  have hd : ((t i).val - modpm (t i).val 8192) % 8192 = 0 := by unfold modpm; split_ifs <;> omega
  have hb : ((t i).val - modpm (t i).val 8192) / 8192 < 1024 := by unfold modpm; split_ifs <;> omega
  have hb0 : 0 ≤ ((t i).val - modpm (t i).val 8192) / 8192 := by unfold modpm; split_ifs <;> omega
  simp only [high_form, low_form, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hb0]
  omega
/-- `t = 2^d t₁ + t₀`. -/
theorem scaleUp_high_add_low (t : Vec 8 Fq) : scaleUp (high t) + modq (low t) = t := funext fun i => by
  have h2 : (((high t i).val : ℤ) * 8192 : ℤ) = (((t i).val - low t i : ℤ) : Fq) := by rw [high_val]
  push_cast at h2
  rw [ZMod.natCast_zmod_val] at h2
  simp only [scaleUp, modq, Pi.add_apply]
  rw [show (2 : Fq) ^ 13 = 8192 by norm_num, h2]; ring
end Common
