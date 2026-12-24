import Common.Tools.Norm
/-! # Decompose, hints and Power2Round

These are the lemmas on rounding of the Dilithium papers, for `2 γ₂ = 523776` and `d = 13`: a value is its high part times
`2 γ₂` plus a short low part, small changes keep the high part when the low part has room, a hint recovers the high part after a
change of size below `γ₂`, and any hint moves the result by at most `2 γ₂ + 1`. -/
noncomputable section
namespace Common
open Classical Finset Function
variable {n : ℕ}

theorem val_of_int {x : Fq} {m : ℤ} (hx : x = (m : Fq)) (h0 : 0 ≤ m) (h1 : m < 8380417) : (x.val : ℤ) = m := by
  rw [hx, ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1

theorem val_add_int (r : Fq) (s : ℤ) : (((r + s : Fq).val : ℕ) : ℤ) = (r.val + s) % 8380417 := by
  have := ZMod.val_intCast (n := q) (r.val + s)
  simpa [q] using this

/-! ## Decompose -/
/-- The two cases of Decompose: the ordinary one, and the values just below `q`, which get the high part 0. -/
theorem decompose_cases (r : Fq) :
    ((r.val : ℤ) < 8118529 ∧ (r.val : ℤ) = (decompose r).1 * 523776 + (decompose r).2 ∧ -261888 < (decompose r).2 ∧
      (decompose r).2 ≤ 261888 ∧ 0 ≤ (decompose r).1) ∨
    (8118529 ≤ (r.val : ℤ) ∧ (decompose r).1 = 0 ∧ (decompose r).2 = r.val - 8380417) := by
  have hr : r.val < 8380417 := ZMod.val_lt r
  simp only [decompose_form, modpm, q]
  split_ifs <;> dsimp only <;> omega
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

theorem abs_low_le (r : Fq) : |(decompose r).2| ≤ 261888 := by
  have hr : r.val < 8380417 := ZMod.val_lt r
  simp only [decompose_form, modpm, q]
  split_ifs <;> rw [abs_le] <;> omega
/-- `r = 2 γ₂ HighBits(r) + LowBits(r)`. -/
theorem high_add_low (r : Fq) : r = 523776 * ((useHint false r).val : Fq) + ((decompose r).2 : ℤ) := by
  obtain ⟨a1, a2, -, a4⟩ := decompose_int r
  have : (((useHint false r).val : ℤ) : Fq) = ((decompose r).1 : ℤ) := by
    simp only [useHint_form, Bool.false_eq_true, if_false, ZMod.val_intCast]
    rw [Int.emod_eq_of_lt a1 (by exact_mod_cast a2)]
  rw [Int.cast_natCast] at this
  rw [this]
  generalize decompose r = d at *
  push_cast at a4
  linear_combination a4
/-- A change `s` keeps the high part if the low part has room for it. -/
theorem high_stable (r : Fq) (s : ℤ) (hs : (decompose r).2.natAbs + s.natAbs < 261888) :
    useHint false (r + s) = useHint false r := by
  have a := val_add_int r s
  have v : r.val < 8380417 := ZMod.val_lt r
  have v' : (r + s).val < 8380417 := ZMod.val_lt _
  suffices h : (decompose (r + s)).1 = (decompose r).1 by simp only [useHint_form, Bool.false_eq_true, if_false, h]
  have c := decompose_cases r
  have c' := decompose_cases (r + s)
  have a' : ((r + s).val : ℤ) = r.val + s ∨ ((r + s).val : ℤ) = r.val + s + 8380417 ∨
    ((r + s).val : ℤ) = r.val + s - 8380417 := by omega
  clear a
  omega
/-- Then the low part moves by `s`. -/
theorem low_stable (r : Fq) (s : ℤ) (hs : (decompose r).2.natAbs + s.natAbs < 261888) :
    (decompose (r + s)).2 = (decompose r).2 + s := by
  have a := val_add_int r s
  have v : r.val < 8380417 := ZMod.val_lt r
  have v' : (r + s).val < 8380417 := ZMod.val_lt _
  have c := decompose_cases r
  have c' := decompose_cases (r + s)
  have a' : ((r + s).val : ℤ) = r.val + s ∨ ((r + s).val : ℤ) = r.val + s + 8380417 ∨
    ((r + s).val : ℤ) = r.val + s - 8380417 := by omega
  clear a
  omega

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
theorem size_lowBits_le (w : Vec 6 Fq) : size (lowBits w) ≤ 261888 := size_le_iff_abs.2 fun i => abs_low_le (w i)
theorem highBits_add_lowBits (w : Vec 6 Fq) : w = (fun i => 523776 * ((highBits w i).val : Fq)) + modq (lowBits w) :=
  funext fun i => high_add_low (w i)
/-- If `‖LowBits(w)‖ + ‖s‖ < γ₂`, then `HighBits(w + s) = HighBits(w)`. -/
theorem highBits_stable {w s : Vec 6 Fq} (h : size (lowBits w) + size (centred s) < 261888) :
    highBits (w + s) = highBits w := funext fun i => by
  have h1 := natAbs_le_size (lowBits w) i
  have h2 := natAbs_le_size (centred s) i
  have := high_stable (w i) (s i).valMinAbs (by simp only [lowBits_form, centred] at h1 h2; omega)
  rwa [ZMod.coe_valMinAbs] at this
theorem lowBits_stable {w s : Vec 6 Fq} (h : size (lowBits w) + size (centred s) < 261888) :
    lowBits (w + s) = lowBits w + centred s := funext fun i => by
  have h1 := natAbs_le_size (lowBits w) i
  have h2 := natAbs_le_size (centred s) i
  have := low_stable (w i) (s i).valMinAbs (by simp only [lowBits_form, centred] at h1 h2; omega)
  rwa [ZMod.coe_valMinAbs] at this
/-- `UseHint(MakeHint(z, r), r) = HighBits(r + z)` for `‖z‖ < γ₂`. -/
theorem useHint_makeHint_vec {z r : Vec 6 Fq} (hz : size (centred z) < 261888) :
    (fun i => useHint (makeHint z r i) (r i)) = highBits (r + z) := funext fun i => by
  have h2 := natAbs_le_size (centred z) i
  have := useHint_makeHint (r i) (z i).valMinAbs (by simp only [centred] at h2; omega)
  rw [ZMod.coe_valMinAbs] at this
  simp only [makeHint_form, highBits_form]
  exact this
/-- The hint that marks the places where `HighBits(r)` differs from `w₁` gives `w₁`, if `r` lies within `2 γ₂ - 1` of `2 γ₂ w₁`. -/
theorem useHint_of_near {r : Vec 6 Fq} {w1 : Vec 6 (ZMod 16)}
    (h : size (centred (r - fun i => 523776 * ((w1 i).val : Fq))) < 523776) :
    (fun i => useHint (highBits r i ≠ w1 i) (r i)) = w1 := funext fun i => by
  have h2 := natAbs_le_size (centred (r - fun i => 523776 * ((w1 i).val : Fq))) i
  simp only [centred, Pi.sub_apply] at h2
  exact useHint_back (e := (r i - 523776 * ((w1 i).val : Fq)).valMinAbs) (by rw [ZMod.coe_valMinAbs]; ring)
    (by omega) (by omega) decide_eq_true_iff
/-- Any hint gives a `w₁` with `‖2 γ₂ w₁ - r‖ ≤ 2 γ₂ + 1`. -/
theorem size_useHint_near (h : Vec 6 Bool) (r : Vec 6 Fq) :
    size (centred ((fun i => (523776 * (useHint (h i) (r i)).val : Fq)) - r)) ≤ 523777 :=
  size_le_iff.2 fun _ => useHint_near _ _
/-- Two vectors with the same high bits lie within `2 γ₂` of each other. -/
theorem size_sub_of_highBits {w w' : Vec 6 Fq} (h : highBits w = highBits w') : size (centred (w - w')) ≤ 523776 := by
  have e : w - w' = modq (lowBits w - lowBits w') := by
    rw [modq_sub]
    conv_lhs => rw [highBits_add_lowBits w, highBits_add_lowBits w', h]
    abel
  have h1 := size_lowBits_le w
  have h2 := size_lowBits_le w'
  rw [e]
  exact (size_centred_modq _).trans ((size_sub_le _ _).trans (by omega))
theorem weight_le (h : Vec 6 Bool) : weight h ≤ 1536 := (card_filter_le _ _).trans (by simp)
theorem makeHint_zero (r : Vec 6 Fq) : makeHint 0 r = fun _ => false := by funext i; simp [makeHint_form]

/-! ## Power2Round -/
theorem size_low_le (t : Vec 6 Fq) : size (low t) ≤ 4096 :=
  size_le_iff.2 fun i => by simp only [low_form, modpm]; split_ifs <;> omega
theorem high_val (t : Vec 6 Fq) (i : Fin (6 * 256)) : ((high t i).val : ℤ) * 8192 = (t i).val - low t i := by
  have hr0 : (0 : ℤ) ≤ (t i).val := Int.natCast_nonneg _
  have hr1 : ((t i).val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt (t i)
  have hd : ((t i).val - modpm (t i).val 8192) % 8192 = 0 := by unfold modpm; split_ifs <;> omega
  have hb : ((t i).val - modpm (t i).val 8192) / 8192 < 1024 := by unfold modpm; split_ifs <;> omega
  have hb0 : 0 ≤ ((t i).val - modpm (t i).val 8192) / 8192 := by unfold modpm; split_ifs <;> omega
  simp only [high_form, low_form, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hb0]
  omega
/-- `t = 2^d t₁ + t₀`. -/
theorem scaleUp_high_add_low (t : Vec 6 Fq) : scaleUp (high t) + modq (low t) = t := funext fun i => by
  have h2 : (((high t i).val : ℤ) * 8192 : ℤ) = (((t i).val - low t i : ℤ) : Fq) := by rw [high_val]
  push_cast at h2
  rw [ZMod.natCast_zmod_val] at h2
  simp only [scaleUp, modq, Pi.add_apply]
  rw [show (2 : Fq) ^ 13 = 8192 by norm_num, h2]; ring
theorem sub_scaleUp_high (t : Vec 6 Fq) : t - scaleUp (high t) = modq (low t) := by
  rw [sub_eq_iff_eq_add', scaleUp_high_add_low]
/-- The high part of Power2Round, times 2^13, lies within 4,096 of t. -/
theorem low_short (t : Vec 6 Fq) (i : Fin (6 * 256)) :
    (t i - ((high t i).val * 2 ^ 13 : Fq)).valMinAbs.natAbs ≤ 4096 :=
  size_le_of_int (congrFun (sub_scaleUp_high t) i) (size_le_iff.1 (size_low_le t) i)
/-- Power2Round reads `t₁` back from `2^d t₁`. -/
theorem high_scaleUp (t1 : Vec 6 (Fin 1024)) : high (scaleUp t1) = t1 := funext fun i => by
  have h := (t1 i).isLt
  have e : ((scaleUp t1 i).val : ℤ) = (t1 i).val * 8192 :=
    val_of_int (by simp only [scaleUp]; push_cast; norm_num) (by omega) (by omega)
  refine Fin.ext ?_
  simp only [high_form, modpm, Fin.val_ofNat, e]
  split_ifs <;> omega
theorem scaleUp_injective : Injective scaleUp := LeftInverse.injective high_scaleUp
theorem low_scaleUp (t1 : Vec 6 (Fin 1024)) : low (scaleUp t1) = 0 := funext fun i => by
  have := high_val (scaleUp t1) i
  have h := (t1 i).isLt
  have e : ((scaleUp t1 i).val : ℤ) = (t1 i).val * 8192 :=
    val_of_int (by simp only [scaleUp]; push_cast; norm_num) (by omega) (by omega)
  rw [high_scaleUp, e] at this
  simp only [Pi.zero_apply]; omega
end Common
