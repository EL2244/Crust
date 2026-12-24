import Ogive.Proof.Rows.Cells
/-! # The check of a whole table -/
noncomputable section
namespace Ogive.Ints.Normal
open Real
open RimeCapped.Num

/-- Checks the entries from the count k on, given the areas at the lower end of the cell k and bounds on what leaves the cell below. -/
def walk (d : Data) : List (ℕ × ℕ) → ℤ → ℚ → ℚ → ℚ → ℚ → Bool
  | [], _, _, _, _, _ => true
  | t :: ts, k, a, a', tL, tU => withCell d k a a' fun b b' sL sU tL' tU' =>
    decide (t.1 / 2 ^ t.2 * d.cU ≤ sL + tL ∧ sU + tU ≤ (t.1 + 2) / 2 ^ t.2 * d.cL) && forceZ (k + 1) fun k => walk d ts k b b' tL' tU'
theorem walk_spec (c : Closed) {d : Data} {ρ : Row} (h : d.For ρ) (pos : 0 < ρ.bnd) : ∀ (l : List (ℕ × ℕ)) (k : ℤ) (a a' tL tU : ℚ),
    walk d l k a a' tL tU = true → At ρ k a a' → tL ≤ leaves ρ (k - 1) → leaves ρ (k - 1) ≤ tU →
    ∀ i (hi : i < l.length), Holds l[i] (mass ρ (k + i))
  | [], _, _, _, _, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | t :: ts, k, a, a', tL, tU, w, ha, l1, l2, i, hi => by
    obtain ⟨b, b', sL, sU, tL', tU', n, hb, hs, hl⟩ := withCell_spec h ha w
    simp only [forceZ_eq, Bool.and_eq_true, decide_eq_true_eq] at n
    cases i with
    | zero =>
      have n1 := (Rat.cast_le (K := ℝ)).2 n.1.1
      have n2 := (Rat.cast_le (K := ℝ)).2 n.1.2
      push_cast at n1 n2
      rw [List.getElem_cons_zero, Nat.cast_zero, add_zero, mass_eq c ρ pos, Holds, le_div_iff₀ (factor_pos ρ), div_le_iff₀ (factor_pos ρ)]
      have m1 := mul_le_mul_of_nonneg_left h.factor.2 (show (0 : ℝ) ≤ t.1 / 2 ^ t.2 by positivity)
      have m2 := mul_le_mul_of_nonneg_left h.factor.1 (show (0 : ℝ) ≤ (t.1 + 2) / 2 ^ t.2 by positivity)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    | succ i =>
      have := walk_spec c h pos ts (k + 1) b b' tL' tU' n.2 hb (by rw [add_sub_cancel_right]; exact hl.1) (by rw [add_sub_cancel_right]; exact hl.2) i
        (Nat.lt_of_succ_lt_succ hi)
      rwa [List.getElem_cons_succ, Nat.cast_succ, add_comm (i : ℤ), ← add_assoc]

/-- Passes on the rational numbers of a row. -/
def withData (g bnd level : ℕ) (next : Data → Bool) : Bool :=
  fix (ln2Lo / 2 ^ g) fun u => fix (bnd / 10 ^ 4) fun B => fix (level / 10 ^ 3 / 3) fun L => withExp (-u) fun rL rU =>
    decide (1 / 20 ≤ B ∧ rU ≤ 1) && fix (sqrtDown (2 * piDown) * (1 - rU)) fun cL => fix (sqrtUp (2 * piUp) * (1 - rL)) fun cU =>
      next ⟨u, B, L, rL, rU, cL, cU⟩
theorem withData_spec (ρ : Row) {next : Data → Bool} (t : withData ρ.g ρ.bnd ρ.level next = true) : ∃ d, next d = true ∧ d.For ρ := by
  simp only [withData, fix_eq] at t
  obtain ⟨rL, rU, t1, r0, hr⟩ := withExp_spec t
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t1
  have u : |ρ.u₁ - ((ln2Lo / 2 ^ ρ.g : ℚ) : ℝ)| ≤ 1 / 2 ^ 328 := by
    have c : (ln2Hi : ℝ) - ln2Lo ≤ 1 / 2 ^ 328 := by
      simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 ln2_close.2
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Row.u₁, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.2 ln2Lo_le) (by positivity))]
    exact (div_le_self (sub_nonneg.2 ln2Lo_le) (one_le_pow₀ one_le_two)).trans ((sub_le_sub_right le_ln2Hi _).trans c)
  have s : (1 : ℝ) / 2 ^ 328 ≤ 1 / 2 ^ 300 := one_div_le_one_div_of_le (unit_pos _) (pow_le_pow_right₀ one_le_two (by norm_num))
  obtain ⟨r1, r2⟩ := hr (-ρ.u₁) (by rw [Rat.cast_neg, neg_sub_neg, abs_sub_comm]; exact u.trans s)
  have B : ρ.B = ((ρ.bnd / 10 ^ 4 : ℚ) : ℝ) := by unfold Row.B; push_cast; rfl
  have a1 : (sqrtDown (2 * piDown) : ℝ) ≤ √(2 * π) := (sqrtDown_le _).trans (sqrt_le_sqrt (by push_cast; linarith [piDown_le]))
  have a2 : √(2 * π) ≤ (sqrtUp (2 * piUp) : ℝ) := (sqrt_le_sqrt (by push_cast; linarith [le_piUp])).trans (sqrt_le_sqrtUp _)
  have b : (rU : ℝ) ≤ 1 := by exact_mod_cast t1.1.2
  refine ⟨_, t1.2, u, B, by unfold Row.Λ; push_cast; rfl, ?_, ⟨r0, r1, r2⟩, ?_, ?_⟩
  · rw [B]; simpa using (Rat.cast_le (K := ℝ)).2 t1.1.1
  · simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
    exact mul_le_mul a1 (sub_le_sub_left r2 1) (sub_nonneg.2 b) (sqrt_nonneg _)
  · simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
    exact mul_le_mul a2 (sub_le_sub_left r1 1) (sub_pos.2 (ratio_lt ρ)).le ((sqrt_nonneg _).trans a2)

/-- The check of the table t on a row with the numbers g, bnd and level. -/
def check (g bnd level : ℕ) (t : Table) : Bool := withData g bnd level fun d =>
  decide (t.first.natAbs ≤ 100 ∧ (t.first + t.masses.length - 1).natAbs ≤ 100 ∧ d.edge t.first + d.B + 1 / 2 ^ 305 ≤ -18 ∧
    18 + 1 / 2 ^ 305 ≤ d.edge (t.first + t.masses.length - 1)) &&
  forceZ (t.first - 1) fun k => withEnd d k fun a a' => withCell d k a a' fun b b' _ _ tL tU => walk d t.masses t.first b b' tL tU
theorem tabled_of_check (c : Closed) (o : Outer) (ρ : Row) (t : Table) (h : check ρ.g ρ.bnd ρ.level t = true) : Tabled ρ t := by
  obtain ⟨d, h1, hd⟩ := withData_spec ρ h
  simp only [forceZ_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨n1, n2, e1, e2⟩, h2⟩ := h1
  obtain ⟨a, a', h3, ha⟩ := withEnd_spec hd h2
  obtain ⟨b, b', _, _, tL, tU, h4, hb, -, hl⟩ := withCell_spec hd ha h3
  have pos : 0 < ρ.bnd := Nat.pos_of_ne_zero fun z => by
    have := hd.wide
    rw [Row.B, z] at this
    norm_num at this
  rw [sub_add_cancel] at hb
  refine ⟨walk_spec c hd pos _ _ _ _ _ _ h4 hb hl.1 hl.2, o ρ pos _ _ ?_ ?_⟩
  · have := (Rat.cast_le (K := ℝ)).2 e1
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, Rat.cast_neg, ← hd.bound] at this
    exact le_trans (by have := (abs_le.1 (edge_near hd n1)).2; generalize (1 : ℝ) / 2 ^ 305 = e at *; linarith) this
  · have := (Rat.cast_le (K := ℝ)).2 e2
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] at this
    have m := (abs_le.1 (edge_near hd n2)).1
    generalize (1 : ℝ) / 2 ^ 305 = e at *
    linarith
/-- The check of the lines from number a on, n of them. -/
def checks (a n : ℕ) : Bool := ((lines.drop a).take n).all fun x => check x.1.ρ.g x.1.ρ.bnd x.1.ρ.level x.2
end Ogive.Ints.Normal
