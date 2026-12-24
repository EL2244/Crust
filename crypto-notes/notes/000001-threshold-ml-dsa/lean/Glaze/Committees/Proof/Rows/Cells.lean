import Ogive.Proof.Rows.CellsWalk
/-! # The check of a table of masses, for counts up to 200 -/
noncomputable section
namespace Glaze.Committees.Cells
open Real Ogive Ogive.Ints
open Ogive.Ints.Normal hiding steps_near edge_near withEnd withEnd_spec withCell withCell_spec walk walk_spec check tabled_of_check
open RimeCapped.Num

theorem steps_near {d : Data} {ρ : Row} (h : d.For ρ) {k : ℤ} (hk : k.natAbs ≤ 200) : |k * ρ.u₁ - k * d.u| ≤ 1 / 2 ^ 320 := by
  have a : |(k : ℝ)| ≤ 200 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hk
  have b : (200 : ℝ) * (1 / 2 ^ 328) ≤ 1 / 2 ^ 320 := by
    have : (200 : ℚ) * (1 / 2 ^ 328) ≤ 1 / 2 ^ 320 := by decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 this
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul a h.step (abs_nonneg _) (by norm_num)).trans b
theorem edge_near {d : Data} {ρ : Row} (h : d.For ρ) {k : ℤ} (hk : k.natAbs ≤ 200) : |edge ρ k - d.edge k| ≤ 1 / 2 ^ 305 := by
  have p : 0 < ρ.B := lt_of_lt_of_le (by norm_num) h.wide
  have b : (1 : ℝ) / 2 ^ 320 ≤ 1 / 2 ^ 305 * (1 / 20) := by
    have : (1 : ℚ) / 2 ^ 320 ≤ 1 / 2 ^ 305 * (1 / 20) := by decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 this
  have e : edge ρ k - d.edge k = (k * ρ.u₁ - k * d.u) / ρ.B := by
    simp only [edge, Data.edge, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat, ← h.bound, ← h.level]
    ring
  rw [e, abs_div, abs_of_pos p, div_le_iff₀ p]
  exact (steps_near h hk).trans (b.trans (mul_le_mul_of_nonneg_left h.wide (by positivity)))

def withEnd (d : Data) (k : ℤ) (next : ℚ → ℚ → Bool) : Bool :=
  decide (k.natAbs ≤ 200) && fix (d.edge k) fun x => withArea x fun a => withArea (x + d.B) fun a' => next a a'
theorem withEnd_spec {d : Data} {ρ : Row} (h : d.For ρ) {k : ℤ} {next : ℚ → ℚ → Bool} (t : withEnd d k next = true) :
    ∃ a a', next a a' = true ∧ At ρ k a a' := by
  simp only [withEnd, fix_eq, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨a, t1, ha⟩ := withArea_spec t.2
  obtain ⟨a', t2, ha'⟩ := withArea_spec t1
  refine ⟨a, a', t2, ha _ (edge_near h t.1), ha' _ ?_⟩
  rw [Rat.cast_add, ← h.bound, add_sub_add_right_eq_sub]
  exact edge_near h t.1
/-- From the areas at the lower end of the cell k to those at its upper end, with bounds on what stays and on what leaves. -/
def withCell (d : Data) (k : ℤ) (a a' : ℚ) (next : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → Bool) : Bool :=
  decide (k.natAbs ≤ 200) && withEnd d (k + 1) fun b b' => withExp (k * d.u - d.L) fun wL wU =>
    fix (b - a - 2 * (1 / 2 ^ 300)) fun dL => fix (b - a + 2 * (1 / 2 ^ 300)) fun dU =>
    fix (wL * (b' - a' - 2 * (1 / 2 ^ 300))) fun pL => fix (wU * (b' - a' + 2 * (1 / 2 ^ 300))) fun pU =>
    next b b' (pL - d.rU * dU) (pU - d.rL * dL) (dL - pU) (dU - pL)
theorem withCell_spec {d : Data} {ρ : Row} (h : d.For ρ) {k : ℤ} {a a' : ℚ} (ha : At ρ k a a') {next : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → Bool}
    (t : withCell d k a a' next = true) : ∃ b b' sL sU tL tU, next b b' sL sU tL tU = true ∧ At ρ (k + 1) b b' ∧
      (sL ≤ stays ρ k ∧ stays ρ k ≤ sU) ∧ tL ≤ leaves ρ k ∧ leaves ρ k ≤ tU := by
  simp only [withCell, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨b, b', t1, hb⟩ := withEnd_spec h t.2
  obtain ⟨wL, wU, t2, w0, hw⟩ := withExp_spec t1
  simp only [fix_eq] at t2
  have p : 0 < ρ.B := lt_of_lt_of_le (by norm_num) h.wide
  have s : (1 : ℝ) / 2 ^ 320 ≤ 1 / 2 ^ 300 := by
    have : (1 : ℚ) / 2 ^ 320 ≤ 1 / 2 ^ 300 := by decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 this
  obtain ⟨w1, w2⟩ := hw (k * ρ.u₁ - ρ.Λ / 3) (by
    rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, ← h.level, sub_sub_sub_cancel_right]; exact (steps_near h t.1).trans s)
  have c : ((1 / 2 ^ 300 : ℚ) : ℝ) = 1 / 2 ^ 300 := by simp only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨b, b', _, _, _, _, t2, hb, ?_⟩
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  generalize (1 / 2 ^ 300 : ℚ) = e at *
  rw [← c, abs_le] at a1 a2 b1 b2
  have d1 : (b - a - 2 * e : ℝ) ≤ plain ρ k ∧ plain ρ k ≤ b - a + 2 * e := by unfold plain; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]
  have d2 : (b' - a' - 2 * e : ℝ) ≤ moved ρ k ∧ moved ρ k ≤ b' - a' + 2 * e := by unfold moved; constructor <;> linarith [a2.1, a2.2, b2.1, b2.2]
  have m1 := mul_mem h.ratio.1 h.ratio.2.1 h.ratio.2.2 (area_mono (edge_mono p k)) d1.1 d1.2
  have m2 := mul_mem w0 w1 w2 (area_mono (add_le_add_left (edge_mono p k) ρ.B)) d2.1 d2.2
  change _ ≤ ρ.ϱ * plain ρ k ∧ ρ.ϱ * plain ρ k ≤ _ at m1
  change _ ≤ tilt ρ k * moved ρ k ∧ tilt ρ k * moved ρ k ≤ _ at m2
  unfold stays leaves
  push_cast
  exact ⟨⟨by linarith [m1.2, m2.1], by linarith [m1.1, m2.2]⟩, by linarith [d1.1, m2.2], by linarith [d1.2, m2.1]⟩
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

/-- The check of the table t on a row with the numbers g, bnd and level. -/
def check (g bnd level : ℕ) (t : Table) : Bool := withData g bnd level fun d =>
  decide (t.first.natAbs ≤ 200 ∧ (t.first + t.masses.length - 1).natAbs ≤ 200 ∧ d.edge t.first + d.B + 1 / 2 ^ 305 ≤ -18 ∧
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
end Glaze.Committees.Cells
