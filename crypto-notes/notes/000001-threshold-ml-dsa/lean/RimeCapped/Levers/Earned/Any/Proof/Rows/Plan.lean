import RimeCapped.Levers.Earned.Any.Statement
import RimeCapped.Levers.Earned.Proof.Rows.All
import RimeCapped.Levers.Proof.Any.Rows.All
/-! # Inner claims on row 5, and the programs that test them -/
namespace RimeCapped.Levers.Earned.AnySet.Rows
open Real Finset Common RimeCapped.Num RimeCapped.Rows
open Levers.Any
open RimeCapped.Any.Rows (collect psiUp)

/-- Few matrices are not good. -/
def Smooth : Prop := ∀ r ∈ rows, ∀ (t : Programs r) n f,
  mean (unif Mat) (fun A => ind ¬ Good (r.row t) (r.choice n f) A) ≤ .ofReal (1 / 2 ^ 300)
/-- The bounds on the normalisers. The simulator's bounds serve all larger variances. -/
def Coarse : Prop := ∀ r ∈ rows, ∀ t : Programs r, let ρ := r.row t
  ((∀ p a, normaliser (ρ.dA p) (ρ.byRow ρ.VA ρ.VW p) a ≤ ρ.Ns p) ∧ 0.06 ≤ ∏ p, 16 * ρ.Ls p / (q * ρ.Ns p)) ∧
  (∀ p v, ρ.byRow ρ.VA ρ.VW p - ρ.η * ρ.VB ≤ v → ∀ a, normaliser (ρ.dA p) v a ≤ ρ.Ns' p) ∧ 0.06 ≤ ∏ p, 16 * ρ.Ls p / (q * ρ.Ns' p)
def Fine : Prop := ∀ r ∈ rows, ∀ t : Programs r, let ρ := r.row t
  0 < ρ.NB ∧ ∀ e ∈ [0, ρ.η], ∀ a, (1 + 1 / 2 ^ 20) * normaliser ρ.dB (ρ.fineVar e) a ^ ρ.nR ≤ ρ.NB ^ ρ.nR
/-- All rests have the variance m₀. -/
def Rests : Prop := ∀ r ∈ rows, ∀ (t : Programs r) C i (S : Signers (r.sharing t C)), i ∈ S.1 → restVar i S = r.shape.m0
/-- The levels rise, and the rates meet the condition of the check on rests. -/
def Levels : Prop := ∀ r ∈ rows, ∀ (t : Programs r) n f, let ρ := r.row t; let κ := r.choice n f
  ∀ z < 40, ρ.level z ≤ ρ.level (z + 1) ∧ 0 < κ.p z ∧ κ.p z ≤ 1 ∧
    binomial ρ.nc (ρ.count z) (κ.p z) * min 1 (meanRate ρ (ρ.level z) / κ.p z) ≤ 1 / 2 ^ (130 + r.shape.ℓ)
/-- The rate and the clipped mass at the last level. -/
def Last : Prop := ∀ r ∈ rows, ∀ t : Programs r,
  ((r.shape.N - r.T + 1 : ℕ) : ℝ) * (2 ^ r.shape.ℓ * (8 * (r.ng * (2 ^ 44 : ℕ)) * topRate (r.row t))) ≤ 1 / 2 ^ 126
def Clip : Prop := ∀ r ∈ rows, ∀ (t : Programs r) n f, (r.choice n f).clip (r.row t).M ((r.row t).level 40) ≤ 1 / 2
def Offers : Prop := ∀ r ∈ rows, ∀ t : Programs r, offers (r.row t) ≤ 4
def Fits : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → ∀ C n f, Any.Fit (r.sharing t C) (r.choice n f) r.shape.ℓ
/-- A bound on Λ_s + Λ₀. -/
def side (r : Ints) : ℚ :=
  2 ^ (r.shape.N - r.T + 1) * (2816 / 2 ^ 80) + (r.shape.N - r.T + 1 : ℕ) * (2 ^ 44 : ℕ) * (1 / 2 ^ 59 + 1 / 2 ^ 70) + 1 / 2 ^ 98
/-- Λ/a. -/
def Costs : Prop := ∀ r ∈ rows, ∀ (t : Programs r) C n f,
  Any.loss (r.sharing t C) (r.choice n f) / (r.choice n f).a ≤ shown.factor * log 2 - side r
theorem counts_pos : ∀ r ∈ rows, 0 < r.ng ∧ 0 < r.nk ∧ 0 < r.L ∧ 0 < r.L0 ∧ 0 < r.L' := by decide

/-! ## The costs -/
/-- An upper bound on the square of level z. -/
def squareUp (r : Ints) (z : ℕ) : ℚ :=
  if z < r.counts.length then (sqrtUp ((r.lv + z * r.dl) / 2 ^ 24) + sqrtUp r.rounding) ^ 2
  else picked.more.getD (z - r.counts.length) 0 / 2 ^ 24
def rateAt (_ : Ints) (z : ℕ) : ℚ := picked.rates.getD z 0
/-- The weight of ψ_h at level z after summation by parts. -/
def weightAt (r : Ints) : ℕ → ℚ
  | 0 => 1 - rateAt r 0
  | z + 1 => rateAt r z - rateAt r (z + 1)
/-- The number g of holders, and what the printed factor leaves for the bracket of Λ. -/
def held (r : Ints) : ℕ := r.shape.N - r.T + 1
def room (r : Ints) : ℚ := down (((shown.factor * lnTwoDown - side r - 1 / 2 ^ 100) * picked.a / held r - (2 ^ 44 / r.D : ℕ) * picked.Γ0) /
  (r.ng / r.nk * (1 + 1 / 2 ^ 72) * (2 ^ 44 : ℕ) * 4))
/-- The check of a row. -/
def costsOk (r : Ints) : Bool :=
  fix (r.lm / 2 ^ 16) fun l => fix (up (expUp l)) fun hi => fix (down (expDown l)) fun lo => fix (room r) fun B =>
  decide ((0 ≤ l ∧ l ≤ 1 ∧ 1 < lo) ∧ (0 < picked.a ∧ picked.a ≤ 2 ^ 60 ∧ 0 < picked.R ∧ held r * (2 ^ 44 : ℕ) ≤ 2 ^ 100) ∧
    (rateAt r 40 = 0 ∧ r.counts.length ≤ 40 ∧ ∀ z < 41, 0 ≤ weightAt r z ∧ squareUp r z ≤ squareUp r 40) ∧ 0 ≤ shown.factor ∧ 0 ≤ B ∧
    held r * ((2 ^ 44 / r.D : ℕ) * picked.Γ0 + r.ng / r.nk * (1 + 1 / 2 ^ 72) * (2 ^ 44 : ℕ) * 4 * B) / picked.a + 1 / 2 ^ 100 ≤ shown.factor * lnTwoDown - side r) &&
  collect ⟨l, lo, hi, picked.a, picked.R, picked.Γ0⟩ (squareUp r) (fun g => (List.range (min r.T (held r))).all fun h =>
    RimeCapped.Any.Rows.total (fun z => weightAt r z * psiUp lo (h + 1) (g z)) (fun S => decide (S ≤ B * ((h + 1 : ℕ) * picked.R))) 41 0) 41 fun _ => (0, 0)

/-! ## The levels -/
/-- A level, computed by a bound on the root and a bound d on ν_δ. -/
def levelBy (root : ℚ → ℚ) (d : ℚ) (r : Ints) (z : ℕ) : ℚ :=
  if z < r.counts.length then fix ((r.lv + z * r.dl : ℕ) / 2 ^ 24) root + d else fix (picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) root
theorem level_mem {r : Ints} (t : Programs r) (z : ℕ) : (levelBy sqrtDown (sqrtDown r.rounding) r z : ℝ) ≤ (r.row t).level z ∧
    (r.row t).level z ≤ levelBy sqrtUp (sqrtUp r.rounding) r z := by
  simp only [levelBy, fix_eq]
  split_ifs
  · have a := sqrtDown_le ((r.lv + z * r.dl : ℕ) / 2 ^ 24); have b := sqrt_le_sqrtUp ((r.lv + z * r.dl : ℕ) / 2 ^ 24)
    have e : ((((r.lv + z * r.dl : ℕ) : ℚ) / 2 ^ 24 : ℚ) : ℝ) = (r.lv + z * r.dl) / 2 ^ 24 := by push_cast; rfl
    rw [e] at a b
    rw [Rat.cast_add, Rat.cast_add]
    exact ⟨add_le_add a (sqrtDown_le _), add_le_add b (sqrt_le_sqrtUp _)⟩
  · have a := sqrtDown_le (picked.more.getD (z - r.counts.length) 0 / 2 ^ 24)
    have b := sqrt_le_sqrtUp (picked.more.getD (z - r.counts.length) 0 / 2 ^ 24)
    push_cast at a b
    exact ⟨a, b⟩

/-- An upper bound for the mean rate above a length of at least x. -/
def meanUp (r : Ints) (x : ℚ) : ℚ := 2 * expUp (r.nr / 2 ^ 16 - r.chi * x ^ 2) / (r.fm / 2 ^ r.fe)
theorem meanRate_le {r : Ints} (t : Programs r) {x : ℚ} {ν : ℝ} (x0 : 0 ≤ x) (l : x ≤ ν) (hf : 0 < r.fm) (h : r.nr < 2 ^ 64) :
    meanRate (r.row t) ν ≤ meanUp r x := by
  have f0 : (0 : ℝ) < r.fm / 2 ^ r.fe := by positivity
  have x0' : (0 : ℝ) ≤ x := by exact_mod_cast x0
  have small : (r.nr / 2 ^ 16 - r.chi * x ^ 2 : ℚ) < 2 ^ 64 := by
    have a : (r.nr : ℚ) < 2 ^ 64 := by exact_mod_cast h
    have b : (0 : ℚ) ≤ r.chi * x ^ 2 := by positivity
    have c : (0 : ℚ) ≤ r.nr := Nat.cast_nonneg _
    linarith
  have k := exp_le_of_le (y := r.nr / 2 ^ 16 - r.chi * ν ^ 2) (by push_cast; gcongr) small
  show 2 * exp (r.nr / 2 ^ 16 - log (r.fm / 2 ^ r.fe) - r.chi * ν ^ 2) ≤ _
  rw [sub_right_comm, exp_sub, exp_log f0, meanUp]
  push_cast
  rw [mul_div_assoc]
  gcongr

/-- The test of one level, and of all levels of a row. -/
def levelOk (r : Ints) (d d' : ℚ) (z : ℕ) : Bool := fix (picked.rates.getD z 0) fun p => fix (levelBy sqrtDown d r z) fun x =>
  decide (levelBy sqrtUp d' r z ≤ levelBy sqrtDown d r (z + 1) ∧ 0 < p ∧ p ≤ 1 ∧ r.counts.getD z 0 < 2 ^ 32 ∧ 0 ≤ x ∧
    tailUp r.nc (r.counts.getD z 0) p * min 1 (meanUp r x / p) ≤ 1 / 2 ^ (130 + r.shape.ℓ))
def levelsOk (r : Ints) : Bool := fix r.rounding fun u => fix (sqrtDown u) fun d => fix (sqrtUp u) fun d' => (List.range 40).all (levelOk r d d')
end RimeCapped.Levers.Earned.AnySet.Rows
