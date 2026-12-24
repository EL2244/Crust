import Quantum.Witness.ChainClaims
import Quantum.Proof.BaseServe
import Quantum.Proof.BaseForm
import Common.OracleGames.Proof.HashChainTop
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # The reader as a classical program, shares of values, and the numbers -/
noncomputable section
namespace Quantum.ChainWit
open Classical Common Matrix
open scoped ENNReal
variable {X : Type} {m : ℕ} (c : Val → Fin (m + 1)) (pt : Fin (m + 1) → X)

/-- The basis state whose answer is y. -/
def point (y : Val) : slot.Basis := (fun _ => (), fun _ => y, ())
theorem eq_point {z : slot.Basis} {y : Val} : z.2.1 0 = y ↔ z = point y :=
  ⟨fun h => Prod.ext rfl (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h) rfl), fun h => h ▸ rfl⟩
def unit (y : Val) (z : slot.Basis) : ℂ := if z = point y then 1 else 0
theorem mass_unit (y : Val) : mass (unit y) = 1 := by
  rw [mass, Finset.sum_eq_single (point y) (fun z _ h => by simp [unit, h]) fun h => absurd (Finset.mem_univ _) h]
  simp [unit]
theorem start_eq : (reader c pt).start = unit 0 := funext fun z : slot.Basis => by
  by_cases h : z = point 0
  · exact (if_pos (eq_point.2 h)).trans (if_pos h).symm
  · exact (if_neg (mt eq_point.1 h)).trans (if_neg h).symm
theorem shift_unit (v : slot.X → slot.V) : shift (S := slot) {0} v (unit 0) = unit (v ()) := funext fun z => by
  simp only [shift, unit, ← eq_point, Finset.mem_singleton, if_true, sub_eq_zero]
theorem measure_eq (o) : measure c o = diagonal fun z => if c (z.2.1 0) = o then 1 else 0 := by
  ext z z'
  by_cases h : z = z' <;> simp [measure, h]
theorem measure_keeps : ∑ o, (measure c o)ᴴ * measure c o = 1 := by
  ext z z'
  simp only [measure_eq, diagonal_conjTranspose, diagonal_mul_diagonal, Matrix.sum_apply, diagonal_apply, one_apply]
  by_cases h : z = z'
  · simp only [h, if_true]
    rw [Finset.sum_eq_single (c (z'.2.1 0)) (fun o _ ho => by simp [Ne.symm ho]) fun h => absurd (Finset.mem_univ _) h]
    simp
  · simp [h]
theorem measure_unit (o y) : measure c o *ᵥ unit y = if c y = o then unit y else 0 := by
  funext z
  rw [measure_eq, mulVec_diagonal]
  by_cases h : z = point y
  · subst h; by_cases e : c y = o <;> simp [point, e]
  · by_cases e : c y = o <;> simp [unit, h, e]
theorem born_unit (y) : born (measure c) (unit y) = PMF.pure (c y) := by
  ext o
  rw [born_apply (by convert measure_keeps c) (mass_pos.1 (by rw [mass_unit]; exact one_pos)), measure_unit, mass_unit]
  by_cases e : c y = o
  · simp [e, mass_unit]
  · simp [e, PMF.pure_apply, Ne.symm e]
/-- The reader as a classical program. -/
def plain : Prog (Call X) Call.Reply Unit := .ask .hash fun y => .ask .other fun _ => .ask (.name (pt (c y))) .ret
theorem one_any {B : Type} (i i' : DecidableEq B) : @OfNat.ofNat (Matrix B B ℂ) 1 (@One.toOfNat1 _ (@Matrix.one B ℂ i _ _)) =
    @OfNat.ofNat (Matrix B B ℂ) 1 (@One.toOfNat1 _ (@Matrix.one B ℂ i' _ _)) := by rw [Subsingleton.elim i i']
theorem draw_alike (v : slot.X → slot.V) (y : Val) (h : v () = y) (k : Fin (m + 1) → Prog (Call X) Call.Reply Unit) :
    Alike (.draw (born (measure c) (shift (S := slot) {0} v (reader c pt).start)) k) (k (c y)) := by
  rw [start_eq, shift_unit, born_unit, h]
  exact .sure _ _
theorem cons_one {β : Type} (y : β) (i : Fin (0 + 1)) : (Fin.cons y Fin.elim0 : Fin (0 + 1) → β) i = y := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact j.elim0
theorem reader_alike : Alike ((reader c pt).shadow ()) (plain c pt) :=
  .ask _ fun y => .ask _ fun _ => draw_alike c pt _ y (cons_one y _) fun o => .ask (.name (pt o)) .ret
theorem reader_meets : (reader c pt).Meets (fun x => oracle x && hashed x) (Marked oracle hashed) 1 1 0 :=
  ⟨by rw [start_eq]; exact mass_unit 0, fun _ => ⟨fun _ => ⟨⟨2, rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩,
    le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, (Finset.card_singleton _).le, le_rfl, (measure_keeps c).trans (one_any _ _),
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem chance_alike {Q T : Type} {R : Q → Type} (Γ : HashChain.Game Unit X Val T) (H : Relay R fun _ : Probe X => Val)
    {p p' : Prog Q R Unit} (h : Alike p p') :
    HashChain.chance Γ (fun _ => (fun _ => ()) <$> H.run p) = HashChain.chance Γ fun _ => (fun _ => ()) <$> H.run p' :=
  congrArg (fun m : PMF Bool => (m true).toReal) (Alike.lazy_eq (Alike.bind_right _ fun _ =>
    Alike.bind_left (Alike.serve_left (Alike.fmap (Alike.run H h) _) _ _) _) _ _)

/-! ## Shares -/
theorem share_rare : (unif Val).toOuterMeasure {y | Rare y} = .ofReal (1 / 64) := by
  have e : Fintype.card {y : Val | Rare y} = 2 ^ 20 := by
    exact (Fintype.card_of_finset' (p := {y : Val | Rare y}) (Finset.Iio (⟨2 ^ 20, by norm_num⟩ : Val))
      fun y => Finset.mem_Iio).trans (Fin.card_Iio _)
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, e, Fintype.card_fin, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]
  norm_num
theorem share_one (t : Val) : (unif Val).toOuterMeasure {y | id y = t} ≤ .ofReal (1 / 2 ^ 26) := by
  rw [show {y : Val | id y = t} = {t} from rfl, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin,
    one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num
/-- The mean of a value that reads Rare alone. -/
theorem mean_rare (a b : ℝ≥0∞) : ∑' y, unif Val y * (if Rare y then a else b) = .ofReal (1 / 64) * a + .ofReal (63 / 64) * b := by
  have h1 : ∑' y, unif Val y * (if Rare y then 1 else 0) = .ofReal (1 / 64) := by
    rw [← share_rare, PMF.toOuterMeasure_apply]
    exact tsum_congr fun y => by by_cases h : Rare y <;> simp [h]
  have h2 : ∑' y, unif Val y * (if Rare y then 0 else 1) = .ofReal (63 / 64) := by
    have : ∑' y, unif Val y * (if Rare y then 1 else 0) + ∑' y, unif Val y * (if Rare y then 0 else 1) = 1 := by
      rw [← ENNReal.tsum_add]
      exact (tsum_congr fun y => by by_cases h : Rare y <;> simp [h]).trans (PMF.tsum_coe (unif Val))
    rw [h1] at this
    rw [show (63 / 64 : ℝ) = 1 - 1 / 64 by norm_num, ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact this)
  rw [← h1, ← h2, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  exact tsum_congr fun y => by by_cases h : Rare y <;> simp [h]

/-! ## Numbers -/
theorem root_le {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨hy, h⟩
theorem link_lt : chainBound (sizes 0) (1 / 64) 1 1 1 1 < 1 := by
  simp only [chainBound, sizes, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, mul_one, one_mul, Real.sqrt_one]
  have a : √(1 / 64 : ℝ) ≤ 1 / 8 := root_le (by norm_num) (by norm_num)
  have b : √((1 + 1) * (1 / 2 ^ 26) : ℝ) ≤ 1 / 1000 := root_le (by norm_num) (by norm_num)
  have d : √(2 : ℝ) ≤ 2 := root_le (by norm_num) (by norm_num)
  have a0 := Real.sqrt_nonneg (1 / 64 : ℝ)
  have b0 := Real.sqrt_nonneg ((1 + 1) * (1 / 2 ^ 26) : ℝ)
  have d0 := Real.sqrt_nonneg (2 : ℝ)
  generalize √(1 / 64 : ℝ) = u at *
  generalize √((1 + 1) * (1 / 2 ^ 26) : ℝ) = v at *
  generalize √(2 : ℝ) = w at *
  have A : 2 * (u + w * v) + v ≤ 3 / 10 := by nlinarith
  have A0 : 0 ≤ 2 * (u + w * v) + v := by positivity
  generalize 2 * (u + w * v) + v = s at *
  have e : √(1 / 64 + 2 * s * u) ≤ 1 / 2 := root_le (by norm_num) (by nlinarith)
  nlinarith [Real.sqrt_nonneg (1 / 64 + 2 * s * u)]
theorem sq_lt {x y z b : ℝ} (hx : x ≤ (13 / 100) ^ 2) (hy : y ≤ (1 / 1000) ^ 2) (hz : z ≤ (1 / 1000) ^ 2) {n : ℝ} (h0 : 0 ≤ n)
    (hn : n ≤ 2) (hb : (14 / 100) ^ 2 < b) : (√x + 2 * √y + n * √z) ^ 2 < b := by
  have a := root_le (by norm_num) hx
  have d := root_le (by norm_num) hy
  have e := root_le (by norm_num) hz
  have : n * √z ≤ 2 * (1 / 1000) := mul_le_mul hn e (Real.sqrt_nonneg _) (by norm_num)
  exact (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans_lt hb
theorem closed_lt : closedChainBound 1 (1 / 2 ^ 26) (1 / 64) 1 1 2 1 < 1 / 32 :=
  sq_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
theorem closed_lt' : closedChainBound 0 (1 / 2 ^ 26) (1 / 64) 1 1 1 1 < 127 / 4096 :=
  sq_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end Quantum.ChainWit
