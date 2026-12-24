import EarnedProperties.Witness.CountsClaims
import EarnedProperties.Proof.LedgerRuns
import RimeCapped.Witness.Ledger
import RimeCapped.Witness.RowsAdmitFlat
/-! # The ledger is filled, and it is needed -/
noncomputable section
namespace EarnedProperties.Wit
open Classical Finset Function Relation Common RimeCapped Row RimeCapped.Wit
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

/-- The rows of a Hadamard matrix, cut to 49 places. -/
def sgn (s d : ℕ) : ℤ := ∏ b ∈ range 6, if s.testBit b && d.testBit b then -1 else 1
def had (s : Fin 64) : Challenge := fun d => if d.val < 49 then sgn s d else 0
theorem orth : ∀ d < 49, ∀ d' < 49, ∑ s : Fin 64, sgn s d * sgn s d' = if d = d' then 64 else 0 := by decide +kernel
theorem had_ball : ∀ s, had s ∈ Ball := fun s => mem_ball.2 (by revert s; decide +kernel)
theorem had_orth (d d' : Fin 256) : ∑ s, (had s d : ℝ) * had s d' = if d = d' ∧ d.val < 49 then 64 else 0 := by
  by_cases a : d.val < 49
  · by_cases b : d'.val < 49
    · have := orth d a d' b
      simp only [had, a, b, if_true, and_true, Fin.ext_iff]
      exact_mod_cast this
    · rw [if_neg fun e : d = d' ∧ _ => b (e.1 ▸ a)]; simp [had, b]
  · simp [had, a]
variable {n : ℕ}
theorem had_at (v : Vec n ℝ) (j : Fin n) (k : Fin 256) :
    ∑ s, scale (had s) v (finProdFinEquiv (j, k)) ^ 2 = 64 * ∑ e, if (k - e).val < 49 then v (finProdFinEquiv (j, e)) ^ 2 else 0 := by
  let σ (e : Fin 256) : ℝ := if e ≤ k then 1 else -1
  have e1 (s) : scale (had s) v (finProdFinEquiv (j, k)) = ∑ e, had s (k - e) * (σ e * v (finProdFinEquiv (j, e))) := by
    simp only [scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair, σ]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  simp only [e1, sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  have e2 (e' : Fin 256) : ∑ s, had s (k - e) * (σ e * v (finProdFinEquiv (j, e))) * (had s (k - e') * (σ e' * v (finProdFinEquiv (j, e')))) =
      (if e = e' ∧ (k - e).val < 49 then 64 else 0) * (σ e * v (finProdFinEquiv (j, e)) * (σ e' * v (finProdFinEquiv (j, e')))) := by
    have := had_orth (k - e) (k - e')
    simp only [sub_right_inj] at this
    rw [← this, sum_mul]
    exact sum_congr rfl fun s _ => by ring
  simp only [e2]
  rw [sum_eq_single e (fun e' _ h => by rw [if_neg fun z => h z.1.symm, zero_mul]) (by simp)]
  simp only [true_and, σ]
  split_ifs <;> ring
theorem window (e : Fin 256) : ∑ k : Fin 256, (if (k - e).val < 49 then (1 : ℝ) else 0) = 49 := by
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [sum_boole, show #{k : Fin 256 | k.val < 49} = 49 by decide +kernel]; norm_num
theorem had_energy (v : Vec n ℝ) : ∑ s, energy (scale (had s) v) = 64 * 49 * energy v := by
  simp only [energy_pairs]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [had_at]
  rw [← mul_sum, sum_comm, mul_assoc, mul_sum _ _ 49]
  refine congrArg _ (sum_congr rfl fun e _ => ?_)
  rw [← window e, sum_mul]
  exact sum_congr rfl fun k _ => by split_ifs <;> simp
/-- Thirty-two sets of 40 places in each polynomial. Each place lies in five of them. -/
def turned (t : Fin 32) : Finset Place := {p | (p.modNat.val + 8 * t.val) % 256 < 40}
theorem forty : ∀ (t : Fin 32) (r : Fin 6), #{p ∈ turned t | p.divNat = r} = 40 := by decide +kernel
theorem five : ∀ k : Fin 256, #{t : Fin 32 | (k.val + 8 * t.val) % 256 < 40} = 5 := by decide +kernel

def ρ₁ : Row := one.row (Any.Wit.widest one)
def turn (t : Fin 32) : Places ρ₁.m := ⟨turned t, forty t⟩
theorem values : ρ₁.V1 = 2 ^ 40 / 263 ∧ ρ₁.VA = 2 ^ 40 / 2545 ∧ ρ₁.VB = 2 ^ 40 / 16829 ∧ ρ₁.υ1 = 931 / 1024 ∧ ρ₁.υ2 = 460 / 1024 ∧ ρ₁.η = 1 / 4 ∧ ρ₁.P = 490 ∧
    ρ₁.pool1 = (931 / 1024) ^ 2 * 263 * 14240000000 / 2 ^ 48 ∧ ρ₁.pool2 = (460 / 1024) ^ 2 * 269270000000 / 2 ^ 40 ∧
    (one.variance one.X1 : ℝ) = 356990000 / 2 ^ 20 ∧ (one.variance one.X2 : ℝ) = 5859800 / 2 ^ 20 := by
  have e : one.b1 = 263 ∧ one.bA = 2545 ∧ one.bB = 16829 ∧ one.f1 = 93 ∧ one.f2 = 564 ∧ one.B1 = 14240000000 ∧ one.B2 = 269270000000 ∧
    one.variance one.X1 = 356990000 / 2 ^ 20 ∧ one.variance one.X2 = 5859800 / 2 ^ 20 := by decide +kernel
  obtain ⟨a, b, c, d, e, f, g, h, i⟩ := e
  simp only [ρ₁, a, b, c, d, e, f, g, h, i]
  norm_num
theorem sizes : ρ₁.Q = 1129000 ∧ ρ₁.Qa = 1752000 ∧ ρ₁.K = 1 ∧ ρ₁.ns = 1 := by decide +kernel
theorem ledgered : ρ₁.Ledgered := by
  obtain ⟨a, b, c, d, e, f, g, h, i, -⟩ := values
  unfold Row.Ledgered
  rw [a, b, c, d, e, f, g, h, i]; norm_num
theorem turn_var (p : Place) : ∑ t, 1 / var (ρ := ρ₁) (turn t) p = 152860 / 2 ^ 40 := by
  obtain ⟨-, b, c, -⟩ := values
  have e (t) : 1 / var (ρ := ρ₁) (turn t) p = 2545 / 2 ^ 40 + if (p.modNat.val + 8 * t.val) % 256 < 40 then 14284 / 2 ^ 40 else 0 := by
    simp only [var, turn, turned, mem_filter, mem_univ, true_and, b, c]
    split_ifs <;> norm_num
  simp only [e]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, five]; norm_num
def family : List (Places ρ₁.m × Challenge) := (univ : Finset (Fin 32 × Fin 64)).toList.map fun x => (turn x.1, had x.2)
theorem family_sum (f : Places ρ₁.m × Challenge → ℝ) :
    ((List.replicate 552 family).flatten.map f).sum = 552 * ∑ t, ∑ s, f (turn t, had s) := by
  rw [List.map_flatten, List.sum_flatten, List.map_replicate, List.map_replicate, List.sum_replicate, family, List.map_map, sum_map_toList,
    Fintype.sum_prod_type, nsmul_eq_mul]
  rfl
theorem full : ∃ b : Books ρ₁, b.Holds 0 ∧ ρ₁.Q ≤ b.charged.length ∧ ∀ y ∈ b.charged, y.2 ∈ Ball ∧ (49 : ℝ) ≤ ∑ k, (y.2 k : ℝ) ^ 2 := by
  obtain ⟨a, -, -, d, e, -, -, h, i, -⟩ := values
  refine ⟨⟨0, 0, 0, ∅, (List.replicate 552 family).flatten⟩, ⟨fun v => ?_, fun v => ?_⟩, ?_, fun y hy => ?_⟩
  · simp only [family_sum, card_empty, Nat.cast_zero, add_zero, zero_mul, ← sum_div, ← mul_sum, had_energy, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [a, d, h]
    nlinarith [energy_nonneg v]
  · have k : ∑ t, ∑ s, ∑ p, scale (had s) v p ^ 2 / var (ρ := ρ₁) (turn t) p = 152860 / 2 ^ 40 * (64 * 49 * energy v) := by
      rw [sum_comm, ← had_energy, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm, energy, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [← turn_var p, sum_mul]
      exact sum_congr rfl fun t _ => by ring
    simp only [family_sum, card_empty, Nat.cast_zero, add_zero, zero_mul, ← mul_sum, k]
    rw [e, i]
    nlinarith [energy_nonneg v]
  · rw [sizes.1]; simp [family]
  · obtain ⟨l, hl, hy⟩ := List.mem_flatten.1 hy
    obtain rfl := List.eq_of_mem_replicate hl
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨had_ball _, Leak.ball_energy (had_ball _)⟩
theorem stepped (n : ℕ) (hn : n ≤ 30000) : ∃ b : Books ρ₁, ReflTransGen Books.Step .empty b ∧ b.att = n ∧ b.res = n ∧ b.slots = ∅ ∧
    b.charged = List.replicate n (turn 0, flat) := by
  induction n with
  | zero => exact ⟨.empty, .refl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨b, s, e1, e2, e3, e4⟩ := ih (by omega)
    obtain ⟨a, -, c, d, e, f, g, h, i, -⟩ := values
    obtain ⟨q1, q2, q3, q4⟩ := sizes
    have n' : (n : ℝ) ≤ 30000 := by exact_mod_cast (by omega : n ≤ 30000)
    have p : Peak ρ₁.P flat := g ▸ flat_peak
    have H : b.Holds ρ₁.ns := by
      refine ⟨fun v => ?_, fun v => ?_⟩
      · rw [e4, e3, q4, List.map_replicate, List.sum_replicate, nsmul_eq_mul, Books.reserve1, a, d, f, g, h]
        have := flat_peak.lift v; have z := energy_nonneg v; have y := energy_nonneg (scale flat v)
        have := mul_le_mul n' this y (by norm_num)
        simp only [card_empty, Nat.cast_zero, Nat.cast_one]
        nlinarith
      · have k : ∑ p, scale flat v p ^ 2 / var (ρ := ρ₁) (turn 0) p ≤ 490 * energy v / (2 ^ 40 / 16829) := by
          refine le_trans ?_ (div_le_div_of_nonneg_right (flat_peak.lift v) (by norm_num))
          rw [energy, sum_div]
          exact sum_le_sum fun p _ => div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (c ▸ ledgered.le_var _ p)
        have k0 : 0 ≤ ∑ p, scale flat v p ^ 2 / var (ρ := ρ₁) (turn 0) p :=
          sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (ledgered.2.1.le.trans (ledgered.le_var _ p))
        rw [e4, e3, q4, List.map_replicate, List.sum_replicate, nsmul_eq_mul, Books.reserve2, c, e, f, g, i]
        have z := energy_nonneg v
        have := mul_le_mul n' k k0 (by norm_num)
        simp only [card_empty, Nat.cast_zero, Nat.cast_one]
        nlinarith
    refine ⟨((b.opened ρ₁.ns).drawn ρ₁.K).answered b.next (turn 0) flat, (s.tail (.open b (by omega) H)).tail
      (.answer _ _ _ _ ⟨show b.res < _ by omega, next_mem q4.ge _ _⟩ p), show b.att + ρ₁.K = _ by omega, congrArg (· + 1) e2, ?_, congrArg (_ :: ·) e4⟩
    simp [Books.answered, Books.drawn, Books.opened, e3, q4]
theorem filled : Filled := by
  obtain ⟨a, b, -, d, e, -, -, h, i, j, k⟩ := values
  obtain ⟨s, r, -, c, -⟩ := stepped 30000 le_rfl
  show ρ₁.Ledgered ∧ 0 < ρ₁.υ1 ∧ 0 < ρ₁.υ2 ∧ _ ∧ ρ₁.V1 / (3 * ρ₁.Q * 49 * kept _ (3 * ρ₁.pool1)) < _ ∧ ρ₁.VA / (3 * ρ₁.Q * 49 * kept _ (3 * ρ₁.pool2)) < _ ∧ _
  refine ⟨ledgered, by rw [d]; norm_num, by rw [e]; norm_num, full, ?_, ?_, s, r, c⟩
  · rw [a, h, j, sizes.1, kept, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [b, i, k, sizes.1, kept, Real.sq_sqrt (by norm_num)]; norm_num
theorem unkept : Unkept := by
  obtain ⟨a, -, -, d, -, -, g, -, -, j, -⟩ := values
  obtain ⟨q1, q2, q3, q4⟩ := sizes
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, -⟩ := ledgered
  unfold Unkept
  intro ρ
  obtain ⟨b, s, -, -, e⟩ := unledgered_run (ρ := ρ) (I := turn 0) (c := flat) (show Peak ρ₁.P flat from g ▸ flat_peak) q4.ge ρ.Q
    (show ρ₁.Q * ρ₁.K ≤ ρ₁.Qa by rw [q1, q2, q3]; norm_num) le_rfl
  refine ⟨⟨l1, l2, l3, l4, l5, l6, l7, le_rfl, le_rfl⟩, b, s, by rw [e, List.length_replicate], fun y hy => ?_, fun z => ?_⟩
  · rw [e] at hy; rw [List.eq_of_mem_replicate hy]; exact Leak.ball_energy flat_ball
  · have z : ρ₁.υ1 ^ 2 < ρ₁.V1 / ((3 : ℕ) * ρ₁.Q * 49 * kept √(one.variance one.X1) ((3 : ℕ) * 0)) := z.1
    rw [a, d, j, q1, kept, Real.sq_sqrt (by norm_num)] at z
    norm_num at z
end EarnedProperties.Wit
