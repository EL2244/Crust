import LowerBounds.Bytes.Spectral.Proof.Numbers
/-! # Witness and control

On the integers, with a key part in `{0, 1}` and a nonce in `{0, 1}`, the response 1 is shown with chance `1/2` under both
keys, so the simulation is exact with one output. The bound at `ν = 1` reads `(1/2)^2 ≤ 1 · (1/2) · (1/2)`, an equality. If
the key part acts trivially, the bound fails, so `c` must be one to one. -/
noncomputable section
namespace LowerBounds.Bytes.Spectral.Witness
open Common Classical Finset
open scoped ENNReal

/-- A fair bit. -/
def bit : PMF ℤ := (unif Bool).map fun b => if b then 1 else 0
theorem mean_bit (g : ℤ → ℝ≥0∞) : mean bit g = (g 1 + g 0) / 2 := by simp [bit, mean_unif]
theorem bit_apply (z : ℤ) : bit z = (ind (1 = z) + ind (0 = z)) / 2 := by rw [← mean_ind_eq, mean_bit]
theorem half (a : ℝ≥0∞) : (a + a) / 2 = a := by rw [ENNReal.add_div, ENNReal.add_halves]
theorem returns_bit : returns bit 1 = 1 / 2 := by
  have d : draws bit 1 = bit := ext_mean fun g => by
    simp only [draws, each_succ, each_zero, mean_map, mean_bind', mean_pure']; simp
  rw [returns, ← mean_ind, d]
  simp only [mean_bind, mean_map, mean_bit]
  simp [ind, half]

/-- The attempt passes when the response is 1. -/
def small : Attempt Unit ℤ ℤ where
  view := pure ()
  key _ := bit
  nonce _ := bit
  base _ := 0
  act _ := .id ℤ
  pass _ u y := ind (y + u = 1)
  keep _ u y := ind (y + u = 1)
  outs _ := {1}
  pass_le _ _ _ := le_rfl
  keep_le _ _ _ := ind_le_one _
  lands _ u y h := by simpa using by_contra fun e => h (ind_neg e)

/-- The premises hold with no error, and the bound is met with equality. -/
theorem met : small.rate = 1 / 2 ∧ small.error (fun _ z => ind (z = 1) / 2) = 0 ∧
    (1 * (small.rate - 0)) ^ (2 * 1) = (1 : ℕ) * returns bit 1 * small.rate ^ 1 := by
  have r : small.rate = 1 / 2 := by simp [Attempt.rate, small, mean_bit, ind, half]
  refine ⟨r, ?_, by rw [r, returns_bit]; simp [sq]⟩
  have s : ∀ u, u = 1 ∨ u = 0 → ∀ z, small.shown () u z = ind (z = 1) / 2 := fun u hu z => by
    by_cases e : z = 1
    · rcases hu with rfl | rfl <;> simp [Attempt.shown, small, bit_apply, ind, e]
    · simp [Attempt.shown, small, ind, e]
  show mean (pure ()) (fun v => mean bit _) = 0
  simp [mean_bit, s 1 (.inl rfl), s 0 (.inr rfl)]

/-- Control: with `c = 0` a fixed nonce is shown under every key, and the core inequality fails. -/
theorem injective_needed : (∀ u z : ℤ, ind (z = 0) ≤ (PMF.pure 0 : PMF ℤ) (z - (0 : ℤ →+ ℤ) u)) ∧
    ¬ mean bit (fun _ => ∑ z ∈ ({0} : Finset ℤ), min (ind (z = 0)) (ind (z = 0))) ^ (2 * 1) ≤
      #({0} : Finset ℤ) * returns bit 1 * (∑ z ∈ ({0} : Finset ℤ), ind (z = 0)) ^ 1 := by
  refine ⟨fun u z => by simp [ind, PMF.pure_apply], ?_⟩
  rw [returns_bit]; simp

/-- No nonce and no rejection: the response is the hidden bit itself. -/
def bare : Attempt Unit ℤ ℤ where
  view := pure ()
  key _ := bit
  nonce _ := pure 0
  base _ := 0
  act _ := .id ℤ
  pass _ u y := ind (y + u = 0 ∨ y + u = 1)
  keep _ _ _ := 1
  outs _ := {0, 1}
  pass_le _ _ _ := ind_le_one _
  keep_le _ _ _ := le_rfl
  lands _ u y h := by simpa using by_contra fun e => h (ind_neg e)

/-- Control: with two outputs the attempt always passes, and the bound with no error fails at `ν = 2`. So no simulation
that is free of the key fits this attempt. -/
theorem simulation_needed : ¬ (1 * (bare.rate - 0)) ^ (2 * 2) ≤ (2 : ℕ) * returns bit 2 * bare.rate ^ 2 := by
  have r : bare.rate = 1 := by simp [Attempt.rate, bare, mean_bit, ind, half]
  have d : ∀ g, mean (draws bit 2) g = mean bit fun a => mean bit fun b => g (a + b) := fun g => by
    simp only [draws, each_succ, each_zero, mean_map, mean_bind', mean_pure']; simp
  have k : (returns bit 2).toReal = 3 / 8 := by
    rw [returns, ← mean_ind]
    simp only [mean_bind, mean_map, d, mean_bit]
    simp (disch := finiteness) [ind, ENNReal.toReal_add, ENNReal.toReal_div]
    norm_num
  intro h
  have t : returns bit 2 ≠ ⊤ := fun e => by rw [e] at k; norm_num at k
  have := ENNReal.toReal_mono (by rw [r]; finiteness) h
  rw [r] at this
  simp [k] at this
  norm_num at this

end LowerBounds.Bytes.Spectral.Witness
