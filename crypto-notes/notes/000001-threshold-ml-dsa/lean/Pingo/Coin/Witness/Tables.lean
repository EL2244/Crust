import Pingo.Coin.Proof.Ripple

/-! # The tables and the rows: values and controls

The coin takes its least and its largest values on explicit bits. A table with one threshold moved by one unit misses the
bound `ε`, the bound cannot be cut to `2⁻⁴³`, and a row with one derived number moved by one misses its formula. -/
noncomputable section
namespace Pingo.Coin.Witness
open Common Finset Classical Pingo.Coin.Proof
open scoped ENNReal

/-- The first row: 5 of 5 on a ramp key, with three active signers. -/
def first : Row :=
  ⟨.ramp, 5, 5, 2, 3, 115000, 20250, 658, 107, 12, 398162, 396, 2612, 5376, 7374370726287385786, 14323120023788740558, 50⟩

lemma first_mem : first ∈ rows := by decide +kernel

/-- The bits that give the digit 0 in both tables. -/
def zeros : DigitBits := (fun _ => false, fun _ => false)
/-- The bits that name the cell 15 and have their first zero at once, so that both tables keep the cell. -/
def tops : DigitBits := (fun _ => true, fun _ => false)

/-- The coin is 0 on zeros, it is `256 · 11 + 255` at the longest chain with a zero, and it is far + 255 at most. -/
theorem coin_values : first.coin ((zeros, zeros), fun _ => false) = 0 ∧
    first.coin ((tops, tops), fun i => decide (i.val < 11)) = 3071 ∧ first.coin ((tops, tops), fun _ => true) = 5631 := by
  decide +kernel

/-- The table `t` with the threshold of the cell `c` moved up or down by one unit. -/
def moved (t : Table) (c : Fin 16) (up : Bool) : Table :=
  ⟨fun x => if x = c then (if up then t.th x + 1 else t.th x - 1) else t.th x, t.al⟩

/-- Some mass of the two digits lies off the geometric mass by more than the factor `1 ± u`. -/
def Misses (u : ℚ) (t₀ t₁ : Table) : Prop := ∃ J₁ J₀ : Fin 16,
  (t₁.mass J₁ * t₀.mass J₀ / 2 ^ 95 : ℚ) < (1 - u) * ((1 - rhoHi) * rhoLo ^ (16 * J₁.val + J₀.val)) ∨
    (1 + u) * ((1 - rhoLo) * rhoHi ^ (16 * J₁.val + J₀.val)) < t₁.mass J₁ * t₀.mass J₀ / 2 ^ 95

lemma off_of_misses {u : ℚ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ u) (h2 : (u : ℝ) ≤ 1) {t₀ t₁ : Table} (h₀ : ∀ c, t₀.th c < 2 ^ 43)
    (h₁ : ∀ c, t₁.th c < 2 ^ 43) (h : Misses u t₀ t₁) :
    ¬ ∀ e : ℤ, ENNReal.ofReal ((1 - x) * geometric e) ≤ continued t₀ t₁ Set.univ e ∧
      continued t₀ t₁ Set.univ e ≤ ENNReal.ofReal ((1 + x) * geometric e) := by
  intro hn
  obtain ⟨J₁, J₀, h⟩ := h
  obtain ⟨a, b⟩ := hn (256 * 0 + (16 * J₁.val + J₀.val : ℕ))
  obtain ⟨g1, g2⟩ := geometric_mem (16 * J₁.val + J₀.val)
  have g0 : 0 ≤ (1 - rho) * rho ^ (16 * J₁.val + J₀.val) := (mul_pos (sub_pos.2 rho_lt_one) (pow_pos rho_pos _)).le
  have g3 : 0 ≤ (1 - (rhoHi : ℝ)) * rhoLo ^ (16 * J₁.val + J₀.val) :=
    (mul_pos (sub_pos.2 rhoHi_lt_one) (pow_pos rhoLo_pos _)).le
  rw [continued_real h₀ h₁, geometric_step, neg_zero, zpow_zero, one_mul, one_mul] at a b
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at a
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at b
  rcases h with h | h
  · have h' := (Rat.cast_lt (K := ℝ)).2 h
    push_cast at h'
    exact (h'.trans_le (mul_le_mul (by linarith) g1 g3 (by linarith))).not_ge a
  · have h' := (Rat.cast_lt (K := ℝ)).2 h
    push_cast at h'
    exact ((mul_le_mul (by linarith) g2 g0 (by linarith)).trans_lt h').not_ge b

lemma moved_checks : ∀ c : Fin 16, c ≠ 0 → ∀ up : Bool,
    (∀ x, (moved low c up).th x < 2 ^ 43) ∧ Misses epsHi (moved low c up) high := by
  unfold Misses
  decide +kernel

/-- **Control.** Move any one threshold of the low table that is not zero by one unit, up or down. The masses then miss
the bound `ε`. -/
theorem moved_misses (c : Fin 16) (hc : c ≠ 0) (up : Bool) : ¬ Near (moved low c up) high :=
  off_of_misses eps_pos.le le_epsHi (by exact_mod_cast (by decide +kernel : epsHi ≤ 1)) (moved_checks c hc up).1 high_lt
    (moved_checks c hc up).2

/-- **Control.** The printed tables do not meet the bound `2⁻⁴³`, so `ε` is sharp within 0.3 bit. -/
theorem eps_sharp : ¬ ∀ e : ℤ, ENNReal.ofReal ((1 - 1 / 2 ^ 43) * geometric e) ≤ coinInf e ∧
    coinInf e ≤ ENNReal.ofReal ((1 + 1 / 2 ^ 43) * geometric e) :=
  off_of_misses (u := 1 / 2 ^ 43) (by positivity) (by push_cast; rfl) (by push_cast; norm_num) low_lt high_lt
    (by unfold Misses; decide +kernel)

/-- **Control.** A threshold must lie below `2^n`: the rule never keeps on the threshold `2^n`, whose low `n` bits are zeros. -/
theorem threshold_bound_needed : (unif (Fin 1 → Bool)).map (keeps 2) true ≠ (2 : ℕ) / 2 ^ 1 := by
  have z : (unif (Fin 1 → Bool)).map (keeps 2) true = 0 := by
    rw [map_apply_mean, mean_ind_eq_zero]
    exact fun r _ => (by decide +kernel : ∀ r : Fin 1 → Bool, ¬ keeps 2 r = true) r
  rw [z]
  exact (ENNReal.div_pos (by simp) (by simp)).ne

/-- **Control.** Each derived number is fixed by its formula: with one of them moved by one, the first row misses. -/
theorem values_fixed : ¬ ({first with Bt := 398163} : Row).Values ∧ ¬ ({first with v0 := 395} : Row).Values ∧
    ¬ ({first with v1 := 2613} : Row).Values ∧ ¬ ({first with far := 5632} : Row).Values ∧
    ¬ ({first with half := 7374370726287385787} : Row).Values ∧
    ¬ ({first with theta := 14323120023788740557} : Row).Values ∧ ¬ ({first with extra := 51} : Row).Values := by
  have v := rowValues first first_mem
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.Bt.trans v.Bt.symm) (by decide +kernel)
  · exact absurd (h.v0.trans v.v0.symm) (by decide +kernel)
  · exact absurd (h.v1.trans v.v1.symm) (by decide +kernel)
  · exact absurd h.far (by decide +kernel)
  · exact absurd (h.half.trans v.half.symm) (by decide +kernel)
  · exact absurd (h.theta.trans v.theta.symm) (by decide +kernel)
  · exact absurd (h.extra.2.unique v.extra.2) (by decide +kernel)

end Pingo.Coin.Witness
