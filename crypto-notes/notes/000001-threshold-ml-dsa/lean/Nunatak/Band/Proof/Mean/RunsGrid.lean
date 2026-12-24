import Nunatak.Band.Proof.Mean.Runs
import Common.Regularity.Proof.WindowsFew
/-! # The mean of a part over a range of slot counts, with exponents on a grid

For s slots the exponents are j/d and (j+1)/d with j = ⌊256 d / s⌋, so j may change inside the range. The power sums at
the points j/d of the grid are bounded by whole numbers over one denominator D, and one check for each s, on whole numbers,
compares the bound with the exact binomial coefficient C(256, s) = 256!/(s! (256 - s)!). -/
noncomputable section
namespace Nunatak.Band.Mean
open Classical Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators
attribute [local irreducible] total

/-- The point of the grid below 256 d / s. -/
def gridJ (d s : ℕ) : ℕ := 256 * d / s

/-- The product of the bounds on the power sums over the s places of a run, in units of 1/D on each place. -/
def gridProd (d s : ℕ) (T : ℕ → ℕ) : ℕ :=
  T (gridJ d s) ^ ((gridJ d s + 1) * s - 256 * d) * T (gridJ d s + 1) ^ (256 * d - gridJ d s * s)

/-- The check for each number of slots s from lo to hi, on whole numbers. -/
def FitsGrid (d lo hi D E : ℕ) (TY TW : ℕ → ℕ) : Bool :=
  (List.range' lo (hi + 1 - lo)).all fun s => decide (gridProd d s TY ^ 5 * gridProd d s TW ^ 6 *
    Nat.descFactorial 256 s * 2 ^ E ≤ 8380417 ^ (5 * s) * D ^ (11 * s) * Nat.factorial s)

theorem fitsGrid_of {d lo hi D E : ℕ} {TY TW : ℕ → ℕ} (h : FitsGrid d lo hi D E TY TW = true) {s : ℕ}
    (h1 : lo ≤ s) (h2 : s ≤ hi) : gridProd d s TY ^ 5 * gridProd d s TW ^ 6 * Nat.descFactorial 256 s * 2 ^ E ≤
      8380417 ^ (5 * s) * D ^ (11 * s) * Nat.factorial s := by
  unfold FitsGrid at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h s (List.mem_range'_1.2 ⟨h1, by omega⟩))

theorem gridJ_le {d s : ℕ} : gridJ d s * s ≤ 256 * d := Nat.div_mul_le_self _ _

theorem le_gridJ {d s : ℕ} (s0 : 0 < s) : 256 * d ≤ (gridJ d s + 1) * s := by
  have := Nat.lt_div_mul_add (a := 256 * d) s0
  rw [add_mul, one_mul]
  exact this.le

/-- The bound on the sum over the ideal of s slots, from bounds on the power sums at the grid. -/
theorem total_le_gridProd {psi : Fq → ℝ} (hs : ∀ x, 0 ≤ psi x) (J : Finset (Fin 256)) {d D : ℕ} (d0 : 0 < d)
    (s0 : 0 < #J) {T : ℕ → ℕ}
    (hT : ∀ j, gridJ d #J ≤ j → j ≤ gridJ d #J + 1 → powerR psi (j / d) ≤ T j / D) :
    total psi J ≤ gridProd d #J T / D ^ #J := by
  have h1 := gridJ_le (d := d) (s := #J)
  have h2 := le_gridJ (d := d) s0
  refine (total_le_grid hs J d0 h1 h2).trans ?_
  have p0 := powerR_nonneg hs
  have a := hT _ le_rfl (by omega)
  have b := hT (gridJ d #J + 1) (by omega) le_rfl
  refine (mul_le_mul (pow_le_pow_left₀ (p0 _) a _) (pow_le_pow_left₀ (p0 _) b _) (pow_nonneg (p0 _) _)
    (pow_nonneg ((p0 _).trans a) _)).trans_eq ?_
  have e : ((gridJ d #J + 1) * #J - 256 * d) + (256 * d - gridJ d #J * #J) = #J := by
    rw [add_mul, one_mul] at h2 ⊢; omega
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, e, gridProd]
  push_cast
  rfl

/-- The mean of the part over slot counts lo to hi, when the check for each s passes. -/
theorem mean_grid (P : PartMean) {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {d lo hi D E : ℕ}
    (TY TW : ℕ → ℕ) (d0 : 0 < d) (D0 : 0 < D) (lo0 : 0 < lo)
    (bY : ∀ j, gridJ d hi ≤ j → j ≤ gridJ d lo + 1 → powerR psiY (j / d) ≤ TY j / D)
    (bW : ∀ j, gridJ d hi ≤ j → j ≤ gridJ d lo + 1 → powerR psiW (j / d) ≤ TW j / D)
    (fits : FitsGrid d lo hi D E TY TW = true) :
    𝔼 A, part lo hi psiY psiW A ≤ (hi + 1 - lo : ℕ) / 2 ^ E := by
  refine (P lo hi psiY psiW (fun s => 1 / (Nat.choose 256 s * 2 ^ E)) hY hW lo0 fun J ha hb => ?_).trans ?_
  · have s0 : 0 < #J := lo0.trans_le ha
    have s256 : #J ≤ 256 := (card_le_univ J).trans_eq (Fintype.card_fin 256)
    have m1 : gridJ d hi ≤ gridJ d #J := Nat.div_le_div_left hb s0
    have m2 : gridJ d #J ≤ gridJ d lo := Nat.div_le_div_left ha lo0
    have tY := total_le_gridProd (fun x => (hY.2 x).1) J (D := D) d0 s0 (T := TY) fun j a b => bY j (by omega) (by omega)
    have tW := total_le_gridProd (fun x => (hW.2 x).1) J (D := D) d0 s0 (T := TW) fun j a b => bW j (by omega) (by omega)
    refine (both_le hY hW tY tW).trans ?_
    have f := fitsGrid_of fits ha hb
    rw [Nat.descFactorial_eq_factorial_mul_choose] at f
    have c0 : 0 < Nat.choose 256 #J := Nat.choose_pos s256
    have f' : ((gridProd d #J TY : ℝ) ^ 5 * gridProd d #J TW ^ 6) * (Nat.choose 256 #J * 2 ^ E) ≤
        8380417 ^ (5 * #J) * D ^ (11 * #J) := by
      have k : (gridProd d #J TY ^ 5 * gridProd d #J TW ^ 6) * (Nat.choose 256 #J * 2 ^ E) * Nat.factorial #J ≤
          8380417 ^ (5 * #J) * D ^ (11 * #J) * Nat.factorial #J := by
        refine le_of_eq_of_le ?_ f; ring
      exact_mod_cast Nat.le_of_mul_le_mul_right k (Nat.factorial_pos _)
    have eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
    have Dp : (0 : ℝ) < D := by exact_mod_cast D0
    have Cp : (0 : ℝ) < Nat.choose 256 #J * 2 ^ E := mul_pos (by exact_mod_cast c0) (by positivity)
    rw [eq, le_div_iff₀ Cp]
    generalize (gridProd d #J TY : ℝ) = X at *
    generalize (gridProd d #J TW : ℝ) = Y at *
    rw [show (X / D ^ #J / 8380417 ^ #J) ^ 5 * (Y / D ^ #J) ^ 6 * (Nat.choose 256 #J * 2 ^ E) =
      X ^ 5 * Y ^ 6 * (Nat.choose 256 #J * 2 ^ E) / (8380417 ^ (5 * #J) * D ^ (11 * #J)) by
        rw [mul_comm 5, mul_comm 11, pow_mul, pow_mul]; field_simp]
    exact div_le_one_of_le₀ f' (by positivity)
  · refine (sum_le_card_nsmul _ _ (1 / 2 ^ E) fun s _ => ?_).trans_eq (by rw [Nat.card_Icc, nsmul_eq_mul]; ring)
    rcases Nat.eq_zero_or_pos (Nat.choose 256 s) with h | h
    · rw [h]; simp
    · have : (0 : ℝ) < Nat.choose 256 s := by exact_mod_cast h
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

end Nunatak.Band.Mean
