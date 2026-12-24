import Graupel.Proof.GMixFlat
import Graupel.Proof.GMixNonce
import Graupel.Proof.GMixReads
import Graupel.Proof.Games.Dr.Row
open Common
/-! # Graupel: the moment generating function of a coordinate of the nonce

On uniform residues a coordinate of the nonce is a sign times a sum of 20,480 wire values with coefficients 1 and -1.
Each wire value is a sum of four table values at residues of its own, and the sign reads other residues. The tables are
odd and bounded, so the generating function is at most that of a normal law whose variance is a little above the true
one. -/
noncomputable section
namespace Graupel.Luck.ZTail
open Classical Finset Function Real Graupel.Proof.Games Graupel.Proof.Plan
open Graupel.Proof.Games.Stream.Row (mean_unif_restrict)
open scoped ENNReal
set_option synthInstance.maxSize 2048

/-- The mean of a product over a uniform function is the product of the means. -/
theorem mean_unif_pi {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (g : ι → β → ℝ≥0∞) :
    mean (unif (ι → β)) (fun x => ∏ i, g i (x i)) = ∏ i, mean (unif β) (g i) := by
  unfold mean
  simp only [PMF.uniformOfFintype_apply, tsum_fintype]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
theorem ofReal_exp_sum {α : Type} (s : Finset α) (f : α → ℝ) :
    ENNReal.ofReal (exp (∑ k ∈ s, f k)) = ∏ k ∈ s, ENNReal.ofReal (exp (f k)) := by
  rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun k _ => (exp_pos _).le]

/-! ## The tables -/
theorem tables_odd : ∀ φ : ZP, step0 (-φ) = -step0 φ ∧ step1 (-φ) = -step1 φ := by decide +kernel
theorem tables_small : ∀ φ : ZP, |step0 φ| ≤ 202 ∧ |step1 φ| ≤ 202 := by decide +kernel
theorem TA_square : ∑ φ : ZP, step0 φ ^ 2 = 932422 := by decide +kernel
theorem TB_square : ∑ φ : ZP, step1 φ ^ 2 = 5333088 := by decide +kernel
theorem exp_pair {y : ℝ} (h : |y| ≤ 0.07) : exp y + exp (-y) ≤ 2 + (1 + 1 / 400) * y ^ 2 := by
  have z : y ^ 2 ≤ 0.0049 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  have a := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := y ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  have b := cosh_le_exp_half_sq y
  rw [cosh_eq] at b
  nlinarith [sq_nonneg y]
/-- An odd table with small values, at a uniform residue. -/
theorem table_mgf {T : ZP → ℤ} (odd : ∀ φ, T (-φ) = -T φ) (small : ∀ φ, |T φ| ≤ 202) {m : ℤ} (sq : ∑ φ, T φ ^ 2 = m)
    {μ : ℝ} (hμ : |μ| ≤ 1 / 3000) : mean (unif ZP) (fun φ => .ofReal (exp (μ * T φ))) ≤
      .ofReal (exp (μ ^ 2 * (m / 769 * (1 + 1 / 400)) / 2)) := by
  have turn : ∑ φ, exp (-(μ * T φ)) = ∑ φ, exp (μ * T φ) :=
    (sum_congr rfl fun φ _ => by simp [odd]).trans (Equiv.sum_comp (Equiv.neg ZP) fun φ => exp (μ * T φ))
  have pair (φ) : exp (μ * T φ) + exp (-(μ * T φ)) ≤ 2 + (1 + 1 / 400) * μ ^ 2 * (T φ ^ 2 : ℤ) := by
    have : |(T φ : ℝ)| ≤ 202 := by exact_mod_cast small φ
    refine (exp_pair ?_).trans_eq (by push_cast; ring)
    rw [abs_mul]
    exact (mul_le_mul hμ this (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have all := sum_le_sum fun φ (_ : φ ∈ univ) => pair φ
  rw [sum_add_distrib, turn, sum_add_distrib, ← mul_sum, ← Int.cast_sum, sq, sum_const, card_univ, ZMod.card] at all
  have e : mean (unif ZP) (fun φ => .ofReal (exp (μ * T φ))) = .ofReal ((∑ φ, exp (μ * T φ)) / 769) := by
    unfold mean
    simp only [PMF.uniformOfFintype_apply, tsum_fintype]
    rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, ENNReal.ofReal_div_of_pos (by norm_num),
      ZMod.card, ENNReal.div_eq_inv_mul]
    norm_num
  rw [e]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _))
  simp only [nsmul_eq_mul] at all
  push_cast at all
  linarith

/-! ## The sum over the wires -/
abbrev Wires := (Fin 4 × Spot) × Bool × Bool
/-- A wire value from its four residues. -/
def wireOf (f : Wires → ZP) (x : Fin 4 × Spot) : ℤ := ∑ b : Bool × Bool, cond b.2 step1 step0 (f (x, b))
/-- The variance of a coordinate, 20,480 times that of a wire value, with a margin of 1/400. -/
def nonceProxy : ℝ := 20480 * (12531020 / 769) * (1 + 1 / 400)
theorem wires_mgf {c : Fin 4 × Spot → ℤ} (hc : ∀ x, c x ^ 2 = 1) {μ : ℝ} (hμ : |μ| ≤ 1 / 3000) :
    mean (unif (Wires → ZP)) (fun f => .ofReal (exp (μ * (∑ x, c x * wireOf f x : ℤ)))) ≤
      .ofReal (exp (μ ^ 2 * nonceProxy / 2)) := by
  have unit (x) : (μ * c x) ^ 2 = μ ^ 2 := by rw [mul_pow, ← Int.cast_pow, hc]; simp
  have e (f : Wires → ZP) : μ * (∑ x, c x * wireOf f x : ℤ) = ∑ d : Wires, μ * c d.1 * (cond d.2.2 step1 step0 (f d) : ℤ) := by
    symm
    rw [Fintype.sum_prod_type]
    simp only [wireOf]
    push_cast
    simp only [mul_sum, mul_assoc]
  simp only [e, ofReal_exp_sum]
  rw [mean_unif_pi fun (d : Wires) y => ENNReal.ofReal (exp (μ * c d.1 * (cond d.2.2 step1 step0 y : ℤ)))]
  refine (prod_le_prod' (g := fun d : Wires => .ofReal (exp (μ ^ 2 * ((cond d.2.2 5333088 932422 : ℤ) / 769 *
    (1 + 1 / 400)) / 2))) fun d _ => ?_).trans (le_of_eq ?_)
  · have small : |μ * c d.1| ≤ 1 / 3000 := ((sq_eq_sq_iff_abs_eq_abs _ _).1 (unit d.1)).trans_le hμ
    rw [← unit d.1]
    obtain ⟨x, b, _ | _⟩ := d
    · exact table_mgf (fun φ => (tables_odd φ).1) (fun φ => (tables_small φ).1) TA_square small
    · exact table_mgf (fun φ => (tables_odd φ).2) (fun φ => (tables_small φ).2) TB_square small
  · rw [← ofReal_exp_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, cond_true, cond_false, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, nonceProxy]
    congr 2
    push_cast
    ring

/-! ## A coordinate of the nonce -/
abbrev Others := (Spot × Bool) ⊕ ((Fin 2 × Spot) × Fin 3)
/-- The residues of the wires, of the head and of the signs. -/
def read (φ : Residues) (x : Wires ⊕ Others) : ZP := flatten φ (position (layoutOf x))
/-- The sign of wire w at the spot s. -/
def signFrom (g : Others → ZP) (w : Fin 4) (s : Spot) : ℤ :=
  ∏ z, signOf (decide (w.val % 2 = 1)) (g (.inr ((⟨w / 2, by omega⟩, s), z)))
theorem mixed_read (φ : Residues) (w : Fin 4) (s : Spot) : mix (mixInput (blockOf φ)) w s * signs (blockOf φ) w s =
    ∑ x, signFrom (fun y => read φ (.inr y)) w s * mix (point x) w s * wireOf (fun y => read φ (.inl y)) x := by
  have a (x : Fin 4 × Spot) : mixInput (blockOf φ) x.1 x.2 = wireOf (fun y => read φ (.inl y)) x := by
    simp only [mixInput, pv_block, wireOf, Fintype.sum_prod_type, Fintype.sum_bool, read, ← entry_eq, layoutOf, pvAt,
      cond_true, cond_false]
    ring
  have b : signs (blockOf φ) w s = signFrom (fun y => read φ (.inr y)) w s := by
    simp only [signs_block, signFrom, read, ← entry_eq, layoutOf]
  rw [mixed_sum, b, sum_mul]
  exact sum_congr rfl fun x _ => by rw [a]; ring
theorem nonce_mgf (k : Fin 7) (j : Fin 11) (a : Fin 256) {μ : ℝ} (hμ : |μ| ≤ 1 / 3000) :
    mean (unif Residues) (fun φ => .ofReal (exp (μ * nonceCoefficient (blockOf φ) k j a))) ≤ .ofReal (exp (μ ^ 2 * nonceProxy / 2)) := by
  obtain ⟨w, s, e⟩ : ∃ w s, ∀ b, nonceCoefficient b k j a = mix (mixInput b) w s * signs b w s := ⟨_, _, fun _ => rfl⟩
  let G (f : (Wires → ZP) × (Others → ZP)) : ℝ≥0∞ :=
    .ofReal (exp (μ * (∑ x, signFrom f.2 w s * mix (point x) w s * wireOf f.1 x : ℤ)))
  calc _ = mean (unif Residues) fun φ => G (Equiv.sumArrowEquivProdArrow _ _ _ fun x => flatten φ (position (layoutOf x))) := by
        simp only [e, mixed_read]; rfl
    _ = mean (unif ((Wires → ZP) × (Others → ZP))) G :=
        (mean_unif_congr flatten fun v => G (Equiv.sumArrowEquivProdArrow _ _ _ fun x => v (position (layoutOf x)))).trans
          ((mean_unif_restrict ZP _ (position_inj.comp layoutOf_inj) fun v => G (Equiv.sumArrowEquivProdArrow _ _ _ v)).trans
            (mean_unif_congr _ G))
    _ ≤ _ := by
        rw [mean_unif_prod, mean_comm]
        refine mean_le _ fun g _ => wires_mgf (c := fun x => signFrom g w s * mix (point x) w s) (fun x => ?_) hμ
        rw [mul_pow, mixed_sq, mul_one]
        rcases prod_sign fun z => signOf_val _ (g (.inr ((⟨w / 2, by omega⟩, s), z))) with h | h <;>
          rw [signFrom, h] <;> rfl
end Graupel.Luck.ZTail
