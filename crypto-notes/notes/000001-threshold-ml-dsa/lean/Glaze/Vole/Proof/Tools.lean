import Glaze.Vole.Statement.Check
import Common.Tools.Mean
/-! # Uniform draws under maps -/
noncomputable section
namespace Glaze.Vole
open Common Finset Function
open scoped Classical ENNReal

theorem chance_eq {α : Type} (p : PMF α) (E : α → Prop) : chance p E = (mean p fun a => ind (E a)).toReal := by rw [mean_ind]; rfl
theorem chance_le {α : Type} {p : PMF α} {E : α → Prop} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : mean p (fun a => ind (E a)) ≤ c) : chance p E ≤ c.toReal :=
  (chance_eq p E).trans_le (ENNReal.toReal_mono hc h)
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
theorem mean_hom (φ : A →+ B) (h : Surjective φ) (g : B → ℝ≥0∞) : mean (unif A) (fun a => g (φ a)) = mean (unif B) g := by
  have shift (b : B) : mean (unif A) (fun a => g (φ a)) = mean (unif A) fun a => g (φ a + b) := by
    obtain ⟨a₀, rfl⟩ := h b
    rw [← mean_unif_equiv (Equiv.addRight a₀)]; simp only [Equiv.coe_addRight, map_add]
  rw [← mean_const (unif B) (mean (unif A) fun a => g (φ a)), mean_congr _ fun b _ => shift b, mean_comm]
  exact (mean_congr _ fun a _ => mean_unif_equiv (Equiv.addLeft (φ a)) g).trans (mean_const _ _)
theorem mean_hom_add (φ : A →+ B) (h : Surjective φ) (b : B) (g : B → ℝ≥0∞) : mean (unif A) (fun a => g (φ a + b)) = mean (unif B) g :=
  (mean_hom φ h fun y => g (y + b)).trans (mean_unif_equiv (Equiv.addRight b) g)
theorem mean_hom_eq (φ : A →+ B) (h : Surjective φ) (b : B) : mean (unif A) (fun a => ind (φ a = b)) = (Fintype.card B : ℝ≥0∞)⁻¹ :=
  (mean_hom φ h fun y => ind (y = b)).trans ((mean_ind_eq _ b).trans (unif_apply b))
theorem mean_apply {ι : Type} [Fintype ι] (i : ι) (g : B → ℝ≥0∞) : mean (unif (ι → B)) (fun a => g (a i)) = mean (unif B) g :=
  mean_hom (Pi.evalAddMonoidHom (fun _ => B) i) (fun b => ⟨fun _ => b, rfl⟩) g
/-- A form with a nonzero coefficient is uniform. -/
theorem mean_form {F K L : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype L] {a : L → F} (ha : ∃ l, a l ≠ 0) (b : K) :
    mean (unif (L → K)) (fun χ => ind (∑ l, a l • χ l = b)) = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  obtain ⟨l, hl⟩ := ha
  refine mean_hom_eq (AddMonoidHom.mk' (fun χ : L → K => ∑ l, a l • χ l) fun x y => by simp [sum_add_distrib]) (fun y => ⟨Pi.single l ((a l)⁻¹ • y), ?_⟩) b
  show ∑ l', a l' • (Pi.single l ((a l)⁻¹ • y) : L → K) l' = y
  rw [sum_eq_single l (fun _ _ e => by simp [Pi.single_eq_of_ne e]) (by simp), Pi.single_eq_same, smul_smul, mul_inv_cancel₀ hl, one_smul]
theorem chance_some {W : Type} [Fintype W] [Nonempty W] (n : ℕ) (G : Finset W) :
    n * (#G / Fintype.card W : ℝ) - n.choose 2 * (#G / Fintype.card W : ℝ) ^ 2 ≤ chance (unif (Fin n → W)) fun k => ∃ i, k i ∈ G := by
  have N : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_pos
  set x := (#G / Fintype.card W : ℝ)
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast card_le_univ G) (by positivity)
  have pow (n : ℕ) : (1 - x) ^ n ≤ 1 - n * x + n.choose 2 * x ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.choose_succ_succ' n 1, Nat.choose_one_right]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 x1), mul_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose 2)) (pow_nonneg x0 3)]
  have none : (mean (unif (Fin n → W)) fun k => ind ¬ ∃ i, k i ∈ G).toReal = (1 - x) ^ n := by
    have c : ∑ k : Fin n → W, ind (¬ ∃ i, k i ∈ G) = ((Fintype.card W - #G) ^ n : ℕ) := by
      have := Fintype.card_piFinset (fun _ : Fin n => Gᶜ)
      simp only [card_compl, card_univ, prod_const, Fintype.card_fin] at this
      rw [← this, card_eq_sum_ones, Nat.cast_sum, ← sum_subset (subset_univ (Fintype.piFinset fun _ : Fin n => Gᶜ)) fun k _ hk => ind_neg (by simpa using hk)]
      exact sum_congr rfl fun k hk => (ind_pos (by simpa using hk)).trans (by simp)
    rw [mean_unif, c, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow,
      Nat.cast_sub (card_le_univ G), sub_div, div_self (by linarith)]
  have all := congrArg ENNReal.toReal (mean_ind_add_not (unif (Fin n → W)) fun k => ∃ i, k i ∈ G)
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), none, ← chance_eq, ENNReal.toReal_one] at all
  linarith [pow n]
theorem map_bijective {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] {φ : α → β} (h : Bijective φ) : (unif α).map φ = unif β :=
  unif_map_equiv (Equiv.ofBijective φ h)

end Glaze.Vole
