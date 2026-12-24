import OneRound.Tight
import OneRound.Prob

/-! Cases that pin down the protocol of Tight.lean, and adversaries that show its bound close and its hypotheses needed. -/

open scoped BigOperators Classical
open Finset Polynomial

namespace OneRound.Pins.Tight

variable {X : Type} (Y : X → Type) {Server D F : Type} [Fintype Server] [Field F] [Fintype F] {f₀ : ℕ}
  (encode : D ↪ F) (point : Server ↪ F)

/-! ### The protocol -/

omit [Fintype F] in
theorem weight_eq (k) : weight point k = ∏ i ∈ univ.erase k, point i / (point i - point k) := by
  simp only [weight, Lagrange.basis, eval_prod, Lagrange.basisDivisor]
  exact prod_congr rfl fun i _ => by
    rw [← neg_div_neg_eq, neg_sub]
    simp [div_eq_inv_mul]

/-- The polynomial `a₀ + a₁ X`. -/
noncomputable def line (a₀ a₁ : F) : Poly F 1 := ⟨C a₁ * Polynomial.X + C a₀, mem_degreeLT.2 degree_linear_lt⟩

/-- The four steps, for shares of degree 1. -/
theorem masked_steps (O) (pw) (a₀ a₁ : F) (w : Server → F) : let P := masked Y 1 encode point
    (P.setup pw (line a₀ a₁, w)).run O = (∑ k, w k - a₀ * encode pw, (), fun k => (a₀ + a₁ * point k, w k)) ∧
    (P.first pw () (line a₀ a₁, w)).run O = (fun k => encode pw + a₁ * point k, ()) ∧
    (∀ k (a s x : F) r, (P.serve k (a, s) x r).run O = s - weight point k * (a * x)) ∧
    (P.finish () w).run O = some (∑ k, w k) := by
  simp [masked, line, Alg.run, add_comm, mul_assoc]

/-- With two servers and shares of degree 1, so for `T = 2 f₀`, a recovery can fail. -/
theorem two_fail (point : Fin 2 ↪ F) (nonzero : ∀ k, point k ≠ 0) (pw O w r) :
    ¬ (masked Y 1 encode point).Recovers pw (O, (line 0 1, w), (line 0 1, w), r) := by
  have ne : point 1 - point 0 ≠ 0 := sub_ne_zero.2 (point.injective.ne (by decide))
  have ne' : point 0 - point 1 ≠ 0 := sub_ne_zero.2 (point.injective.ne (by decide))
  have weights (k i : Fin 2) (h : ∀ j, j ≠ k ↔ j = i) : weight point k = point i / (point i - point k) := by
    rw [weight_eq, prod_eq_single_of_mem i] <;> simp +contextual [h]
  simp only [Protocol.Recovers, masked, line, Alg.run, Option.some.injEq, Fin.sum_univ_two, weights 0 1 (by decide),
    weights 1 0 (by decide)]
  intro h
  refine mul_ne_zero (nonzero 0) (nonzero 1) (mul_left_cancel₀ (mul_ne_zero ne ne') ?_)
  simp at h
  field_simp at h
  linear_combination h

/-! ### Testing one value -/

/-- Runs a recovery on the value `guess` of the messages that it sees, and compares the result with the challenge. -/
noncomputable def tests (f₀ : ℕ) (M : Finset Server) (guess : (M → F) → F) : (masked Y f₀ encode point).Adversary M where
  Mem := F
  send key _ st m := .ret (fun _ => guess m, key - ∑ k : M, ((st k).2 - weight point k * (st k).1 * guess m))
  guess mem replies := .ret (decide (∑ k, (show F from replies k) = mem))

/-- The messages of the honest client to `M`. -/
noncomputable def seen (M : Finset Server) : Sample Y Server D F f₀ → M → F
  | (pw, _, _, _, (c, _), _), k => c.1.eval (point k) - c.1.eval 0 + encode pw

variable {Y} {M : Finset Server} (guess : (M → F) → F)

theorem accepts_tests (low : f₀ < Fintype.card Server) (real : Bool) (ω : Sample Y Server D F f₀) :
    (tests Y encode point f₀ M guess).Accepts real ω ↔ (if real then key encode ω else ω.2.1) =
      ∑ k, ω.2.2.2.1.2 k - ω.2.2.2.1.1.1.eval 0 * guess (seen Y encode point M ω) := by
  obtain ⟨pw, ρ, O, ⟨a, w⟩, ⟨c, _⟩, r⟩ := ω
  have sum := sum_weight point (degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((Poly.natDegree_le _ a).trans_lt low)))
  rw [accepts_iff, ← sum, sum_mul, ← sum_sub_distrib, ← sum_add_sum_compl M, ← sum_coe_sort M, ← sum_coe_sort Mᶜ]
  exact decide_eq_true_iff.trans (eq_sub_iff_add_eq'.trans eq_comm)

variable [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype D] [Nonempty D]

theorem advantage_tests (low : f₀ < Fintype.card Server) :
    Pr (fun ω : Sample Y Server D F f₀ => guess (seen Y encode point M ω) = encode ω.1) - 1 / Fintype.card F ≤
      (tests Y encode point f₀ M guess).advantage := by
  refine le_trans (sub_le_sub (Pr_mono fun ω h => ?_) ?_) (le_abs_self _)
  · rw [accepts_tests _ _ _ low, h]; rfl
  · rw [Pr_prod]
    refine expect_le univ_nonempty fun pw _ => ?_
    refine le_trans (Pr_mono fun ω h => ?_) (Pr_mem_set_le (n := 1) (fun w => {∑ k, w.2.1.2 k -
      w.2.1.1.1.eval 0 * guess (seen Y encode point M (pw, 0, w))}) (by simp)) |>.trans_eq (by simp)
    exact mem_singleton.2 ((accepts_tests _ _ _ low false _).1 h)

/-- The bound `1 / |D|` is close: a guess of the password has advantage at least `1 / |D| - 1 / |F|`. -/
theorem guess_wins (low : f₀ < Fintype.card Server) (pw₀ : D) :
    1 / Fintype.card D - 1 / Fintype.card F ≤ (tests Y encode point f₀ M fun _ => encode pw₀).advantage := by
  refine le_trans (le_of_eq ?_) (advantage_tests _ _ _ low)
  refine congrArg (· - _) (Eq.trans ?_ (Pr_marginal (.refl _) fun pw => encode pw₀ = encode pw).symm)
  simp [Pr_eq_card, filter_eq]

/-- A corrupt server at the point 0 reads the password. -/
theorem zero_wins (low : f₀ < Fintype.card Server) (k : M) (zero : point k = 0) :
    1 - 1 / Fintype.card F ≤ (tests Y encode point f₀ M fun m => m k).advantage := by
  refine le_trans (le_of_eq ?_) (advantage_tests _ _ _ low)
  simp [Pr, seen, zero]

/-- More than `f₀` corrupt servers interpolate the password. -/
theorem many_win (many : f₀ < #M) : 1 - 1 / Fintype.card F ≤ (tests Y encode point f₀ M fun m =>
    ∑ k, weight ((Function.Embedding.subtype _).trans point) k * m k).advantage := by
  refine le_trans (le_of_eq ?_) (advantage_tests _ _ _ (many.trans_le (card_le_univ M)))
  have (ω : Sample Y Server D F f₀) :
      ∑ k, weight ((Function.Embedding.subtype _).trans point) k * seen Y encode point M ω k = encode ω.1 := by
    obtain ⟨pw, ρ, O, a, ⟨c, _⟩, r⟩ := ω
    have := sum_weight ((Function.Embedding.subtype (· ∈ M)).trans point) (p := c.1 + C (encode pw - c.1.eval 0))
      (degree_le_natDegree.trans_lt (by rw [natDegree_add_C]; simpa using (Poly.natDegree_le _ c).trans_lt many))
    simpa [seen, sub_add_eq_add_sub, add_sub_assoc] using this
  simp only [this]
  simp [Pr]

end OneRound.Pins.Tight
