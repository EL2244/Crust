import LowDegreePcd.RunTools
import LowDegreePcd.RankRule
/-! Concrete algorithms are runs, and M is the law of the lazy sampler. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
section alg
variable {F Φ Y : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
  [Fintype Y] [Fintype (Φ →ₗ[F] Y)] [Module.Finite F Φ]

/-- from the answers so far: the next functional and, for a Program, the density of its value -/
structure Alg (Φ Y : Type) [Fintype Y] where
  op : List Y → Φ × Option (Y → ℝ)
  nonneg : ∀ h ν, (op h).2 = some ν → ∀ y, 0 ≤ ν y
  one : ∀ h ν, (op h).2 = some ν → mean ν = 1

namespace Alg
variable (A : Alg Φ Y)
def hist (f : Φ →ₗ[F] Y) : ℕ → List Y
  | 0 => []
  | j+1 => f (A.op (hist f j)).1 :: hist f j
def span (f : Φ →ₗ[F] Y) : ℕ → Submodule F Φ
  | 0 => ⊥
  | j+1 => span f j ⊔ F ∙ (A.op (A.hist f j)).1
lemma meas (j) (f g : Φ →ₗ[F] Y) (b : Agree (A.span f j) f g) : A.hist g j = A.hist f j ∧ A.span g j = A.span f j := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih (b.mono le_sup_left)
    simp only [hist, span, i1, i2, b _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), and_self]
def toRun (F) [Field F] [Module F Φ] [Module F Y] [Fintype (Φ →ₗ[F] Y)] [Module.Finite F Φ] (n : ℕ) :
    PRun F Φ Y where
  n := n
  T := n
  S j f := A.span f j
  S0 _ := rfl
  mono _ _ := le_sup_left
  meas j f g b := by simp only [span, (A.meas j f g b).1, (A.meas j f g b).2]
  dim f := by
    induction n with
    | zero => exact (finrank_bot F Φ).le
    | succ n ih =>
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ih ?_)
      exact (finrank_span_le_card _).trans (by simp)
  prog j f := (A.op (A.hist f j)).2.map fun ν => ((A.op (A.hist f j)).1, ν)
  prog_meas j f g b := by simp only [(A.meas j f g b).1]
  prog_span j f φ ν h := by
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; cases e; rfl
  prog_nonneg j f φ ν h := by
    obtain ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; cases e; exact A.nonneg _ _ a
  prog_mean j f φ ν h := by
    obtain ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; cases e; exact A.one _ _ a

/-- The lazy sampler: a functional in the span is read from the table (for a Program this is the
refusal); a fresh one is drawn uniformly (Query) or with density ν (Program); at the end f is the
uniform completion of the table g|S. -/
def lazy (E : (Φ →ₗ[F] Y) → Prop) : ℕ → List Y → Submodule F Φ → (Φ →ₗ[F] Y) → ℝ
  | 0, _, S, g => (((RankRule.cos S g).filter E).card : ℝ) / (RankRule.cos S g).card
  | k+1, h, S, g => if (A.op h).1 ∈ S then lazy E k (g (A.op h).1 :: h) S g else
      mean fun y => (A.op h).2.getD 1 y * lazy E k (y :: h) (S ⊔ F ∙ (A.op h).1) (RankRule.ext S g (A.op h).1 y)

lemma lazy_eq (E : (Φ →ₗ[F] Y) → Prop) (n k : ℕ) : ∀ j g, A.lazy E k (A.hist g j) (A.span g j) g =
    (∑ f ∈ RankRule.cos (A.span g j) g, if E f then ∏ i ∈ Ico j (j+k), (A.toRun F n).fac i f else 0) /
      (RankRule.cos (A.span g j) g).card := by
  induction k with
  | zero => intro j g; simp [lazy]
  | succ k ih =>
    intro j g
    have fc : ∀ f ∈ RankRule.cos (A.span g j) g, (A.toRun F n).fac j f = if (A.op (A.hist g j)).1 ∈ A.span g j then 1
        else (A.op (A.hist g j)).2.getD 1 (f (A.op (A.hist g j)).1) := by
      intro f hf
      obtain ⟨m1, m2⟩ := A.meas j g f (RankRule.mem_cos.1 hf)
      simp only [PRun.fac, toRun, m1, m2]
      cases (A.op (A.hist g j)).2 <;> simp
    have pr : ∀ f, ∏ i ∈ Ico j (j+(k+1)), (A.toRun F n).fac i f =
        (A.toRun F n).fac j f * ∏ i ∈ Ico (j+1) (j+1+k), (A.toRun F n).fac i f := fun f => by
      rw [prod_eq_prod_Ico_succ_bot (by omega), show j + (k+1) = j + 1 + k by omega]
    rw [lazy]
    split_ifs with c
    · have e : A.span g (j+1) = A.span g j := sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 c)
      have := ih (j+1) g
      rw [e] at this
      refine this.trans ?_
      congr 1
      exact sum_congr rfl fun f hf => by rw [pr, fc f hf, if_pos c, one_mul]
    · rw [RankRule.cos_ins_card c g g, ← sum_fiberwise (RankRule.cos _ g) (fun f => f (A.op (A.hist g j)).1), mul_comm,
        ← div_div, sum_div]
      unfold mean; congr 1
      refine sum_congr rfl fun y _ => ?_
      obtain ⟨a, b⟩ := (RankRule.ex_ext (A.span g j) g (A.op (A.hist g j)).1 y).choose_spec c
      obtain ⟨m1, m2⟩ := A.meas j g _ a
      have := ih (j+1) (RankRule.ext (A.span g j) g (A.op (A.hist g j)).1 y)
      simp only [hist, span] at this
      erw [m1, m2, b] at this
      beta_reduce
      rw [this, RankRule.cos_card _ _ g, ← mul_div_assoc, mul_sum]
      congr 1
      refine sum_congr (RankRule.cos_ext c g y) fun f hf => ?_
      rw [pr, fc f (mem_filter.1 hf).1, if_neg c, (mem_filter.1 hf).2]
      split_ifs <;> simp

/-- **Rank rule, density form**: M n is the law of the lazy sampler's final oracle. -/
theorem lazy_M (E : (Φ →ₗ[F] Y) → Prop) (n : ℕ) : A.lazy E n [] ⊥ 0 = (A.toRun F n).M n E := by
  have := A.lazy_eq E n n 0 0
  have c : RankRule.cos (⊥ : Submodule F Φ) (0 : Φ →ₗ[F] Y) = univ := by ext f; simp [RankRule.mem_cos, Agree]
  simp only [hist, span, c, zero_add, card_univ, ← range_eq_Ico] at this
  rw [this, PRun.M_eq]; rfl
end Alg
end alg
end LowDegreeOracle
#print axioms LowDegreeOracle.Alg.lazy_M
