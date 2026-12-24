import Graupel.Generator.Proof.Uniform
/-! Oracles that give fresh samples, and the cost of drawing secrets from a set of large chance. -/
noncomputable section
namespace Graupel.Generator
open Common Classical
open scoped ENNReal
variable {Q Q' σ α β : Type} {A : Q → Type} {A' : Q' → Type}

/-- The distribution of the result when each call gets a fresh draw. -/
def fresh (g : (x : Q) → PMF (A x)) : Prog Q A α → PMF α
  | .ret a => .pure a
  | .draw p k => p.bind fun b => fresh g (k b)
  | .ask x k => (g x).bind fun r => fresh g (k r)

theorem lawWith_fresh (draw : σ → (x : Q) → PMF (A x)) (s : σ) (D : Prog Q A α) :
    lawWith (fun x s => (·, s) <$> draw s x) D s = (fresh (draw s) D).map (·, s) := by
  induction D with
  | ret a => simp [lawWith, fresh, PMF.pure_map]
  | draw p k ih => simp only [lawWith, fresh, ih, PMF.map_bind]
  | ask x k ih =>
    simp only [lawWith, fresh, PMF.map_bind, PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def]
    simp only [PMF.monad_map_eq_map] at ih
    simp only [ih]

theorem samples_Pr (secret : PMF σ) (draw : σ → (x : Q) → PMF (A x)) (D : Prog Q A Prop) :
    (samples secret draw).Pr D = ((secret.bind fun s => fresh (draw s) D) True).toReal := by
  simp only [Env.Pr, Env.law, samples, lawWith_fresh, PMF.map_comp]
  congr 3; funext s; exact PMF.map_id _

theorem fresh_bind (g : (x : Q) → PMF (A x)) (D : Prog Q A α) (f : α → Prog Q A β) :
    fresh g (D.bind f) = (fresh g D).bind fun a => fresh g (f a) := by
  induction D with
  | ret a => simp [Prog.bind, fresh]
  | draw p k ih => simp only [Prog.bind, fresh, ih, PMF.bind_bind]
  | ask x k ih => simp only [Prog.bind, fresh, ih, PMF.bind_bind]

theorem fresh_via (g : (x : Q') → PMF (A' x)) (h : (x : Q) → Prog Q' A' (A x)) (D : Prog Q A α) :
    fresh g (D.via h) = fresh (fun x => fresh g (h x)) D := by
  induction D with
  | ret a => rfl
  | draw p k ih => simp only [Prog.via, fresh, ih]
  | ask x k ih => simp only [Prog.via, fresh, fresh_bind, ih]

theorem given_unif [Fintype α] [Nonempty α] (P : α → Prop) [Nonempty {a // P a}] :
    given (unif α) P = (unif {a // P a}).map Subtype.val := by
  obtain ⟨a0, h0⟩ := ‹Nonempty {a // P a}›
  rw [given, dif_pos ⟨a0, h0, by simp⟩]
  ext a
  have hN : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hs : ∑' b, {x | P x}.indicator (unif α) b = Fintype.card {a // P a} * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype, Fintype.card_subtype]
    simp [Set.indicator, ← Finset.sum_filter]
  rw [PMF.filter_apply, hs, map_apply_fin]
  by_cases h : P a
  · rw [Finset.sum_eq_single ⟨a, h⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e.symm)) (by simp)]
    simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true, unif_apply]
    rw [ENNReal.mul_inv (by simp) (by simp), inv_inv, mul_left_comm, ENNReal.inv_mul_cancel hN (by simp), mul_one]
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun e : a = b.1 => h (e ▸ b.2)]
    simp [Set.indicator, h]

theorem bind_toReal [Fintype α] [Nonempty α] (G : α → PMF β) (b : β) :
    (((unif α).bind G) b).toReal = (∑ a, (G a b).toReal) / Fintype.card α := by
  rw [bind_apply_fin, ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [div_eq_inv_mul]

/-- Drawing from the values that pass a test moves a probability by at most the chance to fail it. -/
theorem given_close [Fintype α] [Nonempty α] (P : α → Prop) [Nonempty {a // P a}] (G : α → PMF β) (b : β) :
    |(((unif α).bind G) b).toReal - (((given (unif α) P).bind G) b).toReal| ≤
      (Fintype.card {a // ¬ P a} : ℝ) / Fintype.card α := by
  rw [given_unif, PMF.bind_map, bind_toReal, bind_toReal, ← Fintype.sum_subtype_add_sum_subtype P]
  have hc : (Fintype.card α : ℝ) = Fintype.card {a // P a} + Fintype.card {a // ¬ P a} := by
    rw [Fintype.card_subtype_compl]; push_cast [Fintype.card_subtype_le]; ring
  have bound {γ : Type} [Fintype γ] (g : γ → α) : 0 ≤ ∑ c, (G (g c) b).toReal ∧
      ∑ c, (G (g c) b).toReal ≤ Fintype.card γ := ⟨Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, by
    calc _ ≤ ∑ _c : γ, (1 : ℝ) := Finset.sum_le_sum fun c _ => ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa using PMF.coe_le_one _ _)
      _ = _ := by simp⟩
  obtain ⟨x0, x1⟩ := bound (Subtype.val : {a // P a} → α)
  obtain ⟨y0, y1⟩ := bound (Subtype.val : {a // ¬ P a} → α)
  have hM : (0 : ℝ) < Fintype.card {a // P a} := by exact_mod_cast Fintype.card_pos
  simp only [Function.comp]
  rw [hc]
  generalize (∑ c : {a // P a}, (G c b).toReal) = x at *
  generalize (∑ c : {a // ¬ P a}, (G c b).toReal) = y at *
  generalize (Fintype.card {a // P a} : ℝ) = M at *
  generalize (Fintype.card {a // ¬ P a} : ℝ) = K at *
  have hK : 0 ≤ K := y0.trans y1
  have e : (x + y) / (M + K) - x / M = (y * M - x * K) / (M * (M + K)) := by field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < M * (M + K)), div_le_div_iff₀ (by positivity) (by positivity)]
  have : |y * M - x * K| ≤ K * M := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ M + K)]
end Graupel.Generator
