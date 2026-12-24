import MoulinUnaided.Proof.EngineWitness.Plan
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} (X : Crew G) {D : Scene G}

theorem ran_eq (D : Scene G) : X.ran D = truly (X.val D) X.g (fun i => if i ∈ D.t.new then said X.g (X.given D i) else 0)
    (program D.L (X.shown D) (X.g0 D)) ⟨X.g0 D, 0, []⟩ := rfl
theorem one_on (v : Var) (σ : Var → Moulin.Engine.Fq) : (one v).on σ = σ v := by
  show ∑ u, (Pi.single v 1 : Var → Moulin.Engine.Fq) u * σ u = _
  rw [Fintype.sum_eq_single v fun u hu => by rw [Pi.single_eq_of_ne hu, zero_mul], Pi.single_eq_same, one_mul]
theorem poly_of {K : Type} [_root_.Field K] {t : ℕ} (ht : 2 ≤ t) (a : K) (c : ℕ → K) : ∃ F : Polynomial K, F.degree < t ∧
    F.eval 0 = a ∧ ∀ x, F.eval x = a + ∑ e ∈ range (t - 1), x ^ (e + 1) * c e := by
  refine ⟨.C a + ∑ e ∈ range (t - 1), .monomial (e + 1) (c e), ?_, ?_, fun x => ?_⟩
  · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt (Polynomial.degree_C_le.trans_lt (by exact_mod_cast (by omega)))
      ((Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun e he => ?_)))
    refine (Polynomial.degree_monomial_le _ _).trans_lt ?_
    have := mem_range.1 he
    exact_mod_cast (by omega)
  · simp [Polynomial.eval_finsetSum]
  · simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]
set_option maxRecDepth 20000 in
theorem given_fst {ρ : ℕ} (hρ : ρ ∈ D.t.to) (i : Party G) (p : Place) : (X.given D i).1 p = (base D.L D.t p).on (X.val D) +
    ∑ e ∈ range (G.t ρ - 1), node i ^ (e + 1) * ∑ j ∈ D.t.old, nth (X.τ j).x.loose.1 e p := by
  have e : D.t.to = some ρ := hρ
  have z : (one (.inl (D.L.base p))).2 = 0 := rfl
  simp only [Crew.given, handed, Prod.fst_sum, Finset.sum_apply, Scene.dealing, e, Option.elim_some, Scene.share, base, one_on, z,
    ite_self, add_zero, sum_add_distrib, Sum.elim_inl, mul_sum]
  rw [sum_comm (s := D.t.old)]
  rfl
theorem given_snd {ρ : ℕ} (hρ : ρ ∈ D.t.to) (i : Party G) (l : Low) : (X.given D i).2 l =
    ((∑ j ∈ D.t.old, (X.τ j).x.loose.2.2 l : ℤ) : Common.Fq) +
      ∑ e ∈ range (G.t ρ - 1), nodeq i ^ (e + 1) * ∑ j ∈ D.t.old, nth (X.τ j).x.loose.2.1 e l := by
  have e : D.t.to = some ρ := hρ
  simp only [Crew.given, handed, Prod.snd_sum, Finset.sum_apply, Scene.dealing, e, Option.elim_some, sum_add_distrib, mul_sum,
    Int.cast_sum]
  rw [sum_comm (s := D.t.old)]
theorem given_poly (hD : Start D) {ρ : ℕ} (hρ : ρ ∈ D.t.to) (p : Place) : ∃ F : Polynomial Moulin.Engine.Fq, F.degree < G.t ρ ∧
    F.eval 0 = (base D.L D.t p).on (X.val D) ∧ ∀ i : Party G, F.eval (node i) = (X.given D i).1 p := by
  obtain ⟨F, h1, h2, h3⟩ := poly_of (hD.1.2 ρ).2.1 ((base D.L D.t p).on (X.val D)) fun e => ∑ j ∈ D.t.old, nth (X.τ j).x.loose.1 e p
  exact ⟨F, h1, h2, fun i => by rw [h3, given_fst X hρ]⟩
theorem given_polyq (hD : Start D) {ρ : ℕ} (hρ : ρ ∈ D.t.to) (l : Low) : ∃ F : Polynomial Common.Fq, F.degree < G.t ρ ∧
    F.eval 0 = (∑ j ∈ D.t.old, (X.τ j).x.loose.2.2 l : ℤ) ∧ ∀ i : Party G, F.eval (nodeq i) = (X.given D i).2 l := by
  obtain ⟨F, h1, h2, h3⟩ := poly_of (hD.1.2 ρ).2.1 ((∑ j ∈ D.t.old, (X.τ j).x.loose.2.2 l : ℤ) : Common.Fq)
    fun e => ∑ j ∈ D.t.old, nth (X.τ j).x.loose.2.1 e l
  exact ⟨F, h1, h2, fun i => by rw [h3, given_snd X hρ]⟩
set_option maxRecDepth 20000 in
theorem one_poly (hD : Start D) {ρ : ℕ} (hρ : ρ ∈ D.t.to) : OnePolynomial ρ
    (said X.g (fun p => (base D.L D.t p).on (X.val D), 0)) fun i => if i ∈ D.t.new then said X.g (X.given D i) else 0 := by
  intro l
  choose F hF using given_poly X hD hρ
  have e : D.t.new = G.on ρ := by rw [Task.new, show D.t.to = some ρ from hρ]; rfl
  refine ⟨F (.inr l) + ∑ p, .C (X.g l p) * F (.inl p), ?_, ?_, fun i hi => ?_⟩
  · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt (hF _).1
      ((Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun p _ => ?_)))
    rw [← Polynomial.smul_eq_C_mul]
    exact (Polynomial.degree_smul_le _ _).trans_lt (hF _).1
  · simp only [said, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, (hF _).2.1]
  · simp only [e, if_pos hi, said, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, (hF _).2.2]
end MoulinUnaided.Engine.Witness.Calm
