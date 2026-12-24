import Common.Hops.Proof.ToolsHold
import MoulinMajority.Proof.LinkFindPlan
import MoulinMajority.Proof.LinkStepIdeal
open Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.Linking.Soft
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding MoulinMajority.Linking.Keep
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal
variable {A B : Type} [Fintype A] [Fintype B]

theorem avg_unif [Nonempty A] (f : A → ℝ≥0∞) : avg (unif A) f = (Fintype.card A : ℝ≥0∞)⁻¹ * ∑ a, f a := by
  simp only [avg, PMF.uniformOfFintype_apply, tsum_fintype, mul_sum]
theorem avg_prod [Nonempty B] [inst : Fintype (A → B)] (h : B → ℝ≥0∞) :
    avg (unif (A → B)) (fun W => ∏ a, h (W a)) = avg (unif B) h ^ Fintype.card A := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  rw [avg_unif, avg_unif, mul_pow, ← ENNReal.inv_pow, Fintype.card_fun, Nat.cast_pow, ← Finset.card_univ (α := A), ← prod_const (∑ a, h a),
    prod_univ_sum, Fintype.piFinset_univ]
theorem two_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (Real.log 2 * x) ≤ 1 + x := by
  have := convexOn_exp.2 (Set.mem_univ (Real.log 2)) (Set.mem_univ 0) h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, Real.exp_log two_pos] at this
  rw [mul_comm]; linarith
theorem tail [Nonempty A] [Nonempty B] [Fintype (A → B)] (f : B → ℝ≥0∞) (h1 : ∀ b, f b ≤ 1) {ε a : ℝ} (e0 : 0 ≤ ε) (a0 : 0 ≤ a)
    (hf : avg (unif B) f ≤ .ofReal ε) : avg (unif (A → B)) (fun W => flag (.ofReal a < avg (unif A) fun x => f (W x))) ≤
      .ofReal (Real.exp (Fintype.card A * (ε - a * Real.log 2))) := by
  have fin (b) : f b ≠ ⊤ := ((h1 b).trans_lt ENNReal.one_lt_top).ne
  have n0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have one (W : A → B) : flag (.ofReal a < avg (unif A) fun x => f (W x)) ≤
      .ofReal (Real.exp (-(Fintype.card A * (a * Real.log 2)))) * ∏ x, (1 + f (W x)) := by
    unfold flag; split_ifs with u
    swap; · exact zero_le
    rw [avg_unif, ← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 fun _ _ => fin _)),
      ENNReal.toReal_ofReal a0, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum fun _ _ => fin _,
      lt_inv_mul_iff₀ n0] at u
    have p : ∏ x, (1 + f (W x)) = .ofReal (∏ x, (1 + (f (W x)).toReal)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
      exact prod_congr rfl fun x _ => by rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal (fin _)]
    rw [p, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.one_le_ofReal]
    have q : Real.exp (Real.log 2 * ∑ x, (f (W x)).toReal) ≤ ∏ x, (1 + (f (W x)).toReal) := by
      rw [mul_sum, Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun x _ => two_pow_le ENNReal.toReal_nonneg
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (h1 (W x)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q (Real.exp_pos _).le)
    rw [← Real.exp_add]; refine Real.one_le_exp ?_
    nlinarith [Real.log_pos one_lt_two]
  refine (avg_mono _ one).trans ?_
  have m (c : ℝ≥0∞) (φ : (A → B) → ℝ≥0∞) : avg (unif (A → B)) (fun W => c * φ W) = c * avg (unif (A → B)) φ := by
    simp only [avg, mul_left_comm _ c, ENNReal.tsum_mul_left]
  rw [m, avg_prod fun b => 1 + f b]
  have s : avg (unif B) (fun b => 1 + f b) ≤ .ofReal (Real.exp ε) := by
    have : avg (unif B) (fun b => 1 + f b) = 1 + avg (unif B) f := by
      simp only [avg, mul_add, ENNReal.tsum_add, mul_one, PMF.tsum_coe]
    rw [this]
    refine (add_le_add le_rfl hf).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one e0]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp ε])
  refine (mul_le_mul' le_rfl (pow_le_pow_left' s _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2; ring
theorem union {X : Type} (p : PMF X) (P : A → X → Prop) {δ : ℝ≥0∞} (h : ∀ κ, avg p (fun x => flag (P κ x)) ≤ δ) :
    avg p (fun x => flag (∃ κ, P κ x)) ≤ Fintype.card A * δ := by
  have one (x) : flag (∃ κ, P κ x) ≤ ∑ κ, flag (P κ x) := by
    unfold flag; split_ifs with u
    · obtain ⟨κ, u⟩ := u
      exact (if_pos u).ge.trans (single_le_sum (f := fun κ => if P κ x then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (mem_univ κ))
    · exact zero_le
  refine (avg_mono _ one).trans ?_
  have : avg p (fun x => ∑ κ, flag (P κ x)) = ∑ κ, avg p fun x => flag (P κ x) := by
    simp only [avg, mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  rw [this]; exact (sum_le_sum fun κ _ => h κ).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
theorem lazy_full {Z β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (p : Prog Z V β) :
    lazy ν p (fun z => some (g z)) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q f ih => rw [lazy_draw]; exact congrArg _ (funext ih)
  | ask z f ih => rw [lazy_ask_some _ rfl]; exact ih _
theorem whole [Fintype (A → Stream)] (c : A → Ora ⊕ Cell) (inj : Injective c) (m : (j : A) → Two Ora.Ans Cell.Ans (c j) → Stream)
    (law : ∀ j, (laws Ora.law Cell.law (c j)).map (m j) = unif Stream) (P : (A → Stream) → Prop) : ∃ p : Mc Bool,
    lazy (laws Ora.law Cell.law) p (fun _ => none) true = avg (unif (A → Stream)) (fun W => flag (P W)) ∧
    ∀ g : Fix', fixed g p true = flag (P fun j => m j (g (c j))) := by
  let e := Fintype.equivFin A
  let q : Prog A (fun _ => Stream) Bool := (fun v => decide (P fun j => v (e j))) <$> each _ fun n => call (e.symm n)
  have fq (W : A → Stream) : fixed W q true = flag (P W) := by
    rw [fixed_eval W (p := q) (noDraw_map _ (noDraw_each fun _ => noDraw_call _))]
    simp only [q, eval_map, eval_each, eval_call, Equiv.symm_apply_apply, PMF.pure_apply, flag]
    by_cases u : P W <;> simp [u]
  refine ⟨q.via fun j => m j <$> call (c j), ?_, fun g => ?_⟩
  · rw [tools.tables.1 A _ Bool _ _ (fun _ => unif Stream) _ c m q inj law, tools.tables.2.2.2 A A Stream Bool id q injective_id,
      bind_true]
    have (W : A → Stream) : (fun z => if h : ∃ f, id f = z then some (W h.choose) else none) = fun z => some (W z) :=
      funext fun z => by rw [dif_pos ⟨z, rfl⟩]; exact congrArg (some ∘ W) (Exists.choose_spec (⟨z, rfl⟩ : ∃ f, id f = z))
    simp only [this, lazy_full, fq]
    congr 2; exact Subsingleton.elim ..
  · rw [Step.fixed_via _ (fun j => m j (g (c j))) g fun _ => rfl, fq]
end MoulinMajority.Linking.Soft
