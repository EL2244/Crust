import Aggregate.Outer.Statement.Oracle
import Aggregate.Proof.Wp
open Compressed

/-!
# A classical program with coins, against a lazily drawn oracle, does no better than a program with no coins
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Bridge
open Classical Aggregate.Iop.Oracle Function
open scoped ENNReal
variable {C V α : Type} [Fintype V] [Nonempty V]

/-- The lazily drawn oracle. -/
def orc (c : C) (D : DB C V) : Closed (V × DB C V) := Common.keeps (fun _ => Common.unif V) (.inr c) D

theorem orc_some {c : C} {D : DB C V} {v : V} (h : D c = some v) : orc c D = .ret (v, D) := by
  simp only [orc, Common.keeps, h]; rfl
theorem orc_none {c : C} {D : DB C V} (h : D c = none) :
    orc c D = .draw (Common.unif V) fun v => .ret (v, D.put c v) := by
  simp only [orc, Common.keeps, h]; rfl

theorem leaves_mono {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Common.Prog Q R α}
    (hp : Common.Leaves P p) (h : ∀ a, P a → P' a) : Common.Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw μ k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)

theorem within_put {D : DB C V} {c : C} (h : D c = none) (v : V) : D.Within (D.put c v) := fun c' u hu => by
  unfold DB.put
  rw [update_of_ne (by rintro rfl; rw [h] at hu; cases hu), hu]
theorem put_self (D : DB C V) (c : C) (v : V) : D.put c v c = some v := by simp [DB.put]
theorem put_same {D : DB C V} {c : C} {v : V} (h : D c = some v) : D.put c v = D := by
  unfold DB.put; rw [← h, update_eq_self]

/-- A mean is at most one of its values. -/
theorem exists_ge {β : Type} (μ : PMF β) (f : β → ℝ≥0∞) (hf : ∀ b, f b ≤ 1) : ∃ b, ∑' b, μ b * f b ≤ f b := by
  by_contra hn
  push Not at hn
  obtain ⟨b, hb⟩ := μ.support_nonempty
  set c := ∑' b, μ b * f b with hc
  have hle : c ≤ 1 := (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (hf b) _).trans (by simp [μ.tsum_coe])
  have : c < ∑' b, μ b * c := ENNReal.tsum_lt_tsum (i := b) (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
    (fun b => mul_le_mul_right (hn b).le _) ((ENNReal.mul_lt_mul_iff_right hb (μ.apply_ne_top b)).2 (hn b))
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul] at this
  exact lt_irrefl _ this

variable [Fintype C] [AddCommGroup V]

/-- The function that has the logged values, and those of `h` elsewhere. -/
def fill (D : DB C V) (h : C → V) : C → V := fun c => (D c).getD (h c)
/-- The one state of a program with no memory. -/
def one : Reg C V Unit 0 → ℂ := fun _ => 1
theorem mass_one : mass (one : Reg C V Unit 0 → ℂ) = 1 := by simp [mass, one]
/-- The chance of an event on the last log, from the log `D`. -/
def val (E : DB C V → Prop) (P : Prog C V Unit 0) (D : DB C V) : ℝ :=
  (∑ h, P.score (fill D h) (fun D => if E D then 1 else 0) (fun _ _ => 0) one D) / Fintype.card (C → V)

omit [AddCommGroup V] in
theorem sum_update (f : (C → V) → ℝ) (c : C) : ∑ v, ∑ h, f (update h c v) = Fintype.card V * ∑ h, f h := by
  let g : (C → V) × V → (C → V) × V := fun z => (update z.1 c z.2, z.1 c)
  have hg : Function.Involutive g := fun z => by simp [g]
  have := Equiv.sum_comp (hg.toPerm g) fun z : (C → V) × V => f z.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
  rw [Finset.sum_comm]
  simpa [g, Finset.mul_sum] using this

theorem val_some (E : DB C V → Prop) {c : C} {D : DB C V} {v : V} (h : D c = some v) (k : V → Prog C V Unit 0) :
    val E (.call c k) D = val E (k v) D := by
  unfold val
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have : fill D g c = v := by simp [fill, h]
  simp [Prog.score, this, put_same h]

theorem val_none (E : DB C V → Prop) {c : C} {D : DB C V} (h : D c = none) (k : V → Prog C V Unit 0) :
    val E (.call c k) D = (∑ v, val E (k v) (D.put c v)) / Fintype.card V := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold val
  rw [← Finset.sum_div, div_right_comm]
  congr 1
  rw [eq_div_iff hV, mul_comm, ← sum_update _ c]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun g _ => ?_
  have e : fill D (update g c v) = fill (D.put c v) g := funext fun c' => by
    by_cases hc : c' = c
    · subst hc; simp [fill, h, DB.put]
    · simp [fill, DB.put, update_of_ne hc]
  have e' : fill (D.put c v) g c = v := by simp [fill, DB.put]
  simp [Prog.score, e, e']

theorem score_nonneg (g : C → V) (E : DB C V → Prop) {W : Type} {K : ℕ} [Fintype W] (P : Prog C V W K) :
    ∀ ψ D, 0 ≤ P.score g (fun D => if E D then 1 else 0) (fun _ _ => 0) ψ D := by
  induction P with
  | stop => intro ψ D; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  | call c k ih => intro ψ D; simpa [Prog.score] using ih _ _ _
  | layer l k ih => intro ψ D; exact ih _ _
  | act m op k ih => intro ψ D; exact Finset.sum_nonneg fun o _ => ih o _ _
theorem val_nonneg (E : DB C V → Prop) (P : Prog C V Unit 0) (D : DB C V) : 0 ≤ val E P D :=
  div_nonneg (Finset.sum_nonneg fun _ _ => score_nonneg _ _ _ _ _) (by positivity)

theorem derandomize (E : DB C V → Prop) (p : Common.Prog C (fun _ => V) α) : ∀ (n : ℕ) (D : DB C V),
    p.Calls (fun _ => true) n → ∃ P : Prog C V Unit 0, P.Caps 0 0 n ∧
      wp (p.serve orc D) (fun r => ind (E r.2)) ≤ ENNReal.ofReal (val E P D) := by
  induction p with
  | ret a =>
    refine fun n D _ => ⟨.stop, trivial, ?_⟩
    have hN : (Fintype.card (C → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases h : E D
    · simp only [serve_ret, wp_ret, val, Prog.score, h, if_true, mass_one, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, div_self hN, ENNReal.ofReal_one]
      exact ind_le_one _
    · simp [ind_false h]
  | draw μ k ih =>
    intro n D hn
    obtain ⟨b, hb⟩ := exists_ge μ (fun b => wp ((k b).serve orc D) fun r => ind (E r.2))
      fun b => wp_le_one _ fun _ => ind_le_one _
    obtain ⟨P, h1, h2⟩ := ih b n D (hn b)
    exact ⟨P, h1, hb.trans h2⟩
  | ask c k ih =>
    intro n D hn
    have hn1 : 1 ≤ n := hn.1
    cases hc : D c with
    | some v =>
      choose P h1 h2 using fun u => ih u (n - 1) D (hn.2 u)
      refine ⟨.call c P, ⟨hn1, h1⟩, ?_⟩
      rw [val_some E hc, serve_ask, orc_some hc]
      exact h2 v
    | none =>
      choose P h1 h2 using fun u => ih u (n - 1) (D.put c u) (hn.2 u)
      refine ⟨.call c P, ⟨hn1, h1⟩, ?_⟩
      rw [val_none E hc, serve_ask, orc_none hc, draw_bind, wp_draw, tsum_fintype, div_eq_mul_inv, Finset.sum_mul,
        ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (val_nonneg _ _ _) (by positivity)]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [ENNReal.ofReal_mul (val_nonneg _ _ _), mul_comm, PMF.uniformOfFintype_apply,
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
      exact mul_le_mul_left (h2 v) _

theorem val_empty (E : DB C V → Prop) (P : Prog C V Unit 0) : val E P (fun _ => none) = P.prob one E := rfl

end Aggregate.Bridge
