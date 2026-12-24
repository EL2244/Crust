import Quantum.Proof.BaseMean
import Common.OracleGames.Statement.ReprogramForms
import Common.OracleGames.Statement.ReprogramMany
import Common.Prog
import Common.Oracle
/-! # Real, and the games' laws as means under named hosts -/
noncomputable section
namespace Quantum
open Classical Common Matrix Function
open scoped ENNReal
variable {Q Z X D Y α σ : Type} {R : Q → Type} {V : Z → Type} {S : Regs}

/-! ## Hosts -/
/-- The host of fixed oracles. -/
def fixedHost (g : (x : Q) → R x) (x : Q) (u : Unit) : PMF (R x × Unit) := .pure (g x, u)
theorem fixed_eq_law (g : (x : Q) → R x) (p : Prog Q R α) : fixed g p = (lawWith (fixedHost g) p ()).map Prod.fst := by
  induction p with
  | ret a => exact (PMF.pure_map Prod.fst (a, ())).symm
  | draw p k ih => rw [fixed, lawWith, PMF.map_bind]; exact congrArg p.bind (funext ih)
  | ask x k ih => rw [fixed, lawWith, fixedHost, PMF.pure_bind]; exact ih _
/-- The host that draws each value at its first call and keeps it in a table. -/
def lazyHost (ν : (z : Z) → PMF (V z)) (z : Z) (T : (z : Z) → Option (V z)) : PMF (V z × ((z : Z) → Option (V z))) :=
  match T z with
  | some v => .pure (v, T)
  | none => (ν z).map fun v => (v, update T z (some v))
theorem lazy_eq_law (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T) : lazy ν p T = (lawWith (lazyHost ν) p T).map Prod.fst := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_map Prod.fst (a, T)).symm
  | draw p k ih => rw [lazy, lawWith, PMF.map_bind]; exact congrArg p.bind (funext fun b => ih b T)
  | ask z k ih =>
    rw [lazy, lawWith, lazyHost]
    cases T z with
    | some v => simp only [PMF.pure_bind]; exact ih _ _
    | none => simp only [PMF.bind_map, PMF.map_bind]; exact congrArg (ν z).bind (funext fun v => ih _ _)
theorem tsum_map_fst (p : PMF (α × σ)) (φ : α → ℝ≥0∞) : ∑' a, p.map Prod.fst a * φ a = ∑' r, p r * φ r.1 :=
  (tsum_bind_mul' p _ φ).trans (tsum_congr fun r => congrArg _ (tsum_pure_mul' r.1 φ))
/-- A law on first parts, read at one value, is the mean of an indicator. -/
theorem map_fst_apply (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (a : α) :
    (lawWith h p s).map Prod.fst a = mean h p s fun r => if r.1 = a then 1 else 0 := by
  rw [mean, ← tsum_map_fst _ fun b => if b = a then 1 else 0, tsum_eq_single a fun b hb => by simp [hb]]; simp
theorem fixed_mean (g : (x : Q) → R x) (p : Prog Q R α) (φ : α → ℝ≥0∞) :
    ∑' a, fixed g p a * φ a = mean (fixedHost g) p () fun r => φ r.1 := by rw [fixed_eq_law, tsum_map_fst, mean]
theorem lazy_mean (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T) (φ : α → ℝ≥0∞) :
    ∑' a, lazy ν p T a * φ a = mean (lazyHost ν) p T fun r => φ r.1 := by rw [lazy_eq_law, tsum_map_fst, mean]
theorem lazy_apply (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T) (a : α) :
    lazy ν p T a = mean (lazyHost ν) p T fun r => if r.1 = a then 1 else 0 := by rw [lazy_eq_law, map_fst_apply]
variable [Fintype Y] [Nonempty Y]
/-- The host of the game Reprogram. -/
def setHost (new : Bool) : (c : Reprogram.Call X D) → (X → Option Y) → PMF (c.Reply Y × (X → Option Y))
  | .ask x, T => lazyHost (V := fun _ => Y) (fun _ => unif Y) x T
  | .set p, T => p.bind fun z => (unif Y).map fun y => (z, if new then update T z.1 (some y) else T)
theorem set_eq_law (new : Bool) (p : Reprogram.Player X D Y α) (T) : Reprogram.law new p T = (lawWith (setHost new) p T).map Prod.fst := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_map Prod.fst (a, T)).symm
  | draw p k ih => rw [Reprogram.law, lawWith, PMF.map_bind]; exact congrArg p.bind (funext fun b => ih b T)
  | ask c k ih =>
    cases c with
    | ask x =>
      rw [Reprogram.law, lawWith, setHost, lazyHost]
      cases T x with
      | some v => simp only [PMF.pure_bind]; exact ih _ _
      | none => simp only [PMF.bind_map, PMF.map_bind]; exact congrArg (unif Y).bind (funext fun v => ih _ _)
    | set p =>
      rw [Reprogram.law, lawWith, setHost]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind]
      exact congrArg p.bind (funext fun z => congrArg (unif Y).bind (funext fun y => ih _ _))
theorem set_apply (new : Bool) (p : Reprogram.Player X D Y α) (T) (a : α) :
    Reprogram.law new p T a = mean (setHost new) p T fun r => if r.1 = a then 1 else 0 := by rw [set_eq_law, map_fst_apply]
/-- The host of the game ReprogramMany. -/
def freshHost (new : Bool) : (c : ReprogramMany.Call X D) → (X → Option Y) → PMF (c.Reply Y × (X → Option Y))
  | .ask x, T => lazyHost (V := fun _ => Y) (fun _ => unif Y) x T
  | .set p, T => p.map fun z => (z, fun x => if new ∧ x ∈ z.1 then none else T x)
theorem fresh_eq_law (new : Bool) (p : ReprogramMany.Player X D Y α) (T) :
    ReprogramMany.law new p T = (lawWith (freshHost new) p T).map Prod.fst := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_map Prod.fst (a, T)).symm
  | draw p k ih => rw [ReprogramMany.law, lawWith, PMF.map_bind]; exact congrArg p.bind (funext fun b => ih b T)
  | ask c k ih =>
    cases c with
    | ask x =>
      rw [ReprogramMany.law, lawWith, freshHost, lazyHost]
      cases T x with
      | some v => simp only [PMF.pure_bind]; exact ih _ _
      | none => simp only [PMF.bind_map, PMF.map_bind]; exact congrArg (unif Y).bind (funext fun v => ih _ _)
    | set p =>
      rw [ReprogramMany.law, lawWith, freshHost]
      simp only [PMF.bind_map, PMF.map_bind]
      exact congrArg p.bind (funext fun z => ih _ _)
theorem fresh_apply (new : Bool) (p : ReprogramMany.Player X D Y α) (T) (a : α) :
    ReprogramMany.law new p T a = mean (freshHost new) p T fun r => if r.1 = a then 1 else 0 := by rw [fresh_eq_law, map_fst_apply]
/-- The host of Reprogram in the world where nothing is set. It also sums the largest masses. -/
def massHost : (c : Reprogram.Call X D) → (X → Option Y) × ℝ≥0∞ → PMF (c.Reply Y × (X → Option Y) × ℝ≥0∞)
  | .ask x, u => (lazyHost (V := fun _ => Y) (fun _ => unif Y) x u.1).map fun r => (r.1, r.2, u.2)
  | .set p, u => p.map fun z => (z, u.1, u.2 + ⨆ x, p.map Prod.fst x)
theorem tsum_map_mul' {β γ : Type} (p : PMF β) (f : β → γ) (φ : γ → ℝ≥0∞) : ∑' c, p.map f c * φ c = ∑' b, p b * φ (f b) :=
  (tsum_bind_mul' p _ φ).trans (tsum_congr fun b => congrArg _ (tsum_pure_mul' (f b) φ))
theorem masses_eq_mean (p : Reprogram.Player X D Y α) (T) (e : ℝ≥0∞) :
    e + Reprogram.masses p T = mean massHost p (T, e) fun r => r.2.2 := by
  have spread {β : Type} (p : PMF β) (e : ℝ≥0∞) (F : β → ℝ≥0∞) : e + ∑' b, p b * F b = ∑' b, p b * (e + F b) := by
    simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  induction p generalizing T e with
  | ret a => rw [mean_ret, Reprogram.masses, add_zero]
  | draw p k ih => rw [mean_draw, Reprogram.masses, spread]; exact tsum_congr fun b => by rw [ih]
  | ask c k ih =>
    cases c with
    | ask x =>
      rw [mean_ask, Reprogram.masses, massHost, lazyHost, tsum_map_mul']
      dsimp only
      cases T x with
      | some v => rw [tsum_pure_mul']; exact ih _ _ _
      | none => rw [tsum_map_mul', spread]; exact tsum_congr fun b => by rw [ih]
    | set p => rw [mean_ask, Reprogram.masses, massHost, tsum_map_mul', ← add_assoc, spread]; exact tsum_congr fun b => by rw [ih]

/-! ## Real -/
theorem real_form (g : (x : Q) → R x) (val : Prog Q R S.V → S.V) (E : α → Prop) {o ok} {t : Tree S Q R α} {q d n}
    (c : t.Caps o ok q d n) (ψ) : 0 ≤ t.real g val E ψ ∧ .ofReal (t.real g val E ψ) =
      t.form (fixedHost g) (fun _ => val) (fun r => if E r.1 then 1 else 0) ψ () := by
  induction t generalizing ψ q d n with
  | ret a => by_cases e : E a <;> simp [Tree.real, Tree.form, e, mass_nonneg]
  | draw p k ih =>
    have pos (b) : 0 ≤ (p b).toReal * (k b).real g val E ψ := by
      by_cases hb : p b = 0
      · simp [hb]
      · exact mul_nonneg ENNReal.toReal_nonneg (ih b (c b hb) ψ).1
    refine ⟨tsum_nonneg pos, ?_⟩
    rw [Tree.real, Tree.form, ENNReal.ofReal_tsum_of_nonneg pos (summable_pmf p (c := mass ψ) (fun b hb => (ih b (c b hb) ψ).1)
      fun b hb => (ENNReal.ofReal_le_ofReal_iff (mass_nonneg ψ)).1 ((ih b (c b hb) ψ).2.trans_le
        (form_le_mass _ _ (c b hb) (fun y => by split <;> simp) ψ ())))]
    refine tsum_congr fun b => ?_
    by_cases hb : p b = 0
    · simp [hb]
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top b), (ih b (c b hb) ψ).2]
  | ask x k ih => rw [Tree.real, Tree.form, fixedHost, tsum_pure_mul']; exact ih _ (c.2 _) ψ
  | act m op k ih =>
    refine ⟨Finset.sum_nonneg fun i _ => (ih i (c.2 i) _).1, ?_⟩
    rw [Tree.real, Tree.form, ENNReal.ofReal_sum_of_nonneg fun i _ => (ih i (c.2 i) _).1]
    exact Finset.sum_congr rfl fun i _ => (ih i (c.2 i) _).2
  | layer l f k ih => exact ih c.2.2.2 _
theorem real_holds : Real := by
  intro I Q α R A o enc q d h i g E val c hv
  have e : (fixed g (A.shadow i)).toOuterMeasure {a | E a} =
      mean (fixedHost g) (A.shadow i) () fun r => if E r.1 then 1 else 0 := by
    rw [← fixed_mean g _ fun a => if E a then 1 else 0, PMF.toOuterMeasure_apply]
    exact tsum_congr fun a => by by_cases ha : E a <;> simp [ha]
  rw [e, Attacker.shadow, mean_eq_form _ (fun _ => val) _ (c.2 i) ?_ c.1, ← (real_form g val E (c.2 i) _).2,
    ENNReal.toReal_ofReal (real_form g val E (c.2 i) _).1]
  rintro f s ⟨x, _, rfl⟩
  rw [hv, lawWith, fixedHost, PMF.pure_bind, lawWith]
end Quantum
