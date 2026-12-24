import Ogive.Proof.Core.LoopOneGrid
import Common.Tools.Encoding
import Common.Tools.Prog
/-! # The means of the ideal attempt, of one trial and of the simulator's attempt -/
noncomputable section
namespace Ogive.Core.Loop
open Classical Function Common Common.Hop
open Finset hiding image
open scoped ENNReal
open Rime.Constants (wide onCoset)
open RimeCapped (coin mean_coin)
attribute [local irreducible] Rime.cells Row.choose sampleInBall
variable {ρ : Row} {M : Model ρ} (A : Mat) (g : Table) (G : Bytes → Out) (r : M.Rest) (star : Vec 6 Fq) (k : M.Kind) (x : M.Known) (off : ρ.Wrap)

theorem base_take (o : Out) : base g (take 48 o) = pure (g fun i => o (i.castLE (by decide))) := by
  have : (fun i : Fin 48 => (take 48 o).getD i 0) = fun i => o (i.castLE (by decide)) := by
    funext i
    rw [List.getD_eq_getElem _ _ (by rw [length_take48]; exact i.2)]
    simp only [take, List.getElem_take, List.getElem_ofFn]; rfl
  simp only [base, length_take48, if_true, this]
theorem challenges_at (o : Fin 8 → Out) :
    (each 8 fun j => sampleInBall <$> base g (take 48 (o j))) = pure fun j => g.at (o j) := by
  simp only [base_take, map_pure]; exact each_pure _
theorem fixed_draw {α β : Type} (p : PMF α) (f : α → P β) : fixed G (sample p >>= f) = p.bind fun a => fixed G (f a) := rfl
abbrev Values (ρ : Row) := Fin 3 → ρ.Value
abbrev Outs := Fin 8 → Out
def pk (u : Vec 5 ℤ) (v : Values ρ) (o : Outs) : Option (Fin 8) :=
  ρ.choose M.f (star + image A (M.rest r)) (Sim.cellsAt (ρ := ρ) A (M.sum A k x off v) u) fun j => g.at (o j)
def plan (u : Vec 5 ℤ) (v : Values ρ) (o : Outs) (J : Option (Fin 8)) (z : Option (Vec 5 ℤ)) : Plan M :=
  ⟨v, M.sum A k x off v, some u, o, J.map fun j => ⟨take 48 (o j), g.at (o j)⟩, z⟩
def rate (o : Out) : ℝ≥0∞ := .ofReal (M.rate A r k x (g.at o))
def norate (o : Out) : ℝ≥0∞ := .ofReal (1 - M.rate A r k x (g.at o))
abbrev others (k : M.Kind) : Finset (Fin 3) := (M.hidden k).erase (M.lead k)
def aim (o : Out) (v : Values ρ) : Vec 6 Fq := scale (g.at o) star + ∑ i ∈ others k, ρ.point (v i)
def sumLaw (o : Out) : PMF Pair := wide #(M.hidden k) ρ.V (M.centre r k (g.at o))
def solved (o : Out) (v : Values ρ) (z : Pair) : Values ρ := update v (M.lead k) (ρ.value (image A z - aim g star k o v))
/-- The mean over uniform values and eight values of the hash. -/
def both (ψ : Values ρ → Outs → ℝ≥0∞) : ℝ≥0∞ := mean (Sim.values (M.hidden k)) fun v => mean (unif Outs) (ψ v)
variable (F : Plan M → ℝ≥0∞) (u : Vec 5 ℤ)
/-- The parts of the ideal attempt that pass and that do not. -/
def part : ℝ≥0∞ := both k fun v o => (pk A g r star k x off u v o).elim 0 fun J => rate A g r k x (o J) *
  mean (onCoset A (sumLaw g r k (o J)) (scale (g.at (o J)) star + ∑ i ∈ M.hidden k, ρ.point (v i))) fun z =>
    F (plan A g k x off u v o (some J) (some z.1))
def rest : ℝ≥0∞ := both k fun v o => (pk A g r star k x off u v o).elim (F (plan A g k x off u v o none none)) fun J =>
  norate A g r k x (o J) * F (plan A g k x off u v o (some J) none)
def blank : ℝ≥0∞ := both k fun v o => F ⟨v, M.sum A k x off v, none, o, none, none⟩
theorem part_one : part A g r star k x off (fun _ => 1) u = passes A g r star k x off u := by
  unfold part passes both
  refine congrArg _ (funext fun v => congrArg _ (funext fun o => ?_))
  beta_reduce
  rw [pickAt, show ρ.choose _ _ _ _ = pk A g r star k x off u v o from rfl]
  cases pk A g r star k x off u v o <;> simp only [Option.elim, Option.map_none, Option.map_some, rate, mean_const, mul_one]
variable (hr : ∀ c, 0 ≤ M.rate A r k x c ∧ M.rate A r k x c ≤ 1)
include hr
theorem mean_ideal : mean (idealPlan A g r star k x off) F = mean M.shift fun u =>
    u.elim (blank A k x off F) fun u => rest A g r star k x off F u + part A g r star k x off F u := by
  simp only [idealPlan, mean_bind']
  rw [mean_comm]
  refine congrArg _ (funext fun u => ?_)
  rcases u with _ | u
  · simp only [Option.bind_none, Option.elim, mean_pure']; rfl
  simp only [Option.elim_some, rest, part, both, ← mean_add, Option.bind_some]
  refine congrArg _ (funext fun v => congrArg _ (funext fun o => ?_))
  rw [pickAt, show ρ.choose _ _ _ _ = pk A g r star k x off u v o from rfl]
  rcases pk A g r star k x off u v o with _ | J
  · simp only [Option.map_none, Option.elim, mean_pure', add_zero]; rfl
  · simp only [Option.map_some, Option.elim, mean_bind', mean_pure', mean_coin (hr _).1 (hr _).2, if_true, Bool.false_eq_true, if_false,
      mean_const]
    exact add_comm _ _
theorem mean_plan (φ : Option (Plan M) → ℝ≥0∞) : mean (fixed G (Sim.plan A (base g) r star k x off)) φ = mean M.shift fun u =>
    u.elim (blank A k x off fun p => φ (some p)) fun u => rest A g r star k x off (fun p => φ (some p)) u +
      passes A g r star k x off u * mean (fixed G (Sim.again A (base g) r star k x off u M.trials)) φ := by
  simp only [Sim.plan, fixed_draw, mean_bind]
  rw [funext fun v => mean_comm (unif Outs) M.shift _, mean_comm]
  refine congrArg _ (funext fun u => ?_)
  rcases u with _ | u
  · simp only [Option.elim, fixed_pure, mean_pure]; rfl
  simp only [Option.elim_some, ← part_one]
  simp only [rest, part, both, ← mean_add, ← mean_mul_const, Row.pickOn, challenges_at, LawfulMonad.pure_bind, fixed_draw,
    mean_bind]
  refine congrArg _ (funext fun v => congrArg _ (funext fun o => ?_))
  rw [show ρ.choose _ _ _ _ = pk A g r star k x off u v o from rfl]
  rcases pk A g r star k x off u v o with _ | J
  · simp only [Option.map_none, Option.elim, mean_pure', Bool.false_eq_true, if_false, fixed_pure, mean_pure, zero_mul, add_zero]; rfl
  · simp only [Option.map_some, Option.elim, mean_coin (hr _).1 (hr _).2, if_true, Bool.false_eq_true, if_false, fixed_pure, mean_pure,
      mean_const, mul_one]
    exact add_comm _ _
/-- What a trial gives, if going on has the value a. -/
def after (φ : Option (Plan M) → ℝ≥0∞) (a : ℝ≥0∞) (J : Fin 8) (v : Values ρ) (o : Outs) (z : Pair) : ℝ≥0∞ :=
  if pk A g r star k x off u v o = some J then rate A g r k x (o J) * φ (some (plan A g k x off u v o (some J) (some z.1))) +
    norate A g r k x (o J) * a else a
theorem mean_again (φ : Option (Plan M) → ℝ≥0∞) (n : ℕ) : mean (fixed G (Sim.again A (base g) r star k x off u (n + 1))) φ =
    mean (unif (Fin 8)) fun J => mean (unif Out) fun out => mean (Sim.values (others k)) fun v =>
      mean (drawOn ρ A #(M.hidden k) (M.centre r k (g.at out)) (aim g star k out v)) fun z => z.elim (φ none) fun z => mean (unif Outs) fun o =>
        after A g r star k x off u φ (mean (fixed G (Sim.again A (base g) r star k x off u n)) φ) J (solved A g star k out v z) (update o J out) z := by
  rw [Sim.again, fixed_draw, mean_bind, mean_unif_prod]
  refine congrArg _ (funext fun J => congrArg _ (funext fun out => ?_))
  have e1 : sampleInBall (g fun i => out (i.castLE (by decide))) = g.at out := by rw [Table.at]
  simp only [base_take g out, challenges_at, LawfulMonad.pure_bind, fixed_draw, mean_bind, e1]
  refine congrArg _ (funext fun v => congrArg _ (funext fun z => ?_))
  rcases z with _ | z
  · exact mean_pure _ _
  simp only [Option.elim_some, fixed_draw, mean_bind, mean_coin (hr _).1 (hr _).2]
  refine congrArg _ (funext fun o => ?_)
  unfold after
  by_cases h : pk A g r star k x off u (solved A g star k out v z) (update o J out) = some J
  · rw [if_pos h, if_pos ⟨h, trivial⟩, if_neg fun c => Bool.false_ne_true c.2, fixed_pure, mean_pure]
    simp only [rate, norate, plan, update_self, Option.map_some]; rfl
  · rw [if_neg h, if_neg fun c => h c.1, if_neg fun c => h c.1, ← add_mul, ← ENNReal.ofReal_add (hr _).1 (sub_nonneg.2 (hr _).2)]
    simp only [add_sub_cancel, ENNReal.ofReal_one, one_mul]
end Ogive.Core.Loop
