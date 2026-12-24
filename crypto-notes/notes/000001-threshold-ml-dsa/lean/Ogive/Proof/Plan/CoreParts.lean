import Ogive.Proof.Plan.Core
/-! # The core: two steps in parts -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop Real
open Finset hiding image
open scoped ENNReal
open Rime.Constants (Good ec)
variable {ρ : Row} {M : Model ρ}

/-! ## The tuple: new values at the placing, and then drawn early -/
abbrev Cover := Bytes → Option Out
def look (g : Table) (T : Cover) (y : Bytes) : P Out := (T y).elim (base g y) pure
/-- The core on the table, where a placing draws the eight values and writes them. -/
def freshAnswer (Λ : Laws M) (w : Start) : (c : Call M) → State M × Cover → P (c.Reply × State M × Cover)
  | .hash y, s => (·, s) <$> look w.g s.2 y
  | .place j mu, (σ, T) => match σ.key, σ.attempts[j]? with
    | some r, some (k, x, .complete y v) => if mu.length = 64 then do
        let u ← sample M.shift; let o ← sample (unif (Fin 8 → Out))
        let p := u.bind fun u => pickAt (ρ := ρ) M.f w.g (vector w.a.2 w.s r) (Sim.cellsAt (ρ := ρ) w.a.2 v u) o
        let b ← sample (p.elim (pure false) fun p => Λ.verdict w.a.2 r w.s k x p.c y)
        let next : Stage := match p, b with | some p, true => .passed ((∑ i, y i).1 + scale p.c w.s.1) | _, _ => .done
        pure (some (u, p, b), { σ with attempts := σ.attempts.set j (k, x, next), placed := mu :: σ.placed },
          u.elim T fun u => Sim.write T (inputs mu (Sim.cellsAt (ρ := ρ) w.a.2 v u)) o)
      else pure (none, σ, T)
    | _, _ => pure (none, σ, T)
  | c, (σ, T) => (fun y => (y.1, y.2, T)) <$> (answer Λ w.a.2 w.s c σ).via (base w.g)
def fresh (Even : Table → Prop) (χ : PMF Pair) (Λ : Laws M) : Play M :=
  onTable Even χ true ((⟨none, [], []⟩, fun _ => none) : State M × Cover) (·.1.key.isSome) (freshAnswer Λ)
    fun w o s => s.1.key.elim (pure false) fun r => forged (look w.g s.2) (.of w.a (vector w.a.2 w.s r)) s.1.placed o
/-- The values at the inputs of a placing are new, unless an input is old. -/
def Freshens : Prop := FreshInputs → ∀ (ρ : Row) (M : Model ρ) (Λ : Laws M) Even χ (B : Caller M) (n : ℕ),
  (∃ out, M.shift = unless' out (boxInt 5 (-4) 8)) → (∀ a, Law.Calls Call.isHash (B a) n) →
  (strict Even χ Λ).chance B ≤ M.cap * (n + 8 * M.cap) / 2 ^ 830 + (fresh Even χ Λ).chance B
/-- What a placing draws may be drawn at the completion. -/
def Early : Prop := ∀ (ρ : Row) (M : Model ρ) (Λ : Laws M) Even χ (B : Caller M), (fresh Even χ Λ).chance B ≤ (tupled Even χ Λ).chance B
theorem tuples_of (a : Freshens) (b : Early) : Tuples := fun h ρ M Λ Even χ B n s c =>
  (a h ρ M Λ Even χ B n s c).trans (add_le_add_right (b ρ M Λ Even χ B) _)

/-! ## The loop of one attempt -/
/-- The ideal attempt against the simulator's, on functions of the plan that are at most 1. -/
def LoopOne : Prop := GridDraws → ∀ (ρ : Row) (M : Model ρ) A g (G : Bytes → Out) r star k x off (r₀ : ℝ) (F : Plan M → ℝ≥0∞),
  1183 ^ 2 < ρ.V → ρ.Gridded → Good A → M.lead k ∈ M.hidden k → (∀ c, 0 ≤ M.rate A r k x c ∧ M.rate A r k x c ≤ 1) → 0 ≤ r₀ → r₀ ≤ 1 →
  (∀ u, passes A g r star k x off u ≠ 0 → .ofReal r₀ ≤ passes A g r star k x off u) → (∀ p, F p ≤ 1) →
  mean (idealPlan A g r star k x off) F ≤ .ofReal (ec ^ 2) * (mean (fixed G (Sim.plan A (base g) r star k x off)) (·.elim 0 F) +
    .ofReal ((1 - r₀ / (8 * ec)) ^ M.trials) + .ofReal (if ρ.L = 0 then 0 else M.trials / 2 ^ 700))
/-- The calls of both reductions. -/
def Calls : Prop := ∀ (ρ : Row) (M : Model ρ) (B : Caller M) (n : ℕ), (∀ a, Law.Calls Call.isHash (B a) n) → ∀ a t,
  Law.Calls (fun _ => true) (toKey B a t) (n + (8 + 9 * M.trials) * M.cap + 6) ∧
    Law.Calls (fun _ => true) (toTarget B a t) (n + (8 + 9 * M.trials) * M.cap + 6)
end Ogive.Core
