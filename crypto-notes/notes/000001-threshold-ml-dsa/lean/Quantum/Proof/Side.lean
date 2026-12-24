import Quantum.Proof.BridgeParts
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.RelayTop
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Side tables drawn whole

A relay's side oracles have any laws on any types. Each type is cut to the support of its law, which is countable, so
that the product of the laws is a measure on which means are measurable. -/
noncomputable section
namespace Quantum
open Classical Function Common MeasureTheory
open scoped ENNReal
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {S : Regs}

theorem Side.mean_ret (h : (x : Q) → σ → PMF (R x × σ)) (a : α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean h (.ret a) s φ = φ (a, s) := avg_pure _ φ
theorem Side.mean_draw {β : Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : PMF β) (k : β → Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean h (.draw p k) s φ = ∑' b, p b * mean h (k b) s φ := avg_bind p _ φ
theorem Side.mean_ask (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (k : R x → Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean h (.ask x k) s φ = ∑' r, h x s r * mean h (k r.1) r.2 φ := avg_bind (h x s) _ φ

/-- The program with its side calls answered from a table that is filled as it is read. -/
def low (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (T : Side V) : Prog Q R α := Prod.fst <$> down ν p T
variable (ν : (z : Z) → PMF (V z))
theorem aside_eq_low (p : Prog (Q ⊕ Z) (Two R V) α) : aside ν p = low ν p fun _ => none := by
  rw [aside, serve_keeps]; rfl
theorem low_ret (a : α) (T : Side V) : low (R := R) ν (.ret a) T = .ret a := rfl
theorem low_draw {β : Type} (p : PMF β) (k : β → Prog (Q ⊕ Z) (Two R V) α) (T : Side V) :
    low ν (.draw p k) T = .draw p fun b => low ν (k b) T := rfl
theorem low_left (x : Q) (k : Two R V (.inl x) → Prog (Q ⊕ Z) (Two R V) α) (T : Side V) :
    low ν (.ask (.inl x) k) T = .ask x fun r => low ν (k r) T := rfl
theorem low_some {z : Z} {v : V z} (k : Two R V (.inr z) → Prog (Q ⊕ Z) (Two R V) α) {T : Side V} (h : T z = some v) :
    low ν (.ask (.inr z) k) T = low ν (k v) T := by rw [low, down_some ν k h]; rfl
theorem low_none {z : Z} (k : Two R V (.inr z) → Prog (Q ⊕ Z) (Two R V) α) {T : Side V} (h : T z = none) :
    low ν (.ask (.inr z) k) T = .draw (ν z) fun v => low ν (k v) (update T z (some v)) := by
  rw [low, down_none ν k h]; rfl

/-- A law as a law on its support. -/
def onSupport {β : Type} (p : PMF β) : PMF p.support :=
  ⟨fun b => p b, (hasSum_subtype_iff_of_support_subset (f := fun b => p b) fun _ hb => hb).2 p.hasSum_coe_one⟩
abbrev Cell (z : Z) : Type := (ν z).support
instance (z : Z) : MeasurableSpace (Cell ν z) := ⊤
instance (z : Z) : DiscreteMeasurableSpace (Cell ν z) := ⟨fun _ => trivial⟩
instance (z : Z) : Countable (Cell ν z) := (ν z).support_countable.to_subtype
/-- The table T laid over values g inside the supports. -/
def laid (T : Side V) (g : (z : Z) → Cell ν z) : (z : Z) → V z := fun z => (T z).getD (g z).1
theorem laid_update {T : Side V} {z : Z} (h : T z = none) (g : (z : Z) → Cell ν z) (v : Cell ν z) :
    laid ν T (update g z v) = laid ν (update T z (some v.1)) g := by
  funext y
  by_cases e : y = z
  · subst e; simp [laid, h]
  · simp [laid, update_of_ne e]

variable (h : (x : Q) → σ → PMF (R x × σ))
theorem measurable_laid (p : Prog (Q ⊕ Z) (Two R V) α) (T : Side V) (s : σ) (φ : α × σ → ℝ≥0∞) :
    Measurable fun g => mean h (fixSide (laid ν T g) p) s φ := by
  induction p generalizing s with
  | ret a => simp [fixSide, Side.mean_ret]
  | draw p k ih =>
    simp only [fixSide, Side.mean_draw, tsum_support p]
    have := p.support_countable.to_subtype
    exact Measurable.tsum fun b => (ih b s).const_mul _
  | ask x k ih =>
    rcases x with x | z
    · simp only [fixSide, Side.mean_ask, tsum_support (h x s)]
      have := (h x s).support_countable.to_subtype
      exact Measurable.tsum fun r => (ih r.1.1 r.1.2).const_mul _
    · cases e : T z with
      | some v =>
        have e' (g) : laid ν T g z = v := by simp [laid, e]
        simp only [fixSide, e']; exact ih v s
      | none =>
        have e' (g) : laid ν T g z = (g z).1 := by simp [laid, e]
        simp only [fixSide, e']
        have m : Measurable fun y : Cell ν z × ((y : Z) → Cell ν y) => mean h (fixSide (laid ν T y.2) (k y.1.1)) s φ :=
          measurable_from_prod_countable_right fun v => ih v.1 s
        exact m.comp ((measurable_pi_apply z).prodMk measurable_id)
theorem mean_low (p : Prog (Q ⊕ Z) (Two R V) α) (T : Side V) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean h (low ν p T) s φ = ∫⁻ g, mean h (fixSide (laid ν T g) p) s φ ∂whole fun z => onSupport (ν z) := by
  induction p generalizing T s with
  | ret a => simp [low_ret, fixSide, Side.mean_ret]
  | draw p k ih =>
    simp only [low_draw, fixSide, Side.mean_draw, tsum_support p, ih]
    have := p.support_countable.to_subtype
    have m (b) := measurable_laid ν h (k b) T s φ
    rw [lintegral_tsum fun b : p.support => ((m b).const_mul _).aemeasurable]
    exact tsum_congr fun b => (lintegral_const_mul _ (m b)).symm
  | ask x k ih =>
    rcases x with x | z
    · simp only [low_left, fixSide, Side.mean_ask, tsum_support (h x s), ih]
      have := (h x s).support_countable.to_subtype
      have m (r : R x × σ) := measurable_laid ν h (k r.1) T r.2 φ
      rw [lintegral_tsum fun r : (h x s).support => ((m r).const_mul _).aemeasurable]
      exact tsum_congr fun r => (lintegral_const_mul _ (m r)).symm
    · cases e : T z with
      | some v =>
        have e' (g) : laid ν T g z = v := by simp [laid, e]
        simp only [low_some ν k e, fixSide, e', ih]
      | none =>
        have e' (g) : laid ν T g z = (g z).1 := by simp [laid, e]
        simp only [low_none ν k e, fixSide, e', Side.mean_draw, ih, tsum_support (ν z)]
        rw [lintegral_redraw (fun z => onSupport (ν z)) z (fun v g => mean h (fixSide (laid ν T g) (k v.1)) s φ)
          fun v => measurable_laid ν h (k v.1) T s φ]
        simp only [laid_update ν e]
        rfl

theorem sideMean : SideMean := fun Z V ν =>
  ⟨(z : Z) → Cell ν z, inferInstance, whole fun z => onSupport (ν z), inferInstance, laid ν fun _ => none,
    fun g z => (g z).2, fun _ _ _ _ p host s φ =>
      ⟨measurable_laid ν host p _ s φ, by rw [aside_eq_low]; exact mean_low ν host p _ s φ⟩⟩

/-! ## Paths and shadows on fixed tables -/
theorem walk_low {g : (z : Z) → V z} (hg : ∀ z, g z ∈ (ν z).support) (p : Prog (Q ⊕ Z) (Two R V) α) (T : Side V)
    (hT : ∀ z v, T z = some v → g z = v) {l e} (w : Walk (fixSide g p) l e) : Walk (low ν p T) l e := by
  induction p generalizing T l e with
  | ret a => exact w
  | draw p k ih =>
    rw [low_draw]; rw [fixSide] at w
    cases w with
    | stop => exact .stop _
    | draw _ _ b _ _ hb w => exact .draw _ _ b _ _ hb (ih b T hT w)
  | ask x k ih =>
    rcases x with x | z
    · rw [low_left]; rw [fixSide] at w
      cases w with
      | stop => exact .stop _
      | wait => exact .wait _ _
      | ask _ _ r _ _ w => exact .ask _ _ r _ _ (ih r T hT w)
    · rw [fixSide] at w
      cases e' : T z with
      | some v => rw [low_some ν k e', ← hT z v e']; exact ih _ T hT w
      | none =>
        rw [low_none ν k e']
        refine .draw _ _ (g z) _ _ (hg z) (ih _ _ (fun y v hy => ?_) w)
        by_cases e : y = z
        · subst e; simpa using hy
        · rw [update_of_ne e] at hy; exact hT y v hy
theorem fixSide_bind {β : Type} (g : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) α) (f : α → Prog (Q ⊕ Z) (Two R V) β) :
    fixSide g (p.bind f) = (fixSide g p).bind fun a => fixSide g (f a) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    rcases x with x | z
    · exact congrArg _ (funext ih)
    · exact ih _
theorem fixSide_each {β : Type} (g : (z : Z) → V z) (n : ℕ) (f : Fin n → Prog (Q ⊕ Z) (Two R V) β) :
    fixSide g (each n f) = each n fun i => fixSide g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fixSide g ((f 0).bind fun a => (each n fun i => f i.succ).bind fun v => .ret (Fin.cons a v : Fin (n + 1) → β)) =
      (fixSide g (f 0)).bind fun a => (each n fun i => fixSide g (f i.succ)).bind fun v => .ret (Fin.cons a v : Fin (n + 1) → β)
    rw [fixSide_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [fixSide_bind, ih]; rfl
theorem fixSide_every (g : (z : Z) → V z) (f : S.X → Prog (Q ⊕ Z) (Two R V) S.V) :
    fixSide g (every f) = every fun x => fixSide g (f x) := by
  unfold every
  rw [Law.map_eq, Law.map_eq, fixSide_bind, fixSide_each]; rfl
theorem shadow_fixSide (g : (z : Z) → V z) (t : Tree S (Q ⊕ Z) (Two R V) α) (ψ : S.Basis → ℂ) :
    (t.fixSide g).shadow ψ = fixSide g (t.shadow ψ) := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b ψ)
  | ask x k ih =>
    rcases x with x | z
    · exact congrArg _ (funext fun r => ih r ψ)
    · exact ih _ ψ
  | act m op k ih => exact congrArg _ (funext fun o => ih o _)
  | layer l f k ih =>
    change (every fun x => fixSide g (f x)).bind (fun v => (k.fixSide g).shadow (shift l v ψ)) =
      fixSide g ((every f).bind fun v => k.shadow (shift l v ψ))
    rw [fixSide_bind, fixSide_every]
    exact congrArg _ (funext fun v => ih _)
theorem sideWalk : SideWalk :=
  ⟨fun _ _ _ _ _ ν _ p _ _ hg w => by rw [aside_eq_low]; exact walk_low ν hg p _ (fun _ _ e => by cases e) w,
    fun _ _ _ _ _ _ g t ψ => shadow_fixSide g t ψ⟩
end Quantum
