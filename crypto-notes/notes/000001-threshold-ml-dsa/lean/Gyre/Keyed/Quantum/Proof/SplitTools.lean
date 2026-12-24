import Gyre.Late.Proof.Tables
import Gyre.Late.Proof.ChainLaw
import Common.Tools.Prog
/-! # Finite parts of a family of random oracles may be drawn whole -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Classical Function Prog
open scoped ENNReal
variable {I X F α τ : Type} {O : I → Type} {Y : X → Type} {V : F → Type}

def fixF (g : (z : F) → V z) : (x : X ⊕ F) → Prog X Y (Two Y V x) | .inl x => call x | .inr z => pure (g z)
def atop (T : (z : F) → Option (V z)) (g : (z : F) → V z) (z : F) : V z := (T z).getD (g z)
variable [Fintype F] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
theorem early (h : (x : X) → τ → PMF (Y x × τ)) (c : Prog (X ⊕ F) (Two Y V) α) (T) (t : τ) (φ : α → ℝ≥0∞) :
    mean (lawWith h (c.serve (keeps fun z => unif (V z)) T) t) (fun r => φ r.1.1) =
      mean (unif ((z : F) → V z)) fun g => mean (lawWith h (c.via (fixF (atop T g))) t) fun r => φ r.1 := by
  induction c generalizing T t with
  | ret a => exact (mean_pure _ _).trans ((mean_const _ _).symm.trans (congrArg _ (funext fun g => (mean_pure (a, t) fun r : α × τ => φ r.1).symm)))
  | draw l k ih =>
    refine (mean_bind _ _ _).trans ((congrArg _ (funext fun b => ih b T t)).trans ((mean_comm _ _ _).trans ?_))
    exact congrArg _ (funext fun g => by rw [Prog.draw_eq, via_bind, via_sample, mean_lawWith_sample_seq])
  | ask x k ih =>
    rcases x with x | z
    · refine (mean_bind _ _ _).trans ((congrArg _ (funext fun b : Y x × τ => ih b.1 T b.2)).trans ((mean_comm _ _ _).trans ?_))
      exact congrArg _ (funext fun g => by rw [Prog.ask_eq, via_bind, via_call]; exact (mean_bind _ _ _).symm)
    · have e (g : (z : F) → V z) : (Prog.ask (.inr z) k).via (fixF g) = (k (g z)).via (fixF (Y := Y) g) := by
        rw [Prog.ask_eq, via_bind, via_call]; rfl
      simp only [e]
      rw [Prog.ask_eq, serve_seq, serve_call]
      rcases hT : T z with _ | v
      · simp only [keeps, hT, bind_map_left]
        rw [Late.Chain.resample z, mean_lawWith_sample_seq]
        refine congrArg _ (funext fun v => (ih v _ t).trans (congrArg _ (funext fun g => ?_)))
        have : atop T (update g z v) = atop (update T z (some v)) g := by
          funext w; by_cases hw : w = z
          · subst hw; simp [atop, hT]
          · simp [atop, hw]
        rw [this, show atop (update T z (some v)) g z = v by simp [atop]]
      · simp only [keeps, hT, pure_bind]
        rw [ih v T t]
        exact congrArg _ (funext fun g => by rw [show atop T g z = v by simp [atop, hT]])
/-- A place for each point, among other oracles or in a finite table, with a map of values. -/
abbrev Route (O : I → Type) (Y : X → Type) (V : F → Type) := (y : I) → (x : X ⊕ F) × (Two Y V x → O y)
def spot {β : Type} (g : (z : F) → V z) (s : (x : X ⊕ F) × (Two Y V x → β)) : Prog X Y β := s.2 <$> fixF g s.1
def Route.read (e : Route O Y V) (g : (z : F) → V z) (y : I) : Prog X Y (O y) := spot g (e y)
section
omit [Fintype F] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
variable {β : Type} (g : (z : F) → V z)
theorem spot_ite (c : Prop) [Decidable c] (a b : (x : X ⊕ F) × (Two Y V x → β)) : spot g (if c then a else b) = if c then spot g a else spot g b :=
  apply_ite _ _ _ _
theorem spot_left (x : X) : spot (Y := Y) g ⟨.inl x, id⟩ = call x := id_map _
theorem spot_right (z : F) : spot (Y := Y) g ⟨.inr z, id⟩ = pure (g z) := rfl
end
def Fair {β : Type} (μ : (x : X) → PMF (Y x)) (s : (x : X ⊕ F) × (Two Y V x → β)) (l : PMF β) : Prop :=
  (Late.both μ (fun z => unif (V z)) s.1).map s.2 = l
omit [Fintype F] in
theorem Fair.ite {β : Type} {μ : (x : X) → PMF (Y x)} {c : Prop} [Decidable c] {a b : (x : X ⊕ F) × (Two Y V x → β)} {l : PMF β}
    (ha : Fair μ a l) (hb : Fair μ b l) : Fair μ (if c then a else b) l := by split <;> assumption
theorem split_off (ν : (y : I) → PMF (O y)) (μ : (x : X) → PMF (Y x)) (e : Route O Y V) (he : Injective fun y => (e y).1)
    (hm : ∀ y, Fair μ (e y) (ν y)) (c : Prog I O α) (φ : α → ℝ≥0∞) :
    mean (lazy ν c fun _ => none) φ = mean (unif ((z : F) → V z)) fun g => mean (lazy μ (c.via (e.read g)) fun _ => none) φ := by
  let c' : Prog (X ⊕ F) (Two Y V) α := c.via fun y => (e y).2 <$> call (e y).1
  have e₂ : lazy ν c (fun _ => none) = lazy μ (Prod.fst <$> c'.serve (keeps fun z => unif (V z)) fun _ => none) fun _ => none := by
    rw [moved, ← relabelled _ _ _ _ _ ν (Late.both μ fun z => unif (V z)) _ (fun y => (e y).2) c he hm]
    congr 1
    · have := serve_still (fun y => (e y).2 <$> call (R := Two Y V) (e y).1) c ()
      simp only [Functor.map_map] at this
      exact (congrArg (Prod.fst <$> ·) this).trans (by rw [Functor.map_map]; exact id_map _)
    · funext x; rcases x with _ | _ <;> rfl
  rw [e₂, Late.Chain.lazy_ro, mean_map, mean_lawWith_map]
  refine (early _ c' _ _ φ).trans (congrArg _ (funext fun g => ?_))
  rw [Late.Chain.lazy_ro, mean_map, via_via]
  congr 3
end Gyre.Keyed.Typed.Lifted
