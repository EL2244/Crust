import Gyre.Keyed.Quantum.Proof.SplitTools
/-! # Values of a random oracle may be drawn column by column -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Classical Function Prog
open Gyre.Keyed.Typed.Lifted (Route)
open scoped ENNReal
variable {I X A B W Z α : Type} {O : I → Type} {Y : X → Type} {V : Z → Type}

theorem lazy_early (ν : (z : Z) → PMF (V z)) (z : Z) (c : Prog Z V α) (T : Tab V) (h : T z = none) (φ : α → ℝ≥0∞) :
    mean (lazy ν c T) φ = mean (ν z) fun v => mean (lazy ν c (update T z (some v))) φ := by
  simp only [Gyre.Late.Chain.lazy_ro, mean_map]
  exact ro_early ν z c T h fun _ _ _ => rfl
theorem lazy_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {c c' : Prog Z V α} (h : ∀ g, fixed g c = fixed g c') (φ : α → ℝ≥0∞) :
    mean (lazy ν c fun _ => none) φ = mean (lazy ν c' fun _ => none) φ :=
  le_antisymm (Gyre.Late.averaged' _ _ _ _ _ fun g => by rw [h g]) (Gyre.Late.averaged' _ _ _ _ _ fun g => by rw [h g])
/-- A value is read from its column. -/
def fromColumn : (y : X ⊕ A × B) → Prog (X ⊕ A) (Two Y fun _ => B → W) (Two Y (fun _ => W) y)
  | .inl x => call (R := Two Y fun _ => B → W) (.inl x) | .inr y => (· y.2) <$> call (R := Two Y fun _ => B → W) (.inr y.1)
/-- The table of values behind a table of columns. -/
def unbundled (T : Tab (Two Y fun _ : A => B → W)) : Tab (Two Y fun _ : A × B => W)
  | .inl x => T (.inl x) | .inr y => (T (.inr y.1)).map (· y.2)
/-- The table with the places `S` of column `a` set. -/
def filled (T : Tab (Two Y fun _ : A × B => W)) (a : A) (S : Finset B) (w : B → W) : Tab (Two Y fun _ : A × B => W)
  | .inl x => T (.inl x) | .inr y => if y.1 = a ∧ y.2 ∈ S then some (w y.2) else T (.inr y)
variable [Fintype B] [Fintype W] [Nonempty W] (μ : (x : X) → PMF (Y x))
theorem fill_early (c : Prog (X ⊕ A × B) (Two Y fun _ => W) α) (T) (a : A) (h : ∀ b, T (.inr (a, b)) = none) (φ : α → ℝ≥0∞) (S : Finset B) :
    mean (lazy (Gyre.Late.both μ fun _ => unif W) c T) φ =
      mean (unif (B → W)) fun w => mean (lazy (Gyre.Late.both μ fun _ => unif W) c (filled T a S w)) φ := by
  induction S using Finset.induction_on with
  | empty =>
    have e (w) : filled T a ∅ w = T := by funext y; rcases y with x | y <;> simp [filled]
    simp only [e, mean_const]
  | insert b S hb ih =>
    rw [ih, Gyre.Late.Chain.resample (V := fun _ => W) b (fun w => mean (lazy _ c (filled T a (insert b S) w)) φ), mean_comm]
    refine congrArg _ (funext fun w => (lazy_early _ (.inr (a, b)) c _ (by simp [filled, hb, h]) φ).trans (congrArg _ (funext fun v => ?_)))
    congr 2
    funext y
    by_cases e : y = .inr (a, b)
    · subst e; simp [filled]
    simp only [ne_eq, e, not_false_eq_true, update_of_ne]
    rcases y with x | ⟨a', b'⟩
    · rfl
    · by_cases e' : a' = a
      · subst e'
        have : b' ≠ b := fun u => e (by rw [u])
        simp [filled, this]
      · simp [filled, e']
theorem bundled (c : Prog (X ⊕ A × B) (Two Y fun _ => W) α) (T) (φ : α → ℝ≥0∞) :
    mean (lazy (Gyre.Late.both μ fun _ => unif W) c (unbundled T)) φ =
      mean (lazy (Gyre.Late.both μ fun _ : A => unif (B → W)) (c.via fromColumn) T) φ := by
  induction c generalizing T with
  | ret a => rfl
  | draw l k ih => exact (mean_bind _ _ _).trans ((congrArg _ (funext fun b => ih b T)).trans (mean_bind _ _ _).symm)
  | ask y k ih =>
    rcases y with x | ⟨a, b⟩
    · show _ = mean (lazy _ (.ask (.inl x) fun v => (k v).via fromColumn) T) φ
      rcases e : T (.inl x) with _ | v
      · have e' : unbundled T (.inl x) = none := e
        simp only [lazy, e, e', mean_bind]
        refine congrArg _ (funext fun v => Eq.trans ?_ (ih v _))
        congr 2
        funext y
        rcases y with x' | y
        · by_cases u : x' = x
          · subst u; simp [unbundled]
          · simp [unbundled, u]
        · simp [unbundled]
      · have e' : unbundled T (.inl x) = some v := e
        simp only [lazy, e, e']
        exact ih v T
    · show _ = mean (lazy _ (.ask (.inr a) fun w => (k (w b)).via fromColumn) T) φ
      rcases e : T (.inr a) with _ | w
      · rw [fill_early μ _ _ a (fun _ => by simp [unbundled, e]) φ Finset.univ]
        simp only [lazy, e, mean_bind]
        refine congrArg _ (funext fun w => ?_)
        generalize hT : update T (.inr a) (some w) = T'
        have e' : filled (unbundled T) a Finset.univ w = unbundled T' := by
          subst hT
          funext y
          rcases y with x' | ⟨a', b'⟩
          · simp [unbundled, filled]
          · by_cases u : a' = a
            · subst u; simp [unbundled, filled]
            · simp [unbundled, filled, u]
        have e'' : unbundled T' (.inr (a, b)) = some (w b) := by subst hT; simp [unbundled]
        rw [e', e'']
        refine (ih (w b) T').trans ?_
        subst hT
        congr!
      · have e' : unbundled T (.inr (a, b)) = some (w b) := by simp [unbundled, e]
        simp only [lazy, e, e']
        exact ih _ T
theorem bundle_off [i : Fintype (B → W)] (ν : (y : I) → PMF (O y)) (e : Route O Y fun _ : A × B => W) (he : Injective fun y => (e y).1)
    (hm : ∀ y, (Gyre.Late.both μ (fun _ => unif W) (e y).1).map (e y).2 = ν y) (c : Prog I O α) (φ : α → ℝ≥0∞) :
    mean (lazy ν c fun _ => none) φ = mean (lazy (Gyre.Late.both μ fun _ : A => unif (B → W))
      (c.via fun y => (e y).2 <$> fromColumn (e y).1) fun _ => none) φ := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  rw [← relabelled _ _ _ _ _ ν (Gyre.Late.both μ fun _ => unif W) _ (fun y => (e y).2) c he hm]
  have := serve_still (fun y => (e y).2 <$> call (R := Two Y fun _ => W) (e y).1) c ()
  simp only [Functor.map_map] at this
  rw [this, Functor.map_map]
  refine Eq.trans ?_ ((bundled μ (c.via fun y => (e y).2 <$> call (e y).1) (fun _ => none) φ).trans ?_)
  · congr 2
    · exact id_map _
    · funext y; rcases y with _ | _ <;> rfl
  · simp only [via_via, via_map, via_call]
end Gyre.Records.Typed.Lifted
