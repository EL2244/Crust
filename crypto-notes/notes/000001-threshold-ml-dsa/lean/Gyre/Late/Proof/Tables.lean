import Common.Tools.Law
import Common.Tools.OracleTable
import Common.OracleGames.Main
/-! # One family of random oracles read through two, on fixed tables -/
noncomputable section
namespace Gyre.Late
open Common Classical Function
open scoped ENNReal
variable {Q Z Z' X σ τ α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {Y : X → Type}

def drawing (h : (x : Q) → τ → PMF (R x × τ)) : (x : Q ⊕ Z) → τ → Prog Z V (Two R V x × τ)
  | .inl x, s => sample (h x s)
  | .inr z, s => (·, s) <$> call z
def fixedly (g : (z : Z) → V z) (h : (x : Q) → τ → PMF (R x × τ)) : (x : Q ⊕ Z) → τ → PMF (Two R V x × τ)
  | .inl x, s => h x s
  | .inr z, s => .pure (g z, s)
theorem fixed_drawing (g : (z : Z) → V z) (h : (x : Q) → τ → PMF (R x × τ)) (P : Prog (Q ⊕ Z) (Two R V) α) (t : τ) :
    fixed g (P.serve (drawing h) t) = lawWith (fixedly g h) P t := by
  rw [fixed_serve]; congr 1
  funext x t
  rcases x with x | z
  · exact PMF.bind_pure _
  · rfl
theorem aside_lazy_from (ν : (z : Z) → PMF (V z)) (h : (x : Q) → τ → PMF (R x × τ)) (P : Prog (Q ⊕ Z) (Two R V) α) (t : τ) (T) :
    lawWith h (Prod.fst <$> P.serve (keeps ν) T) t = lazy ν (P.serve (drawing h) t) T := by
  induction P generalizing t T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b t T)
  | ask x k ih =>
    rcases x with x | z
    · exact congrArg (h x t).bind (funext fun r => ih r.1 r.2 T)
    · show lawWith h (Prod.fst <$> (keeps ν (.inr z) T >>= fun r => (k r.1).serve (keeps ν) r.2)) t =
        lazy ν (.ask z fun v => (k v).serve (drawing h) t) T
      rcases hz : T z with _ | v
      · simp only [keeps, lazy, hz]; exact congrArg (ν z).bind (funext fun v => ih v t _)
      · simp only [keeps, lazy, hz]; exact ih v t T
theorem aside_lazy (ν : (z : Z) → PMF (V z)) (h : (x : Q) → τ → PMF (R x × τ)) (P : Prog (Q ⊕ Z) (Two R V) α) (t : τ) :
    lawWith h (aside ν P) t = lazy ν (P.serve (drawing h) t) fun _ => none := aside_lazy_from ν h P t _
theorem averaged' [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (p' : Prog Z V β) (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞)
    (h : ∀ g, mean (fixed g p) φ ≤ mean (fixed g p') φ') : mean (lazy ν p fun _ => none) φ ≤ mean (lazy ν p' fun _ => none) φ' :=
  averaged Z α β V ν p p' φ φ' h
def still (g : (z : Z) → V z) (z : Z) (_ : Unit) : PMF (V z × Unit) := .pure (g z, ())
theorem fixed_still (g : (z : Z) → V z) (p : Prog Z V α) : fixed g p = (lawWith (still g) p ()).map Prod.fst := fixed_eq_lawWith g p
def join (g : (z : Z) → V z) (g' : (z : Z') → V' z) : (z : Z ⊕ Z') → Two V V' z | .inl z => g z | .inr z => g' z
theorem fixed_join (g : (z : Z) → V z) (g' : (z : Z') → V' z) (p : Prog (Z ⊕ Z') (Two V V') α) :
    lawWith (fixedly g' (still g)) p () = (fixed (join g g') p).map (·, ()) := by
  induction p with
  | ret a => exact (PMF.pure_map (fun x : α => (x, ())) a).symm
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, ih]
  | ask x k ih => rcases x with x | z <;> exact (PMF.pure_bind _ _).trans (ih _)
theorem fixed_relabel {Z₂ : Type} {V₂ : Z₂ → Type} (g : (z : Z₂) → V₂ z) (e : Z → Z₂) (m : (z : Z) → V₂ (e z) → V z) (p : Prog Z V α) :
    fixed g (Prod.fst <$> p.serve (fun z _ => (fun v => (m z v, ())) <$> call (e z)) ()) = fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _

def both (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (z : Z ⊕ Z') → PMF (Two V V' z) | .inl z => ν z | .inr z => ν' z
section Two
set_option linter.unusedSectionVars false
variable [∀ z, Countable (V z)] [∀ z, Countable (V' z)] (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
  (e : Z' → Z ⊕ Z') (m : (z : Z') → Two V V' (e z) → V' z) (he : Injective e)
  (hm : ∀ z, (both ν ν' (e z)).map (m z) = ν' z)
  (k : (x : Q) → τ → PMF (R x × τ)) (t : τ) (P : Prog (Q ⊕ Z') (Two R V') α)
  (A : Prog (X ⊕ Z') (Two Y V') β) (ans : (x : X) → σ → Prog (Q ⊕ Z) (Two R V) (Y x × σ)) (s : σ)
/-- The program on one family, as a program on two. -/
def spread : Prog Z V (α × τ) :=
  aside ν' (Prod.fst <$> (P.serve (drawing k) t).serve (fun z _ => (fun v => (m z v, ())) <$> call (R := Two V V') (e z)) ())
include he hm in
theorem law_spread : lawWith k (aside ν' P) t = lazy ν (spread ν' e m k t P) fun _ => none := by
  rw [aside_lazy, spread, aside, moved, ← relabelled Z' (Z ⊕ Z') _ V' (Two V V') ν' (both ν ν') e m _ he
    hm]
  congr 1 <;> funext z <;> cases z <;> rfl
theorem fixed_spread (g : (z : Z) → V z) (φ : α × τ → ℝ≥0∞) : mean (fixed g (spread ν' e m k t P)) φ =
    mean (lazy ν' ((Prod.fst <$> (P.serve (drawing k) t).serve (fun z _ => (fun v => (m z v, ())) <$> call (R := Two V V') (e z)) ()).serve
      (drawing (still g)) ()) fun _ => none) fun r => φ r.1 := by
  rw [fixed_still, spread, aside_lazy, mean_map]
theorem fixed_nested (g : (z : Z) → V z) (φ : (β × σ) × τ → ℝ≥0∞) : mean (fixed g (((aside ν' A).serve ans s).serve (drawing k) t)) φ =
    mean (lazy ν' (A.serve (drawing (under (fixedly g k) ans)) (s, t)) fun _ => none) fun r => φ ((r.1, r.2.1), r.2.2) := by
  rw [fixed_drawing, mean_lawWith_serve, aside_lazy]
theorem fixed_inner (g : (z : Z) → V z) (g' : (z : Z') → V' z) (φ : α × τ → ℝ≥0∞) :
    mean (fixed g' ((Prod.fst <$> (P.serve (drawing k) t).serve (fun z _ => (fun v => (m z v, ())) <$> call (R := Two V V') (e z)) ()).serve
      (drawing (still g)) ())) (fun r => φ r.1) = mean (lawWith (fixedly (fun z => m z (join g g' (e z))) k) P t) φ := by
  rw [fixed_drawing, fixed_join, mean_map, fixed_relabel, fixed_drawing]
include he hm in
theorem one_le_two (φ : α × τ → ℝ≥0∞) (φ' : (β × σ) × τ → ℝ≥0∞)
    (h : ∀ g g', mean (lawWith (fixedly (fun z => m z (join g g' (e z))) k) P t) φ ≤
      mean (lawWith (fixedly g' (under (fixedly g k) ans)) A (s, t)) fun r => φ' ((r.1, r.2.1), r.2.2)) :
    mean (lawWith k (aside ν' P) t) φ ≤ mean (lawWith k (aside ν ((aside ν' A).serve ans s)) t) φ' := by
  rw [law_spread ν ν' e m he hm, aside_lazy]
  refine averaged' ν _ _ _ _ fun g => ?_
  rw [fixed_spread, fixed_nested]
  refine averaged' ν' _ _ _ _ fun g' => ?_
  rw [fixed_inner, fixed_drawing]; exact h g g'
include he hm in
theorem two_le_one (φ : α × τ → ℝ≥0∞) (φ' : (β × σ) × τ → ℝ≥0∞)
    (h : ∀ g g', (mean (lawWith (fixedly g' (under (fixedly g k) ans)) A (s, t)) fun r => φ' ((r.1, r.2.1), r.2.2)) ≤
      mean (lawWith (fixedly (fun z => m z (join g g' (e z))) k) P t) φ) :
    mean (lawWith k (aside ν ((aside ν' A).serve ans s)) t) φ' ≤ mean (lawWith k (aside ν' P) t) φ := by
  rw [law_spread ν ν' e m he hm, aside_lazy]
  refine averaged' ν _ _ _ _ fun g => ?_
  rw [fixed_spread, fixed_nested]
  refine averaged' ν' _ _ _ _ fun g' => ?_
  rw [fixed_inner, fixed_drawing]; exact h g g'
end Two
end Gyre.Late
