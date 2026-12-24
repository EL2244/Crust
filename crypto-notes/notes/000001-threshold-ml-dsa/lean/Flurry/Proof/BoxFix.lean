import Flurry.Statement.Vectors
import ShortLived.Commit
import Flurry.Proof.Base.Plan
import Common.Oracle
import Common.Prog
import Common.OracleGames.Proof.Law
import Common.Dist
import Common.Tools.Mean
import Common.Laws
import Common.OracleGames.Proof.Relabel
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.Mean
/-! # Oracles read through a map of points that depends on another family of oracles -/
noncomputable section
open Common
namespace Flurry.Box
open Classical Function
open scoped ENNReal
variable {Z Z' A B Q α β σ : Type} {V : Z → Type} {V' : Z' → Type} {VA : A → Type} {VB : B → Type} {R : Q → Type}

theorem fix_pure (g : (z : Z) → V z) (a : α) : fixed g (pure a : Prog Z V α) = .pure a := rfl
theorem fix_bind (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem fix_map (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := by
  rw [map_eq_bind, fix_bind]; rfl
theorem fix_sample (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem fix_call (g : (z : Z) → V z) (z : Z) : fixed g (call z) = .pure (g z) := rfl
/-- The mean of fin at the end of a run of p under h on fixed oracles. -/
def fval (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    ℝ≥0∞ := mean (fixed g (p.serve h s)) fun r => fin r.1 r.2
section
variable (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → ℝ≥0∞)
theorem fval_ret (a : α) (s : σ) : fval g h fin (.ret a) s = fin a s := mean_pure _ _
theorem fval_draw (p : PMF β) (k : β → Prog Q R α) (s : σ) :
    fval g h fin (.draw p k) s = mean p fun b => fval g h fin (k b) s := mean_bind _ _ _
theorem fval_ask (x : Q) (k : R x → Prog Q R α) (s : σ) :
    fval g h fin (.ask x k) s = mean (fixed g (h x s)) fun r => fval g h fin (k r.1) r.2 :=
  (congrArg (mean · _) (fix_bind g (h x s) fun r => (k r.1).serve h r.2)).trans (mean_bind _ _ _)
end

/-- Two fixed families as one. -/
def both (g : (z : Z) → V z) (g' : (z : Z') → V' z) : (c : Z ⊕ Z') → Two V V' c | .inl z => g z | .inr z => g' z
/-- The program with the first family answered by g. -/
def plug (g : (z : Z) → V z) : Prog (Z ⊕ Z') (Two V V') α → Prog Z' V' α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => plug g (k b)
  | .ask (.inl z) k => plug g (k (g z))
  | .ask (.inr z) k => .ask z fun v => plug g (k v)
theorem fixed_plug (g : (z : Z) → V z) (g' : (z : Z') → V' z) (p : Prog (Z ⊕ Z') (Two V V') α) :
    fixed g' (plug g p) = fixed (both g g') p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask c k ih => cases c <;> exact ih _
theorem fixed_keeps (g : (z : Z) → V z) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (T : Tab V') :
    fixed g (Prod.fst <$> p.serve (keeps ν') T) = lazy ν' (plug g p) T := by
  show fixed g ((p.serve (keeps ν') T).bind fun r => .ret r.1) = _
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask c k ih =>
    cases c with
    | inl z => exact ih _ T
    | inr z =>
      cases h : T z with
      | some v => rw [plug, lazy_ask_some _ h, ← ih, Prog.serve, keeps, h]; rfl
      | none =>
        rw [plug, lazy_ask_none _ h, Prog.serve, keeps, h]
        exact congrArg (ν' z).bind (funext fun v => ih v (update T z (some v)))
theorem fixed_renamed (e : A → B) (m : (a : A) → VB (e a) → VA a) (g : (b : B) → VB b) (p : Prog A VA α) :
    fixed g (renamed e m p) = fixed (fun a => m a (g (e a))) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask c k ih => exact ih _
/-- The distributions of two families as one. -/
def laws (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (c : Z ⊕ Z') → PMF (Two V V' c)
  | .inl z => ν z | .inr z => ν' z
theorem lazy_two (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) :
    lazy (laws ν ν') p (fun _ => none) =
      lazy ν (Prod.fst <$> p.serve (keeps ν') fun _ => none) fun _ => none := by
  refine ((Common.moved _ _ _ _ _ ν ν' p (fun _ => none) fun _ => none).trans ?_).symm
  congr 1
  funext c; cases c <;> rfl
/-- At each value g of the first family, the points A are read at the points e g of B. -/
theorem lazy_le_composed [∀ z, Countable (V z)] [∀ b, Countable (VB b)] (ν : (z : Z) → PMF (V z))
    (νA : (a : A) → PMF (VA a)) (νB : (b : B) → PMF (VB b)) (e : ((z : Z) → V z) → A → B)
    (m : ∀ g a, VB (e g a) → VA a) (inj : ∀ g, Injective (e g)) (law : ∀ g a, (νB (e g a)).map (m g a) = νA a)
    (p : Prog (Z ⊕ A) (Two V VA) α) (q : Prog (Z ⊕ B) (Two V VB) β) (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞)
    (h : ∀ g gb, mean (fixed (both g fun a => m g a (gb (e g a))) p) φ ≤ mean (fixed (both g gb) q) φ') :
    mean (lazy (laws ν νA) p fun _ => none) φ ≤ mean (lazy (laws ν νB) q fun _ => none) φ' := by
  rw [lazy_two, lazy_two]
  refine averaged _ _ _ _ ν _ _ φ φ' fun g => ?_
  rw [fixed_keeps, fixed_keeps, ← lazy_renamed (inj g) (law g) (plug g p) (fun _ => none) (fun _ => none) fun _ => rfl]
  refine averaged _ _ _ _ νB _ _ φ φ' fun gb => ?_
  rw [fixed_renamed, fixed_plug, fixed_plug]
  exact h g gb
end Flurry.Box
