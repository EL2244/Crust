import Common.Tools.OracleTable
import Common.Tools.Given
import Common.Tools.Prog
/-! # Key generation: private oracles and the oracles of the game as one table -/
noncomputable section
namespace Graupel.Keygen.Whole.Start
open Classical Function Common
open scoped ENNReal
variable {Q Z Z' α σ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-- Two tables as one. -/
def merge (t : Tab V) (t' : Tab V') : Tab (Two V V') | .inl z => t z | .inr z => t' z
theorem merge_left {_ : DecidableEq Z} {_ : DecidableEq (Z ⊕ Z')} (t : Tab V) (t' : Tab V') (z : Z) (v : Option (V z)) :
    merge (update t z v) t' = update (merge t t') (.inl z) v := by
  funext y
  rcases y with y | y
  · by_cases e : y = z
    · subst e; simp [merge]
    · rw [update_of_ne fun h => e (Sum.inl.inj h)]; exact update_of_ne e ..
  · rw [update_of_ne Sum.inr_ne_inl]; rfl
theorem merge_right {_ : DecidableEq Z'} {i : DecidableEq (Z ⊕ Z')} (t : Tab V) (t' : Tab V') (z : Z') (v : Option (V' z)) :
    merge t (update t' z v) = update (merge t t') (.inr z) v := by
  funext y
  rcases y with y | y
  · rw [update_of_ne Sum.inl_ne_inr]; rfl
  · by_cases e : y = z
    · subst e; simp [merge]
    · rw [update_of_ne fun h => e (Sum.inr.inj h)]; exact update_of_ne e ..
theorem merge_none : merge (V := V) (V' := V') (fun _ => none) (fun _ => none) = fun _ => none := by
  funext y; cases y <;> rfl

variable (d : (z : Z ⊕ Z') → PMF (Two V V' z))
/-- A program on the first family leaves the second table alone. -/
theorem law_left (p : Prog Z V α) (t : Tab V) (t' : Tab V') :
    lawWith (ro d) (p.via fun x => call (Sum.inl x)) (merge t t') =
      (lawWith (ro fun z => d (.inl z)) p t).map fun r => (r.1, merge r.2 t') := by
  rw [lawWith_via]
  refine (lawWith_abs (h := ro fun z => d (.inl z)) (fun t => merge t t') (fun z t => ?_) p t).symm
  rw [lawWith_call]
  cases h : t z with
  | none =>
    rw [ro_none _ h, ro_none d (z := .inl z) h, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => congrArg (v, ·) (merge_left ..))
  | some v => rw [ro_some _ h, ro_some d (z := .inl z) h]; exact PMF.pure_map ..

/-- Private oracles above a host give the law of a host that passes their calls to the second table. -/
theorem law_both (h : (x : Q) → σ → Prog Z V (R x × σ))
    (h' : (x : Q ⊕ Z') → σ → Prog (Z ⊕ Z') (Two V V') (Two R V' x × σ))
    (left : ∀ x u, h' (.inl x) u = (h x u).via fun x => call (Sum.inl x))
    (right : ∀ z u, h' (.inr z) u = (·, u) <$> call (Sum.inr z))
    (p : Prog (Q ⊕ Z') (Two R V') α) (u : σ) (t : Tab V) (t' : Tab V') :
    lawWith (ro d) (p.serve h' u) (merge t t') =
      (lawWith (ro fun z => d (.inl z)) ((p.serve (keeps fun z => d (.inr z)) t').serve h u) t).map
        fun r => ((r.1.1.1, r.1.2), merge r.2 r.1.1.2) := by
  induction p using Prog.induction_do generalizing u t t' with
  | hp a => simp only [serve_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => exact (congrArg l.bind (funext fun b => ih b u t t')).trans (PMF.map_bind ..).symm
  | hc x k ih =>
    rw [serve_seq, serve_seq, serve_call, serve_call, serve_seq, lawWith_seq, lawWith_seq, PMF.map_bind]
    rcases x with x | z
    · rw [left, law_left, PMF.bind_map, keeps, serve_map, serve_call, lawWith_map, PMF.bind_map]
      exact congrArg _ (funext fun r => ih ..)
    · rw [right, lawWith_map, lawWith_call, PMF.bind_map, keeps]
      cases e : t' z with
      | none =>
        rw [ro_none d (z := .inr z) e, PMF.bind_map]
        refine Eq.trans ?_ (PMF.bind_bind ..).symm
        refine congrArg _ (funext fun v => Eq.trans ?_ (PMF.pure_bind ..).symm)
        refine Eq.trans ?_ (ih v u t (update t' z (some v)))
        erw [merge_right (i := fun a b => propDecidable (a = b))]; rfl
      | some v =>
        rw [ro_some d (z := .inr z) e, PMF.pure_bind]
        simp only [serve_pure, lawWith_pure, PMF.pure_bind]
        exact ih ..

/-- The same for a run that ends with a program on the first family. -/
theorem mean_aside {β : Type} (h : (x : Q) → σ → Prog Z V (R x × σ))
    (h' : (x : Q ⊕ Z') → σ → Prog (Z ⊕ Z') (Two V V') (Two R V' x × σ))
    (left : ∀ x u, h' (.inl x) u = (h x u).via fun x => call (Sum.inl x))
    (right : ∀ z u, h' (.inr z) u = (·, u) <$> call (Sum.inr z))
    (p : Prog (Q ⊕ Z') (Two R V') α) (u : σ) (t : Tab V) (k : α × σ → Prog Z V β) (ψ : β → ℝ≥0∞) :
    mean (lawWith (ro fun z => d (.inl z)) ((aside (fun z => d (.inr z)) p).serve h u >>= k) t) (fun r => ψ r.1) =
      mean (lawWith (ro d) (p.serve h' u >>= fun r => (k r).via fun x => call (Sum.inl x)) (merge t fun _ => none))
        fun r => ψ r.1 := by
  rw [mean_lawWith_seq, mean_lawWith_seq, law_both d h h' left right, mean_map, aside, serve_map, mean_lawWith_map]
  exact congrArg _ (funext fun r => by rw [law_left, mean_map])
end Graupel.Keygen.Whole.Start
