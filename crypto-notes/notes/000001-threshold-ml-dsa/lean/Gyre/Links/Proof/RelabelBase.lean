import Gyre.Links.Proof.FollowCore
import Gyre.Links.Proof.RedrawTop
/-! # Tables that are whole on one part and drawn as read on the other -/
noncomputable section
namespace Gyre.Links.Shape
open Common Classical Function
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (P : Z → Prop)

/-- The host that answers from `g` on `P`, and as a random oracle elsewhere. -/
def mixed (g : (z : Z) → V z) (z : Z) (T : Tab V) : PMF (V z × Tab V) := if P z then .pure (g z, T) else ro ν z T
def passes (z : Z) (T : Tab V) : Prog Z V (V z × Tab V) := if P z then (·, T) <$> call z else match T z with
  | some v => pure (v, T)
  | none => (fun v => (v, update T z (some v))) <$> sample (ν z)
theorem fixed_passes (g : (z : Z) → V z) (c : Prog Z V α) (T : Tab V) :
    fixed g (c.serve (passes ν P) T) = lawWith (mixed ν P g) c T := by
  rw [fixed_serve]; congr 1; funext z T
  unfold passes mixed; split
  · rfl
  · cases e : T z with
    | none => rw [ro_none ν e]; rfl
    | some v => rw [ro_some ν e]; rfl
theorem lazy_passes (c : Prog Z V α) (T U : Tab V) :
    lazy ν (Prod.fst <$> c.serve (passes ν P) T) U = lazy ν c fun z => if P z then U z else T z := by
  induction c generalizing T U with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T U)
  | ask x k ih =>
    by_cases h : P x
    · have : Prod.fst <$> (Prog.ask x k).serve (passes ν P) T = .ask x fun r => Prod.fst <$> (k r).serve (passes ν P) T := by
        simp only [Prog.serve, passes, if_pos h]; rfl
      rw [this]; simp only [lazy, if_pos h, ih]
      cases U x with
      | some v => rfl
      | none =>
        refine congrArg (ν x).bind (funext fun v => congrArg _ (funext fun z => ?_))
        by_cases e : z = x
        · subst e; simp [h]
        · simp [update_of_ne e]
    · simp only [lazy, if_neg h]
      cases e : T x with
      | some v =>
        have : Prod.fst <$> (Prog.ask x k).serve (passes ν P) T = Prod.fst <$> (k v).serve (passes ν P) T := by
          simp only [Prog.serve, passes, if_neg h, e]; rfl
        rw [this, ih]
      | none =>
        have : Prod.fst <$> (Prog.ask x k).serve (passes ν P) T =
            .draw (ν x) fun v => Prod.fst <$> (k v).serve (passes ν P) (update T x (some v)) := by
          simp only [Prog.serve, passes, if_neg h, e]; rfl
        rw [this]; simp only [lazy, ih]
        refine congrArg _ (funext fun v => congrArg _ (funext fun z => ?_))
        by_cases e : z = x
        · subst e; simp [h]
        · simp [update_of_ne e]
theorem lazy_map (f : α → β) (c : Prog Z V α) (T : Tab V) : lazy ν (f <$> c) T = (lazy ν c T).map f := by
  induction c generalizing T with
  | ret a => exact (PMF.pure_map f a).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show lazy ν (.ask x fun r => f <$> k r) T = _
    simp only [lazy, ih]; split
    · rfl
    · rw [PMF.map_bind]
theorem lazy_le_of_mixed [∀ z, Countable (V z)] (c : Prog Z V α) (c' : Prog Z V β) (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞)
    (h : ∀ g, mean (lawWith (mixed ν P g) c fun _ => none) (fun r => F r.1) ≤ mean (lawWith (mixed ν P g) c' fun _ => none) fun r => F' r.1) :
    mean (lazy ν c fun _ => none) F ≤ mean (lazy ν c' fun _ => none) F' := by
  have e {γ : Type} (c : Prog Z V γ) : (lazy ν c fun _ => none) = (lazy ν (c.serve (passes ν P) fun _ => none) fun _ => none).map Prod.fst := by
    rw [← lazy_map, lazy_passes]; simp
  rw [e c, e c', mean_map, mean_map]
  exact lazy_le_of_fixed ν _ _ _ _ fun g => by rw [fixed_passes, fixed_passes]; exact h g
/-- A program on the first family of tables, among all tables. -/
theorem lazy_inl {Z' : Type} {V' : Z' → Type} (ν : (z : Z ⊕ Z') → PMF (Two V V' z)) (c : Prog Z V α) (T : Tab (Two V V')) :
    lazy ν (c.via fun a => call (R := Two V V') (.inl a)) T = lazy (fun a => ν (.inl a)) c fun a => T (.inl a) := by
  induction c generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    show lazy ν (.ask (.inl x) fun r => (k r).via _) T = _
    simp only [lazy, ih]
    cases T (.inl x) with
    | some v => rfl
    | none =>
      refine congrArg (ν (.inl x)).bind (funext fun v => congrArg _ (funext fun z => ?_))
      by_cases e : z = x
      · subst e; simp
      · rw [update_of_ne e, @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa using e)]
theorem Path.and {Q : Type} {R : Q → Type} {ok ok' : Q → Prop} {ans : (x : Q) → R x → Prop} {post : α → Prop} {c : Prog Q R α}
    (h : Path ok ans post c) (h' : Path ok' (fun _ _ => True) (fun _ => True) c) : Path ok' ans post c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact ⟨h'.1, fun r a => ih r (h.2 r a) (h'.2 r trivial)⟩
end Gyre.Links.Shape
