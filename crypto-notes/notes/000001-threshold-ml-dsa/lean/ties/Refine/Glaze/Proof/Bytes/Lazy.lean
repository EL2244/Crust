import Common.Threshold.Proof.Average
import Common.Tools.Prog
import Common.Laws
/-! # Oracles with more data behind a point -/
noncomputable section
namespace Refine.Glaze.Play.Cells
open Classical Function Common
variable {Z S P α : Type} {V : Z → Type}
attribute [-instance] instDecidableEqSum

theorem lazy_congr {ν ν' : (z : Z) → PMF (V z)} (p : Prog Z V α) : ∀ T : (z : Z) → Option (V z), (∀ z, T z = none → ν z = ν' z) →
    lazy ν p T = lazy ν' p T := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun T h => congrArg q.bind (funext fun b => ih b T h)
  | ask z k ih =>
    intro T h
    cases e : T z with
    | some v => simp only [lazy, e, ih v T h]
    | none =>
      simp only [lazy, e, h z e]
      refine congrArg _ (funext fun v => ih v _ fun y hy => h y ?_)
      by_cases c : y = z
      · subst c; simp at hy
      · rwa [update_of_ne c] at hy
/-- A value may be drawn before its first call. -/
theorem lazy_early (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (z : Z) : ∀ T : (z : Z) → Option (V z), T z = none →
    lazy ν p T = (ν z).bind fun v => lazy ν p (update T z (some v)) := by
  induction p with
  | ret a => exact fun _ _ => (PMF.bind_const _ _).symm
  | draw q k ih =>
    intro T h
    simp only [lazy]
    rw [PMF.bind_comm]
    exact congrArg q.bind (funext fun b => ih b T h)
  | ask y k ih =>
    intro T h
    by_cases c : y = z
    · subst c; simp only [lazy, h, update_self]
    cases e : T y with
    | some v => simp only [lazy, e, update_of_ne c, ih v T h]
    | none =>
      simp only [lazy, e, update_of_ne c]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun v => ?_)
      rw [ih v _ (by rwa [update_of_ne (Ne.symm c)])]
      simp only [update_comm c]

variable [Zero P] (owner : S → Option Z) (slot : Z → S → ℕ) (ν : (z : Z) → PMF (V z)) (κ : (z : Z) → V z → PMF (List P)) (u : PMF P)
abbrev Both (V : Z → Type) (P : Type) : Z ⊕ S → Type := Two V fun _ => P
/-- A cell holds the value at a point with the data behind it, or the data of a free spot. -/
abbrev Held (V : Z → Type) (P : Type) : Z ⊕ S → Type := Two (fun z => V z × List P) fun _ => P
def toCells : (y : Z ⊕ S) → Prog (Z ⊕ S) (Held V P) (Both V P y)
  | .inl z => Prod.fst <$> call (R := Held V P) (.inl z)
  | .inr y => match owner y with
    | some z => (fun c => c.2.getD (slot z y) 0) <$> call (R := Held V P) (.inl z)
    | none => call (R := Held V P) (.inr y)
abbrev Memo (Z S P : Type) := (Z → Option (List P)) × (S → Option P)
def fill : (y : Z ⊕ S) → Memo Z S P → Prog Z V (Both V P y × Memo Z S P)
  | .inl z, t => (·, t) <$> call z
  | .inr y, t => match owner y with
    | some z => do
      let x ← (t.1 z).elim (call z >>= fun v => sample (κ z v)) pure
      pure (x.getD (slot z y) 0, update t.1 z (some x), t.2)
    | none => (fun x => (x, t.1, update t.2 y (some x))) <$> (t.2 y).elim (sample u) pure
/-- The law of a cell, given what is known. -/
def law (T : (z : Z) → Option (V z)) (t : Memo Z S P) : (c : Z ⊕ S) → PMF (Held V P c)
  | .inl z => ((T z).elim (ν z) .pure).bind fun v => ((t.1 z).elim (κ z v) .pure).map (v, ·)
  | .inr y => if owner y = none then (t.2 y).elim u .pure else .pure 0

theorem lazy_set {C : Type} {U : C → Type} {μ μ' : (c : C) → PMF (U c)} (p : Prog C U α) (c : C) (x : U c) (h : μ' c = .pure x)
    (e : ∀ d ≠ c, μ d = μ' d) : lazy μ p (update (fun _ => none) c (some x)) = lazy μ' p fun _ => none := by
  rw [lazy_early μ' p c _ rfl, h, PMF.pure_bind]
  refine lazy_congr p _ fun d hd => e d ?_
  rintro rfl; simp at hd
theorem filled_eq (Q : Prog (Z ⊕ S) (Both V P) α) : ∀ T (t : Memo Z S P), (∀ z, t.1 z ≠ none → T z ≠ none) →
    lazy ν (Prod.fst <$> Q.serve (fill owner slot κ u) t) T = lazy (law owner ν κ u T t) (Q.via (toCells owner slot)) fun _ => none := by
  induction Q with
  | ret a => exact fun _ _ _ => rfl
  | draw q k ih => exact fun T t h => congrArg q.bind (funext fun b => ih b T t h)
  | ask y k ih =>
    intro T t h
    have up {z : Z} (v : V z) (x : List P) (n) : lazy ν (Prod.fst <$> (k n).serve (fill owner slot κ u) (update t.1 z (some x), t.2)) (update T z (some v)) =
        lazy (law owner ν κ u T t) ((k n).via (toCells owner slot)) (update (fun _ => none) (.inl z) (some (v, x))) := by
      rw [ih n _ _ fun d hd => ?_]
      · refine (lazy_set _ _ _ (by simp only [law, update_self, Option.elim_some, PMF.pure_bind, PMF.pure_map]) ?_).symm
        rintro (d | d) c
        · have : d ≠ z := fun e => c (by rw [e])
          simp only [law, update_of_ne this]
        · rfl
      · by_cases c : d = z
        · subst c; simp
        · simp only [update_of_ne c] at hd ⊢; exact h d hd
    rcases y with z | y
    · have half (v : V z) : lazy ν (Prod.fst <$> (k v).serve (fill owner slot κ u) t) (update T z (some v)) =
          ((t.1 z).elim (κ z v) .pure).bind fun x =>
            lazy (law owner ν κ u T t) ((k v).via (toCells owner slot)) (update (fun _ => none) (.inl z) (some (v, x))) := by
        rw [ih v _ t fun d hd => ?_, lazy_early _ _ (.inl z) _ rfl]
        · simp only [law, update_self, Option.elim_some, PMF.pure_bind, PMF.bind_map]
          refine congrArg _ (funext fun x => ?_)
          refine lazy_congr ((k v).via (toCells owner slot)) (update (fun _ => none) (.inl z) (some (v, x))) ?_
          rintro (d | d) c
          · have : d ≠ z := by rintro rfl; simp at c
            simp only [law, update_of_ne this]
          · rfl
        · by_cases c : d = z
          · subst c; simp
          · rw [update_of_ne c]; exact h d hd
      show lazy ν (.ask z fun v => Prod.fst <$> (k v).serve _ t) T =
        lazy _ (Prog.ask (R := Held V P) (.inl z) fun c => (k c.1).via (toCells owner slot)) _
      simp only [lazy]
      cases e : T z with
      | none => simp only [law, e, Option.elim_none, PMF.bind_bind, PMF.bind_map, half]; rfl
      | some v =>
        have := half v
        rw [← e, update_eq_self] at this
        simp only [law, e, Option.elim_some, PMF.pure_bind, PMF.bind_map, this]; rfl
    cases o : owner y with
    | some z =>
      have l : (Prog.ask (.inr y) k).via (toCells owner slot) = .ask (.inl z) fun c => (k (c.2.getD (slot z y) 0)).via (toCells owner slot) := by
        simp only [Prog.via, toCells, o]; rfl
      rw [l]
      simp only [Prog.serve, fill, o, lazy]
      cases e' : t.1 z with
      | some x =>
        obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 (h z (by simp [e']))
        have := up v x (x.getD (slot z y) 0)
        rw [← e, update_eq_self] at this
        simp only [law, e, e', Option.elim_some, PMF.pure_bind, PMF.pure_map]
        exact this
      | none =>
        show lazy ν (.ask z fun v => .draw (κ z v) fun x => Prod.fst <$> (k (x.getD (slot z y) 0)).serve _ (update t.1 z (some x), t.2)) T = _
        simp only [lazy]
        cases e : T z with
        | none => simp only [law, e, e', Option.elim_none, PMF.bind_bind, PMF.bind_map, up]; rfl
        | some v =>
          simp only [law, e, e', Option.elim_none, Option.elim_some, PMF.pure_bind, PMF.bind_map]
          refine congrArg _ (funext fun x => ?_)
          have := up v x (x.getD (slot z y) 0)
          rwa [← e, update_eq_self] at this
    | none =>
      have l : (Prog.ask (.inr y) k).via (toCells owner slot) = .ask (.inr y) fun c => (k c).via (toCells owner slot) := by
        simp only [Prog.via, toCells, o]; rfl
      have one (x : P) : lazy ν (Prod.fst <$> (k x).serve (fill owner slot κ u) (t.1, update t.2 y (some x))) T =
          lazy (law owner ν κ u T t) ((k x).via (toCells owner slot)) (update (fun _ => none) (.inr y) (some x)) := by
        rw [ih x T (t.1, update t.2 y (some x)) h]
        refine (lazy_set _ _ _ (by simp [law, o]) ?_).symm
        rintro (d | d) c
        · rfl
        · have : d ≠ y := fun e => c (by rw [e])
          simp only [law, update_of_ne this]
      rw [l]
      simp only [Prog.serve, fill, o, lazy]
      cases e : t.2 y with
      | some x => simp only [law, o, e, if_true, Option.elim_some, PMF.pure_bind]; exact one x
      | none =>
        simp only [law, o, e, if_true, Option.elim_none]
        exact congrArg u.bind (funext one)

end Refine.Glaze.Play.Cells
