import Ogive.Proof.Three.BaseHop
import AllLive.Proof.Tools.Aside
/-! # Mixed tables: one family of cells is fixed, and the other is drawn as it is read -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Z Z₁ Z₂ α : Type} {V : Z → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type}

/-- The first family reads the table g. -/
def fixLeft (V₁ : Z₁ → Type) (g : (z : Z) → V z) : (c : Z ⊕ Z₁) → Prog Z₁ V₁ (Two V V₁ c) | .inl z => pure (g z) | .inr z => call z
theorem fixed_keeps (ν₁ : (z : Z₁) → PMF (V₁ z)) (g : (z : Z) → V z) (p : Prog (Z ⊕ Z₁) (Two V V₁) α) (T : Tab V₁) :
    fixed g (p.serve (keeps ν₁) T) = lazyT ν₁ (p.via (fixLeft V₁ g)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with z | z
    · exact ih (g z) T
    · show fixed g (keeps ν₁ (.inr z) T >>= fun r => (k r.1).serve (keeps ν₁) r.2) = lazyT ν₁ (.ask z fun r => (k r).via (fixLeft V₁ g)) T
      cases h : T z with
      | some v => rw [lazyT_ask_some _ h]; simp only [keeps, h]; exact ih v T
      | none =>
        rw [lazyT_ask_none _ h]; simp only [keeps, h]
        rw [fixed_bind, fixed_map, fixed_sample, PMF.bind_map]
        exact congrArg _ (funext fun v => ih v _)
theorem fixed_aside' (ν₁ : (z : Z₁) → PMF (V₁ z)) (g : (z : Z) → V z) (p : Prog (Z ⊕ Z₁) (Two V V₁) α) :
    fixed g (aside ν₁ p) = lazy ν₁ (p.via (fixLeft V₁ g)) fun _ => none := by rw [aside, fixed_map, fixed_keeps, lazy_eq_map]
/-- **Two programs that share a family of cells.** A bound at each table for the shared cells is a bound. -/
theorem lazy_le_sides [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (ν₁ : (z : Z₁) → PMF (V₁ z)) (ν₂ : (z : Z₂) → PMF (V₂ z))
    (p : Prog (Z ⊕ Z₁) (Two V V₁) Bool) (p' : Prog (Z ⊕ Z₂) (Two V V₂) Bool)
    (h : ∀ g, lazy ν₁ (p.via (fixLeft V₁ g)) (fun _ => none) true ≤ lazy ν₂ (p'.via (fixLeft V₂ g)) (fun _ => none) true) :
    lazy (Common.laws ν ν₁) p (fun _ => none) true ≤ lazy (Common.laws ν ν₂) p' (fun _ => none) true := by
  rw [AllLive.Proof.lazy_aside, AllLive.Proof.lazy_aside]
  exact lazy_le_of_fixed ν fun g => by rw [fixed_aside', fixed_aside']; exact h g
/-- Special cells go to the second family. -/
def sorted (sp : Z → Prop) (z : Z) : Prog (Z ⊕ Z) (Two V V) (V z) :=
  if sp z then call (R := Two V V) (.inr z) else call (R := Two V V) (.inl z)
theorem lazy_sorted (ν ν' : (z : Z) → PMF (V z)) (sp : Z → Prop) (p : Prog Z V α) (T : Tab V) (T' : Tab (Two V V))
    (e : ∀ z, T z = if sp z then T' (.inr z) else T' (.inl z)) :
    lazy (Common.laws ν ν') (p.via (sorted sp)) T' = lazy (fun z => if sp z then ν' z else ν z) p T := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T T' e)
  | ask z k ih =>
    have ez := e z
    have go [DecidableEq (Z ⊕ Z)] (c : Z ⊕ Z) (v : V z) (u : Two V V c) (hc : c = if sp z then .inr z else .inl z) (hu : HEq u v) (y : Z) :
        update T z (some v) y = if sp y then update T' c (some u) (.inr y) else update T' c (some u) (.inl y) := by
      by_cases d : y = z
      · subst d
        by_cases s : sp y <;> simp only [s, if_true, if_false] at hc ⊢ <;> subst hc <;> rw [update_self, update_self, eq_of_heq hu]
      · have (y' : Z ⊕ Z) (hy : y' = .inl y ∨ y' = .inr y) : y' ≠ c := by
          rcases hy with rfl | rfl <;> split_ifs at hc <;> simp [hc, d]
        rw [update_of_ne d, e y, update_of_ne (this _ (.inl rfl)), update_of_ne (this _ (.inr rfl))]
    show lazy _ (sorted sp z >>= fun r => (k r).via (sorted sp)) T' = _
    by_cases s : sp z
    · rw [if_pos s] at ez
      rw [show sorted sp z = call (R := Two V V) (.inr z) from if_pos s]
      show lazy _ (.ask (Sum.inr z) fun r => (k r).via (sorted sp)) T' = _
      cases h : T z with
      | some v => rw [lazy_ask_some _ h, lazy_ask_some _ (ez.symm.trans h)]; exact ih v T T' e
      | none =>
        rw [lazy_ask_none _ h, lazy_ask_none _ (ez.symm.trans h), if_pos s]
        exact congrArg _ (funext fun v => ih v _ _ (@go (fun _ _ => propDecidable _) (.inr z) v v (if_pos s).symm .rfl))
    · rw [if_neg s] at ez
      rw [show sorted sp z = call (R := Two V V) (.inl z) from if_neg s]
      show lazy _ (.ask (Sum.inl z) fun r => (k r).via (sorted sp)) T' = _
      cases h : T z with
      | some v => rw [lazy_ask_some _ h, lazy_ask_some _ (ez.symm.trans h)]; exact ih v T T' e
      | none =>
        rw [lazy_ask_none _ h, lazy_ask_none _ (ez.symm.trans h), if_neg s]
        exact congrArg _ (funext fun v => ih v _ _ (@go (fun _ _ => propDecidable _) (.inl z) v v (if_neg s).symm .rfl))
theorem via_sorted (sp : Z → Prop) (g : (z : Z) → V z) (p : Prog Z V α) : (p.via (sorted sp)).via (fixLeft V g) = p.via (fixOff sp g) := by
  rw [via_via]; congr 1; funext z; unfold sorted fixOff; split_ifs <;> rfl
/-- The laws may differ on the special cells. -/
theorem lazy_le_mixed [∀ z, Countable (V z)] {ν ν' : (z : Z) → PMF (V z)} (sp : Z → Prop) (same : ∀ z, ¬ sp z → ν' z = ν z) (p p' : Prog Z V Bool)
    (h : ∀ g, lazy ν (p.via (fixOff sp g)) (fun _ => none) true ≤ lazy ν' (p'.via (fixOff sp g)) (fun _ => none) true) :
    lazy ν p (fun _ => none) true ≤ lazy ν' p' (fun _ => none) true := by
  have a := lazy_sorted ν ν sp p (fun _ => none) (fun _ => none) fun _ => (ite_self _).symm
  have b := lazy_sorted ν ν' sp p' (fun _ => none) (fun _ => none) fun _ => (ite_self _).symm
  rw [show (fun z => if sp z then ν z else ν z) = ν from funext fun _ => ite_self _] at a
  rw [show (fun z => if sp z then ν' z else ν z) = ν' from funext fun z => by split_ifs with s; exacts [rfl, (same z s).symm]] at b
  rw [← a, ← b]
  exact lazy_le_sides ν ν ν' _ _ fun g => by rw [via_sorted, via_sorted]; exact h g
theorem mixes : Mixes := fun _ _ _ _ sp p p' h => lazy_le_mixed sp (fun _ _ => rfl) p p' h
end Ogive.Three.Proof
