import Flurry.Model.Bridge
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.Law
import Common.Tools.Law
/-! # Private random oracles beside H, as tables drawn whole

Common.Pr of a program with private oracles (aside) is the mean, over whole tables of H and of the private oracles, of its
chance under fixed answers. A pointwise bound between programs thus bounds their chances. -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Function MeasureTheory
open scoped ENNReal

variable {Z' α : Type} {V' : Z' → Type}

/-- The laws of H and of the private oracles, as one family. -/
def lawsH (ν' : (z : Z') → PMF (V' z)) : (z : Bytes ⊕ Z') → PMF (Two (fun _ : Bytes => Out) V' z)
  | .inl _ => unif Out | .inr z => ν' z
/-- The table of H and the private table, as one table. -/
def joinT (T : Bytes → Option Out) (T' : (z : Z') → Option (V' z)) : (z : Bytes ⊕ Z') → Option (Two (fun _ : Bytes => Out) V' z)
  | .inl y => T y | .inr z => T' z

theorem law_serve_keeps (ν' : (z : Z') → PMF (V' z)) (p : Prog (Bytes ⊕ Z') (Two (fun _ : Bytes => Out) V') α) (T T') :
    law (Prod.fst <$> p.serve (keeps ν') T') T = lazy (lawsH ν') p (joinT T T') := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw q k ih =>
    show law (Prog.draw q fun b => Prod.fst <$> (k b).serve (keeps ν') T') T = _
    simp only [law, lazy]
    exact congrArg q.bind (funext fun b => ih b T T')
  | ask x k ih =>
    rcases x with y | z
    · have e : Prod.fst <$> Prog.serve (keeps ν') (Prog.ask (Sum.inl y) k) T' =
          Prog.ask y fun o => Prod.fst <$> (k o).serve (keeps ν') T' := rfl
      rw [e]
      cases h : T y with
      | some o => simp only [law, lazy, joinT, h]; exact ih o T T'
      | none =>
        simp only [law, lazy, joinT, h, lawsH]
        refine congrArg _ (funext fun o => ?_)
        rw [ih]; congr 1
        funext w; rcases w with w | w
        · by_cases hw : w = y
          · subst hw; simp [joinT]
          · simp [joinT, hw]
        · simp [joinT]
    · cases h : T' z with
      | some v =>
        have e : Prod.fst <$> Prog.serve (keeps ν') (Prog.ask (Sum.inr z) k) T' = Prod.fst <$> (k v).serve (keeps ν') T' := by
          show Prod.fst <$> ((keeps ν' (.inr z) T').bind fun r => (k r.1).serve (keeps ν') r.2) = _
          simp only [keeps, h]; rfl
        rw [e, ih]; simp only [lazy, joinT, h]
      | none =>
        have e : Prod.fst <$> Prog.serve (keeps ν') (Prog.ask (Sum.inr z) k) T' =
            Prog.draw (ν' z) fun v => Prod.fst <$> (k v).serve (keeps ν') (update T' z (some v)) := by
          show Prod.fst <$> ((keeps ν' (.inr z) T').bind fun r => (k r.1).serve (keeps ν') r.2) = _
          simp only [keeps, h]; rfl
        rw [e]; simp only [law, lazy, joinT, h, lawsH]
        refine congrArg _ (funext fun v => ?_)
        rw [ih]; congr 1
        funext w; rcases w with w | w
        · simp [joinT]
        · by_cases hw : w = z
          · subst hw; simp [joinT]
          · simp [joinT, hw]

theorem law_aside (ν' : (z : Z') → PMF (V' z)) (p : Prog (Bytes ⊕ Z') (Two (fun _ : Bytes => Out) V') α) :
    law (aside ν' p) (fun _ => none) = lazy (lawsH ν') p (fun _ => none) := by
  rw [aside, law_serve_keeps]; congr 1; funext w; rcases w <;> rfl

section
variable [∀ z, MeasurableSpace (Two (fun _ : Bytes => Out) V' z)] [∀ z, DiscreteMeasurableSpace (Two (fun _ : Bytes => Out) V' z)]
  [∀ z, Countable (Two (fun _ : Bytes => Out) V' z)] (ν' : (z : Z') → PMF (V' z))

theorem law_aside_true (p : Prog (Bytes ⊕ Z') (Two (fun _ : Bytes => Out) V') Prop) :
    law (aside ν' p) (fun _ => none) True = ∫⁻ g, fixed g p True ∂whole (lawsH ν') := by
  rw [law_aside, ← mean_ind_true, ← avg_eq_mean, lazy_eq_integral]
  refine lintegral_congr fun g => ?_
  rw [avg_eq_mean, mean_ind_true]; rfl

theorem measurable_fixed_true (q : Prog (Bytes ⊕ Z') (Two (fun _ : Bytes => Out) V') Prop) :
    Measurable fun g => fixed g q True := by
  have e : (fun g => fixed g q True) = fun g => avg (fixed g q) (fun a => ind a) :=
    funext fun g => by rw [avg_eq_mean, mean_ind_true]
  rw [e]; exact measurable_fixed q _

/-- Tables drawn whole: a pointwise bound between three games with private oracles gives the bound between their chances. -/
theorem pr_aside_le (p p' p'' : Prog (Bytes ⊕ Z') (Two (fun _ : Bytes => Out) V') Prop)
    (h : ∀ g, fixed g p True ≤ fixed g p' True + fixed g p'' True) :
    Common.Pr (aside ν' p) ≤ Common.Pr (aside ν' p') + Common.Pr (aside ν' p'') := by
  simp only [Common.Pr, law_aside_true]
  have fin (q : Prog (Bytes ⊕ Z') (Two (fun _ : Bytes => Out) V') Prop) : ∫⁻ g, fixed g q True ∂whole (lawsH ν') ≠ ⊤ := by
    rw [← law_aside_true]; exact PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_add (fin p') (fin p'')]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin p', fin p''⟩) ?_
  rw [← lintegral_add_left (measurable_fixed_true p')]
  exact lintegral_mono h
end

theorem fixed_bind_eq {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p.bind f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
/-- A program whose calls a deterministic program answers: fixed answers through it. -/
theorem fixed_via_of {Z Q : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (h : (x : Q) → Prog Z V (R x))
    (g' : (x : Q) → R x) (hh : ∀ x, fixed g (h x) = .pure (g' x)) (p : Prog Q R α) : fixed g (p.via h) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih =>
    show fixed g ((h x).bind fun r => (k r).via h) = _
    rw [fixed_bind_eq, hh, PMF.pure_bind]; exact ih _

end Flurry.Model.Bridge
