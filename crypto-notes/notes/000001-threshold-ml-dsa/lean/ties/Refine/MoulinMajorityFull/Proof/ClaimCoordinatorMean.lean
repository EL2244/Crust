import Refine.MoulinMajorityFull.Proof.ClaimCoordinatorSpec
import Refine.MoulinMajorityFull.Proof.ClaimFedLazy
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Function Shared.Games Common MeasureTheory
open scoped ENNReal
variable {G : Setup} {α γ : Type}

variable (k : Kit G) (last : α → State G → X Bool)
def toPointOn : (z : (onBytes k last).Z) → Prog Point Point.Ans ((onBytes k last).V z)
  | .inl (.inl e) => e.elim
  | .inl (.inr (.inl e)) => e.elim
  | .inl (.inr (.inr z)) => Prog.ask (Sum.inl z : Point) Prog.ret
  | .inr (.inl f) => Prog.ask (Sum.inr f : Point) Prog.ret
  | .inr (.inr e) => e.elim
def backZOn : Point → (onBytes k last).Z
  | .inl z => .inl (.inr (.inr z))
  | .inr f => .inr (.inl f)
theorem backZOn_inj : Injective (backZOn k last) := by
  intro w w' h
  rcases w with z | f <;> rcases w' with z' | f' <;> simp only [backZOn] at h <;> cases h <;> rfl
def tabAtOn (T : (z : (onBytes k last).Z) → Option ((onBytes k last).V z)) : (w : Point) → Option w.Ans
  | .inl z => T (backZOn k last (.inl z))
  | .inr f => T (backZOn k last (.inr f))
theorem tabAtOn_none : tabAtOn k last (fun _ => none) = fun _ => none := by
  funext w; rcases w with z | f <;> rfl
theorem tabAtOn_upd [DecidableEq (onBytes k last).Z] (T : (z : (onBytes k last).Z) → Option ((onBytes k last).V z)) (w : Point)
    (v : Option ((onBytes k last).V (backZOn k last w))) (w' : Point) (hw : w' ≠ w) :
    tabAtOn k last (update T (backZOn k last w) v) w' = tabAtOn k last T w' := by
  rcases w' with z' | f' <;>
    exact Function.update_of_ne (f := T) (v := v) (fun h => hw (backZOn_inj k last h))
theorem tabAtOn_ora [dZ : DecidableEq (onBytes k last).Z] [dP : DecidableEq Point]
    (T : (z : (onBytes k last).Z) → Option ((onBytes k last).V z)) (z : Ora) (v : z.Ans) :
    tabAtOn k last (update T (backZOn k last (.inl z)) (some v)) = update (tabAtOn k last T) (.inl z) (some v) := by
  funext w
  by_cases e : w = .inl z
  · subst e
    exact (Function.update_self (f := T) (backZOn k last (.inl z)) (some v)).trans
      (Function.update_self (f := tabAtOn k last T) (Sum.inl z : Point) (some v)).symm
  · exact (tabAtOn_upd k last T _ _ w e).trans (Function.update_of_ne (f := tabAtOn k last T) (v := some v) e).symm
theorem tabAtOn_fn [dZ : DecidableEq (onBytes k last).Z] [dP : DecidableEq Point]
    (T : (z : (onBytes k last).Z) → Option ((onBytes k last).V z)) (f : Fun) (v : f.Ans) :
    tabAtOn k last (update T (backZOn k last (.inr f)) (some v)) = update (tabAtOn k last T) (.inr f) (some v) := by
  funext w
  by_cases e : w = .inr f
  · subst e
    exact (Function.update_self (f := T) (backZOn k last (.inr f)) (some v)).trans
      (Function.update_self (f := tabAtOn k last T) (Sum.inr f : Point) (some v)).symm
  · exact (tabAtOn_upd k last T _ _ w e).trans (Function.update_of_ne (f := tabAtOn k last T) (v := some v) e).symm
theorem lazy_viaOn (p : Prog (onBytes k last).Z (onBytes k last).V γ) :
    ∀ T, lazy (onBytes k last).ν p T = lazy Point.dist (p.via (toPointOn k last)) (tabAtOn k last T) := by
  induction p with
  | ret a => intro T; rfl
  | draw q f ih => intro T; exact congrArg q.bind (funext fun b => ih b T)
  | ask z f ih =>
    intro T
    rcases z with ((e | e | z) | f' | e)
    · exact e.elim
    · exact e.elim
    · show _ = lazy Point.dist (Prog.ask (Sum.inl z : Point) fun r => (f r).via (toPointOn k last)) (tabAtOn k last T)
      cases h : T (backZOn k last (.inl z)) with
      | some v => exact (lazy_ask_some _ f h).trans ((ih v T).trans (lazy_ask_some Point.dist (fun r => (f r).via (toPointOn k last))
          (show tabAtOn k last T (Sum.inl z) = some v from h)).symm)
      | none =>
        refine (lazy_ask_none _ f h).trans (Eq.trans ?_ (lazy_ask_none Point.dist (fun r => (f r).via (toPointOn k last))
          (show tabAtOn k last T (Sum.inl z) = none from h)).symm)
        exact congrArg _ (funext fun v => (ih v _).trans (congrArg (lazy Point.dist _) (tabAtOn_ora (dZ := fun a b => propDecidable (a = b)) (dP := fun a b => propDecidable (a = b)) k last T z v)))
    · show _ = lazy Point.dist (Prog.ask (Sum.inr f' : Point) fun r => (f r).via (toPointOn k last)) (tabAtOn k last T)
      cases h : T (backZOn k last (.inr f')) with
      | some v => exact (lazy_ask_some _ f h).trans ((ih v T).trans (lazy_ask_some Point.dist (fun r => (f r).via (toPointOn k last))
          (show tabAtOn k last T (Sum.inr f') = some v from h)).symm)
      | none =>
        refine (lazy_ask_none _ f h).trans (Eq.trans ?_ (lazy_ask_none Point.dist (fun r => (f r).via (toPointOn k last))
          (show tabAtOn k last T (Sum.inr f') = none from h)).symm)
        exact congrArg _ (funext fun v => (ih v _).trans (congrArg (lazy Point.dist _) (tabAtOn_fn (dZ := fun a b => propDecidable (a = b)) (dP := fun a b => propDecidable (a = b)) k last T f' v)))
    · exact e.elim
theorem fixed_toPointOn (g : Tables) (p : Prog (onBytes k last).Z (onBytes k last).V γ) :
    fixed g.pt (p.via (toPointOn k last)) = fixed (tabOn k last g) p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg p.bind (funext ih)
  | ask z f ih =>
    refine (fixed_bindP g.pt _ _).trans ?_
    rcases z with (e | e | z) | f' | e
    · exact e.elim
    · exact e.elim
    · exact (PMF.pure_bind _ _).trans (ih _)
    · exact (PMF.pure_bind _ _).trans (ih _)
    · exact e.elim
theorem lazy_onBytes (r : Rest) (p : Prog (onBytes k last).Z (onBytes k last).V Bool) :
    lazy (onBytes k last).ν p (fun _ => none) true = ∫⁻ d, fixed (tabOn k last (Tables.of k r d)) p true ∂Drawn.dist := by
  rw [lazy_viaOn, tabAtOn_none, ← avg_ind, lazy_eq_integral]
  refine lintegral_congr fun d => ?_
  rw [avg_ind]
  have e : cover (fun _ => none) d = d := by funext w; rfl
  rw [e, ← fixed_toPointOn k last (Tables.of k r d), pt_of]
theorem measurable_onBytes (r : Rest) (p : Prog (onBytes k last).Z (onBytes k last).V Bool) :
    Measurable fun d : Drawn => fixed (tabOn k last (Tables.of k r d)) p true := by
  have e : (fun d : Drawn => fixed (tabOn k last (Tables.of k r d)) p true) =
      fun d => avg (fixed d (p.via (toPointOn k last))) fun b => if b then 1 else 0 := by
    funext d; rw [avg_ind, ← fixed_toPointOn k last (Tables.of k r d), pt_of]
  rw [e]; exact measurable_fixed _ _
end Refine.MoulinMajorityFull.Coordinator
