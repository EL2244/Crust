import Refine.MoulinMajorityFull.Proof.ClaimFedGame
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common MeasureTheory
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

instance (z : Point) : DiscreteMeasurableSpace z.Ans := ⟨fun _ => trivial⟩
instance (z : Point) : Countable z.Ans := by
  rcases z with z | f
  · cases z <;> infer_instance
  · cases f <;> infer_instance

variable (k : Kit G) (L : PlainRelay G α β) (out : β → D G (Bool × Win)) (last : LayerOutput G β → State G → X Bool)
def backZ : Point → (beside k L out last).Z
  | .inl z => .inr (.inr (.inl (.inr (.inr z))))
  | .inr f => .inr (.inr (.inr (.inl f)))
theorem backZ_inj : Injective (backZ k L out last) := by
  intro w w' h
  rcases w with z | f <;> rcases w' with z' | f' <;> simp only [backZ] at h <;> cases h <;> rfl
def tabAt (T : (z : (beside k L out last).Z) → Option ((beside k L out last).V z)) : (w : Point) → Option w.Ans
  | .inl z => T (backZ k L out last (.inl z))
  | .inr f => T (backZ k L out last (.inr f))
theorem tabAt_none : tabAt k L out last (fun _ => none) = fun _ => none := by
  funext w; rcases w with z | f <;> rfl
theorem lazy_ask_some {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {v : V z} (k : V z → Prog Z V γ)
    {T : (z : Z) → Option (V z)} (h : T z = some v) : lazy ν (.ask z k) T = lazy ν (k v) T := by simp [lazy, h]
theorem lazy_ask_none {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} (k : V z → Prog Z V γ)
    {T : (z : Z) → Option (V z)} (h : T z = none) :
    lazy ν (.ask z k) T = (ν z).bind fun v => lazy ν (k v) (update T z (some v)) := by simp [lazy, h]
theorem tabAt_upd [DecidableEq (beside k L out last).Z] (T : (z : (beside k L out last).Z) → Option ((beside k L out last).V z)) (w : Point)
    (v : Option ((beside k L out last).V (backZ k L out last w))) (w' : Point) (hw : w' ≠ w) :
    tabAt k L out last (update T (backZ k L out last w) v) w' = tabAt k L out last T w' := by
  rcases w' with z' | f' <;>
    exact Function.update_of_ne (f := T) (v := v) (fun h => hw (backZ_inj k L out last h))
theorem tabAt_ora [dZ : DecidableEq (beside k L out last).Z] [dP : DecidableEq Point]
    (T : (z : (beside k L out last).Z) → Option ((beside k L out last).V z)) (z : Ora) (v : z.Ans) :
    tabAt k L out last (update T (backZ k L out last (.inl z)) (some v)) = update (tabAt k L out last T) (.inl z) (some v) := by
  funext w
  by_cases e : w = .inl z
  · subst e
    exact (Function.update_self (f := T) (backZ k L out last (.inl z)) (some v)).trans
      (Function.update_self (f := tabAt k L out last T) (Sum.inl z : Point) (some v)).symm
  · exact (tabAt_upd k L out last T _ _ w e).trans (Function.update_of_ne (f := tabAt k L out last T) (v := some v) e).symm
theorem tabAt_fn [dZ : DecidableEq (beside k L out last).Z] [dP : DecidableEq Point]
    (T : (z : (beside k L out last).Z) → Option ((beside k L out last).V z)) (f : Fun) (v : f.Ans) :
    tabAt k L out last (update T (backZ k L out last (.inr f)) (some v)) = update (tabAt k L out last T) (.inr f) (some v) := by
  funext w
  by_cases e : w = .inr f
  · subst e
    exact (Function.update_self (f := T) (backZ k L out last (.inr f)) (some v)).trans
      (Function.update_self (f := tabAt k L out last T) (Sum.inr f : Point) (some v)).symm
  · exact (tabAt_upd k L out last T _ _ w e).trans (Function.update_of_ne (f := tabAt k L out last T) (v := some v) e).symm
theorem lazy_via (p : Prog (beside k L out last).Z (beside k L out last).V γ) :
    ∀ T, lazy (beside k L out last).ν p T = lazy Point.dist (p.via (toPoint k L out last)) (tabAt k L out last T) := by
  induction p with
  | ret a => intro T; rfl
  | draw q f ih => intro T; exact congrArg q.bind (funext fun b => ih b T)
  | ask z f ih =>
    intro T
    rcases z with e | e | ((e | e | z) | f' | e)
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · show _ = lazy Point.dist (Prog.ask (Sum.inl z : Point) fun r => (f r).via (toPoint k L out last)) (tabAt k L out last T)
      cases h : T (backZ k L out last (.inl z)) with
      | some v => exact (lazy_ask_some _ f h).trans ((ih v T).trans (lazy_ask_some Point.dist (fun r => (f r).via (toPoint k L out last))
          (show tabAt k L out last T (Sum.inl z) = some v from h)).symm)
      | none =>
        refine (lazy_ask_none _ f h).trans (Eq.trans ?_ (lazy_ask_none Point.dist (fun r => (f r).via (toPoint k L out last))
          (show tabAt k L out last T (Sum.inl z) = none from h)).symm)
        exact congrArg _ (funext fun v => (ih v _).trans (congrArg (lazy Point.dist _) (tabAt_ora (dZ := fun a b => propDecidable (a = b)) (dP := fun a b => propDecidable (a = b)) k L out last T z v)))
    · show _ = lazy Point.dist (Prog.ask (Sum.inr f' : Point) fun r => (f r).via (toPoint k L out last)) (tabAt k L out last T)
      cases h : T (backZ k L out last (.inr f')) with
      | some v => exact (lazy_ask_some _ f h).trans ((ih v T).trans (lazy_ask_some Point.dist (fun r => (f r).via (toPoint k L out last))
          (show tabAt k L out last T (Sum.inr f') = some v from h)).symm)
      | none =>
        refine (lazy_ask_none _ f h).trans (Eq.trans ?_ (lazy_ask_none Point.dist (fun r => (f r).via (toPoint k L out last))
          (show tabAt k L out last T (Sum.inr f') = none from h)).symm)
        exact congrArg _ (funext fun v => (ih v _).trans (congrArg (lazy Point.dist _) (tabAt_fn (dZ := fun a b => propDecidable (a = b)) (dP := fun a b => propDecidable (a = b)) k L out last T f' v)))
    · exact e.elim
theorem pt_of (r : Rest) (d : Drawn) : (Tables.of k r d).pt = d := by
  funext w; rcases w with z | f <;> rfl
theorem avg_ind (q : PMF Bool) : avg q (fun b => if b then 1 else 0) = q true := by
  simp [avg, tsum_fintype]
theorem lazy_beside (r : Rest) (p : Prog (beside k L out last).Z (beside k L out last).V Bool) :
    lazy (beside k L out last).ν p (fun _ => none) true = ∫⁻ d, fixed (tabOf k L out last (Tables.of k r d)) p true ∂Drawn.dist := by
  rw [lazy_via, tabAt_none, ← avg_ind, lazy_eq_integral]
  refine lintegral_congr fun d => ?_
  rw [avg_ind]
  have e : cover (fun _ => none) d = d := by funext w; rfl
  rw [e, ← fixed_toPoint k L out last (Tables.of k r d), pt_of]
theorem measurable_beside (r : Rest) (p : Prog (beside k L out last).Z (beside k L out last).V Bool) :
    Measurable fun d : Drawn => fixed (tabOf k L out last (Tables.of k r d)) p true := by
  have e : (fun d : Drawn => fixed (tabOf k L out last (Tables.of k r d)) p true) =
      fun d => avg (fixed d (p.via (toPoint k L out last))) fun b => if b then 1 else 0 := by
    funext d; rw [avg_ind, ← fixed_toPoint k L out last (Tables.of k r d), pt_of]
  rw [e]; exact measurable_fixed _ _
end Refine.MoulinMajorityFull
