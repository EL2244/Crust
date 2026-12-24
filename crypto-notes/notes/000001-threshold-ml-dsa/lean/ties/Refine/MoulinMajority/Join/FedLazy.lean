import Common.Hops.Proof.ToolsHold
import Refine.MoulinMajority.Join.FedRelay
import Refine.MoulinMajority.Statement.Game
open Common.Hop Moulin.Proof.Box MoulinMajority
/-! # Oracles drawn as they are read give the mean over tables drawn whole -/
noncomputable section
namespace Refine.Moulin.Fed
open Classical Function Shared.Games Common MeasureTheory
open scoped ENNReal
variable {G : Setup} {Q τ α γ : Type} {R : Q → Type}

instance (z : Point) : DiscreteMeasurableSpace z.Ans := ⟨fun _ => trivial⟩
instance (z : Point) : Countable z.Ans := by
  rcases z with z | f
  · cases z <;> infer_instance
  · cases f <;> infer_instance

variable (k : Kit G) (ρ : (x : Q) → τ → Prog (ByteMove G) ByteMove.Reply (R x × τ)) (t0 : τ) (last : α → State G → Moulin.Proof.Box.X Bool)
/-- The tables at a point. -/
def pt (X : Tables) : (z : Point) → z.Ans | .inl z => X.ora z | .inr f => X.fn f
/-- Each oracle of the game, read as a point of the tables. -/
def toPoint : (z : (beside k ρ t0 last).Z) → Prog Point Point.Ans ((beside k ρ t0 last).V z)
  | .inl e => e.elim
  | .inr (.inl (.inl e)) => e.elim
  | .inr (.inl (.inr (.inl e))) => e.elim
  | .inr (.inl (.inr (.inr z))) => Prog.ask (Sum.inl z : Point) Prog.ret
  | .inr (.inr (.inl f)) => Prog.ask (Sum.inr f : Point) Prog.ret
  | .inr (.inr (.inr e)) => e.elim
theorem fixed_toPoint (X : Tables) (p : Prog (beside k ρ t0 last).Z (beside k ρ t0 last).V γ) :
    fixed (pt X) (p.via (toPoint k ρ t0 last)) = fixed (tabB k ρ t0 last X) p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg p.bind (funext ih)
  | ask z f ih =>
    refine (fixed_bind' (pt X) _ _).trans ?_
    rcases z with e | (e | e | z) | f' | e
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · exact (PMF.pure_bind _ _).trans (ih _)
    · exact (PMF.pure_bind _ _).trans (ih _)
    · exact e.elim
/-- The point of the game at which a point of the tables stands. -/
def backZ : Point → (beside k ρ t0 last).Z
  | .inl z => .inr (.inl (.inr (.inr z)))
  | .inr f => .inr (.inr (.inl f))
theorem backZ_inj : Injective (backZ k ρ t0 last) := by
  intro w w' h
  rcases w with z | f <;> rcases w' with z' | f' <;> simp only [backZ] at h <;> cases h <;> rfl
/-- A table of the game's oracles, read on the points of the tables. -/
def tabAt (T : (z : (beside k ρ t0 last).Z) → Option ((beside k ρ t0 last).V z)) : (w : Point) → Option w.Ans
  | .inl z => T (backZ k ρ t0 last (.inl z))
  | .inr f => T (backZ k ρ t0 last (.inr f))
theorem tabAt_none : tabAt k ρ t0 last (fun _ => none) = fun _ => none := by
  funext w; rcases w with z | f <;> rfl
theorem lazy_ask_some {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {v : V z} (k : V z → Prog Z V γ)
    {T : (z : Z) → Option (V z)} (h : T z = some v) : lazy ν (.ask z k) T = lazy ν (k v) T := by simp [lazy, h]
theorem lazy_ask_none {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} (k : V z → Prog Z V γ)
    {T : (z : Z) → Option (V z)} (h : T z = none) :
    lazy ν (.ask z k) T = (ν z).bind fun v => lazy ν (k v) (update T z (some v)) := by simp [lazy, h]
theorem tabAt_upd [DecidableEq (beside k ρ t0 last).Z] (T : (z : (beside k ρ t0 last).Z) → Option ((beside k ρ t0 last).V z)) (w : Point)
    (v : Option ((beside k ρ t0 last).V (backZ k ρ t0 last w))) (w' : Point) (hw : w' ≠ w) :
    tabAt k ρ t0 last (update T (backZ k ρ t0 last w) v) w' = tabAt k ρ t0 last T w' := by
  rcases w' with z' | f' <;>
    exact Function.update_of_ne (f := T) (v := v) (fun h => hw (backZ_inj k ρ t0 last h))
theorem tabAt_ora [dZ : DecidableEq (beside k ρ t0 last).Z] [dP : DecidableEq Point]
    (T : (z : (beside k ρ t0 last).Z) → Option ((beside k ρ t0 last).V z)) (z : Ora) (v : z.Ans) :
    tabAt k ρ t0 last (update T (backZ k ρ t0 last (.inl z)) (some v)) = update (tabAt k ρ t0 last T) (.inl z) (some v) := by
  funext w
  by_cases e : w = .inl z
  · subst e
    exact (Function.update_self (f := T) (backZ k ρ t0 last (.inl z)) (some v)).trans
      (Function.update_self (f := tabAt k ρ t0 last T) (Sum.inl z : Point) (some v)).symm
  · exact (tabAt_upd k ρ t0 last T _ _ w e).trans (Function.update_of_ne (f := tabAt k ρ t0 last T) (v := some v) e).symm
theorem tabAt_fn [dZ : DecidableEq (beside k ρ t0 last).Z] [dP : DecidableEq Point]
    (T : (z : (beside k ρ t0 last).Z) → Option ((beside k ρ t0 last).V z)) (f : Fun) (v : f.Ans) :
    tabAt k ρ t0 last (update T (backZ k ρ t0 last (.inr f)) (some v)) = update (tabAt k ρ t0 last T) (.inr f) (some v) := by
  funext w
  by_cases e : w = .inr f
  · subst e
    exact (Function.update_self (f := T) (backZ k ρ t0 last (.inr f)) (some v)).trans
      (Function.update_self (f := tabAt k ρ t0 last T) (Sum.inr f : Point) (some v)).symm
  · exact (tabAt_upd k ρ t0 last T _ _ w e).trans (Function.update_of_ne (f := tabAt k ρ t0 last T) (v := some v) e).symm
/-- Drawn lazily, the game's oracles give the distribution of the program read on the points of the tables. -/
theorem lazy_via (p : Prog (beside k ρ t0 last).Z (beside k ρ t0 last).V γ) :
    ∀ T, lazy (beside k ρ t0 last).ν p T = lazy Point.dist (p.via (toPoint k ρ t0 last)) (tabAt k ρ t0 last T) := by
  induction p with
  | ret a => intro T; rfl
  | draw q f ih => intro T; exact congrArg q.bind (funext fun b => ih b T)
  | ask z f ih =>
    intro T
    rcases z with e | ((e | e | z) | f' | e)
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · show _ = lazy Point.dist (Prog.ask (Sum.inl z : Point) fun r => (f r).via (toPoint k ρ t0 last)) (tabAt k ρ t0 last T)
      cases h : T (backZ k ρ t0 last (.inl z)) with
      | some v => exact (lazy_ask_some _ f h).trans ((ih v T).trans (lazy_ask_some Point.dist (fun r => (f r).via (toPoint k ρ t0 last))
          (show tabAt k ρ t0 last T (Sum.inl z) = some v from h)).symm)
      | none =>
        refine (lazy_ask_none _ f h).trans (Eq.trans ?_ (lazy_ask_none Point.dist (fun r => (f r).via (toPoint k ρ t0 last))
          (show tabAt k ρ t0 last T (Sum.inl z) = none from h)).symm)
        exact congrArg _ (funext fun v => (ih v _).trans (congrArg (lazy Point.dist _) (tabAt_ora (dZ := fun a b => propDecidable (a = b)) (dP := fun a b => propDecidable (a = b)) k ρ t0 last T z v)))
    · show _ = lazy Point.dist (Prog.ask (Sum.inr f' : Point) fun r => (f r).via (toPoint k ρ t0 last)) (tabAt k ρ t0 last T)
      cases h : T (backZ k ρ t0 last (.inr f')) with
      | some v => exact (lazy_ask_some _ f h).trans ((ih v T).trans (lazy_ask_some Point.dist (fun r => (f r).via (toPoint k ρ t0 last))
          (show tabAt k ρ t0 last T (Sum.inr f') = some v from h)).symm)
      | none =>
        refine (lazy_ask_none _ f h).trans (Eq.trans ?_ (lazy_ask_none Point.dist (fun r => (f r).via (toPoint k ρ t0 last))
          (show tabAt k ρ t0 last T (Sum.inr f') = none from h)).symm)
        exact congrArg _ (funext fun v => (ih v _).trans (congrArg (lazy Point.dist _) (tabAt_fn (dZ := fun a b => propDecidable (a = b)) (dP := fun a b => propDecidable (a = b)) k ρ t0 last T f' v)))
    · exact e.elim
theorem pt_of (r : Rest) (d : Drawn) : pt (Tables.of k r d) = d := by
  funext w; rcases w with z | f <;> rfl
theorem avg_ind (q : PMF Bool) : avg q (fun b => if b then 1 else 0) = q true := by
  simp [avg, tsum_fintype]
/-- The distribution of the game is the mean over the drawn tables, with any rest. -/
theorem lazy_beside (r : Rest) (p : Prog (beside k ρ t0 last).Z (beside k ρ t0 last).V Bool) :
    lazy (beside k ρ t0 last).ν p (fun _ => none) true = ∫⁻ d, fixed (tabB k ρ t0 last (Tables.of k r d)) p true ∂Drawn.dist := by
  rw [lazy_via, tabAt_none, ← avg_ind, lazy_eq_integral]
  refine lintegral_congr fun d => ?_
  rw [avg_ind]
  have e : cover (fun _ => none) d = d := by funext w; rfl
  rw [e, ← fixed_toPoint k ρ t0 last (Tables.of k r d), pt_of]
/-- The distribution at the drawn tables is measurable. -/
theorem measurable_beside (r : Rest) (p : Prog (beside k ρ t0 last).Z (beside k ρ t0 last).V Bool) :
    Measurable fun d : Drawn => fixed (tabB k ρ t0 last (Tables.of k r d)) p true := by
  have e : (fun d : Drawn => fixed (tabB k ρ t0 last (Tables.of k r d)) p true) =
      fun d => avg (fixed d (p.via (toPoint k ρ t0 last))) fun b => if b then 1 else 0 := by
    funext d; rw [avg_ind, ← fixed_toPoint k ρ t0 last (Tables.of k r d), pt_of]
  rw [e]; exact measurable_fixed _ _
/-- A bound at each drawn table by the game's chance there gives a bound by the chance of the relay's attacker. -/
theorem upper_le (r : Rest) (A : (Party G → Bytes) → Prog Q R α) (f : Drawn → ℝ≥0∞)
    (h : ∀ d, f d ≤ fixed (tabB k ρ t0 last (Tables.of k r d)) ((beside k ρ t0 last).play A) true) :
    upper f ≤ (onBytes k last).chance ((plain ρ t0 α).run A) := by
  have e : (onBytes k last).chance ((plain ρ t0 α).run A) = (beside k ρ t0 last).chance A := by
    unfold Game.chance beside
    rw [Hop.run_comp]
  rw [e, tools.plays.2]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [lazy_beside k ρ t0 last r]
  exact iInf_le_of_le _ (iInf_le_of_le (measurable_beside k ρ t0 last r _) (iInf_le_of_le h le_rfl))
end Refine.Moulin.Fed
