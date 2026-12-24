import Ogive.Proof.Terms.Shifts
import Ogive.Proof.Plan.PairsHosts
import Common.Tools.Given
/-! # Changes of cells that keep the law of a run -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Z Z' α β γ : Type} {V : Z → Type} {V' : Z' → Type}

theorem fixed_route (g : (z : Z') → V' z) {r : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, NoDraw (r z)) (p : Prog Z V α) :
    fixed g (p.via r) = fixed (fun z => eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (h z), PMF.pure_bind]; exact ih _)
theorem lazy_le_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} (h : ∀ g, fixed g p true ≤ fixed g p' true) :
    lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by simpa using (h g).trans le_self_add

theorem box_chance {Q σ : Type} {R : Q → Type} (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (B : Caller R) :
    (Hop.box ν s h fun _ => True).chance B = (lazy ν (Prod.fst <$> (B ()).serve h s) (fun _ => none) true).toReal := by
  rw [Hop.box, chance_on]; simp only [play, pure_bind, decide_true, Bool.and_true]; rfl

/-! ## A cell under a map that lower cells give -/
/-- The code draws nothing and calls only points in P. -/
def OnlyAt (P : Z → Prop) : Prog Z V α → Prop | .ret _ => True | .draw .. => False | .ask z k => P z ∧ ∀ v, OnlyAt P (k v)
theorem OnlyAt.bind {P : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : OnlyAt P p) (h' : ∀ a, OnlyAt P (f a)) : OnlyAt P (p >>= f) := by
  show OnlyAt P (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact h
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem OnlyAt.each {P : Z → Prop} {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, OnlyAt P (f i)) : OnlyAt P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem OnlyAt.noDraw {P : Z → Prop} {p : Prog Z V α} (h : OnlyAt P p) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact h
  | ask z k ih => exact fun v => ih v (h.2 v)
section Shear
variable (ν : (z : Z) → PMF (V z)) (φ : (z : Z) → Prog Z V {f : V z → V z // (ν z).map f = ν z})
def sheared (z : Z) : Prog Z V (V z) := do let f ← φ z; f.1 <$> Common.call z
def asIs (z : Z) : Prog (Shifts.Call ν) (fun x => V x.c) (V z) := Common.call (R := fun x : Shifts.Call ν => V x.c) ⟨z, id, PMF.map_id _⟩
def toShifts (z : Z) : Prog (Shifts.Call ν) (fun x => V x.c) (V z) := do
  let f ← (φ z).via (asIs ν); Common.call (R := fun x : Shifts.Call ν => V x.c) ⟨z, f.1, f.2⟩
def shiftHost (b : Bool) (x : Shifts.Call ν) (s : Shifts.Maps V) : Prog Z V (V x.c × Shifts.Maps V) :=
  let f := (s x.c).getD x.φ; (fun v => (if b then f v else v, update s x.c (some f))) <$> Common.call x.c
variable {ν φ} {low : Z → Prop} (only : ∀ z, OnlyAt low (φ z)) (still : ∀ g z, low z → (eval g (φ z)).1 = id) (g : (z : Z) → V z)
theorem shift_false (q : Prog (Shifts.Call ν) (fun x => V x.c) α) (s : Shifts.Maps V) :
    (fixed g (q.serve (shiftHost ν false) s)).map Prod.fst = fixed (fun x : Shifts.Call ν => g x.c) q := by
  induction q generalizing s with
  | ret a => exact PMF.pure_map ..
  | draw p k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih => exact ih _ _
/-- The maps that came first are those of the table. -/
def Static (s : Shifts.Maps V) : Prop := ∀ c f, s c = some f → f = (eval g (φ c)).1
theorem Static.step {s : Shifts.Maps V} (h : Static (φ := φ) g s) {x : Shifts.Call ν} (e : x.φ = (eval g (φ x.c)).1) :
    (s x.c).getD x.φ = (eval g (φ x.c)).1 ∧ Static (φ := φ) g (update s x.c (some ((s x.c).getD x.φ))) := by
  have k : (s x.c).getD x.φ = (eval g (φ x.c)).1 := by
    cases m : s x.c with
    | none => exact e
    | some f => exact h _ f m
  refine ⟨k, fun c f m => ?_⟩
  by_cases j : c = x.c
  · subst j; rw [update_self] at m; cases m; exact k
  · rw [update_of_ne j] at m; exact h c f m
include still in
theorem low_run {q : Prog Z V α} (o : OnlyAt low q) (k : α → Prog (Shifts.Call ν) (fun x => V x.c) β) {s : Shifts.Maps V} (h : Static (φ := φ) g s) :
    ∃ s', Static (φ := φ) g s' ∧ fixed g ((q.via (asIs ν) >>= k).serve (shiftHost ν true) s) = fixed g ((k (eval g q)).serve (shiftHost ν true) s') := by
  induction q generalizing s with
  | ret a => exact ⟨s, h, rfl⟩
  | draw p k ih => exact o.elim
  | ask z f ih =>
    obtain ⟨e, h'⟩ := h.step g (x := ⟨z, id, PMF.map_id _⟩) (still g z o.1).symm
    obtain ⟨s', m, e'⟩ := ih (g z) (o.2 _) h'
    refine ⟨s', m, Eq.trans ?_ e'⟩
    show fixed g (((f ((s z).getD id (g z))).via (asIs ν) >>= k).serve _ _) = _
    rw [show (s z).getD id = id from e.trans (still g z o.1)]; rfl
include only still in
theorem shift_true (p : Prog Z V α) {s : Shifts.Maps V} (h : Static (φ := φ) g s) :
    (fixed g ((p.via (toShifts ν φ)).serve (shiftHost ν true) s)).map Prod.fst = fixed (fun z => (eval g (φ z)).1 (g z)) p := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b h))
  | ask z k ih =>
    obtain ⟨s', m, e⟩ := low_run still g (only z) (fun f => Common.call (R := fun x : Shifts.Call ν => V x.c) ⟨z, f.1, f.2⟩ >>= fun r => (k r).via (toShifts ν φ)) h
    obtain ⟨e', m'⟩ := m.step g (x := ⟨z, (eval g (φ z)).1, (eval g (φ z)).2⟩) rfl
    refine Eq.trans (congrArg (fun t => (fixed g (Prog.serve _ t s)).map Prod.fst) (Law.bind_assoc ..)) ((congrArg _ e).trans ?_)
    refine Eq.trans ?_ (ih ((eval g (φ z)).1 (g z)) m')
    show (fixed g (((k ((s' z).getD _ (g z))).via _).serve _ _)).map _ = _
    rw [e']
include only still in
theorem lazy_sheared [∀ z, Countable (V z)] (p : Prog Z V Bool) : lazy ν p (fun _ => none) true = lazy ν (p.via (sheared ν φ)) (fun _ => none) true := by
  have a (g) : fixed g (p.via (sheared ν φ)) = fixed (fun z => (eval g (φ z)).1 (g z)) p := by
    rw [fixed_route (r := sheared ν φ) g fun z => noDraw_bind (only z).noDraw fun _ => noDraw_map _ (noDraw_call _)]
    simp only [sheared, eval_bind, eval_map, eval_call]
  have c (g : (z : Z) → V z) : fixed (fun x : Shifts.Call ν => g x.c) (p.via (toShifts ν φ)) = fixed g p := by
    rw [fixed_route (r := toShifts ν φ) _ fun z => noDraw_bind (noDraw_via (r := asIs ν) (only z).noDraw fun _ _ => trivial) fun _ _ => trivial]
    simp only [toShifts, eval_bind, eval_call]
  have e := shiftsCells Z V ν fun _ => p.via (toShifts ν φ)
  rw [Shifts.game, Shifts.game, box_chance, box_chance, ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at e
  have u (g) : fixed g (Prod.fst <$> (p.via (toShifts ν φ)).serve (shiftHost ν false) fun _ => none) = fixed g p :=
    (fixed_map g _ _).trans ((shift_false g _ _).trans (c g))
  have v (g) : fixed g (Prod.fst <$> (p.via (toShifts ν φ)).serve (shiftHost ν true) fun _ => none) = fixed g (p.via (sheared ν φ)) :=
    (fixed_map g _ _).trans ((shift_true only still g p fun _ _ m => by cases m).trans (a g).symm)
  refine Eq.trans (le_antisymm ?_ ?_) (e.trans (le_antisymm ?_ ?_)) <;> refine lazy_le_fixed ν fun g => le_of_eq ?_
  exacts [congrArg (· true) (u g).symm, congrArg (· true) (u g), congrArg (· true) (v g), congrArg (· true) (v g).symm]
end Shear

/-! ## Laws -/
theorem each_zip : ∀ (n : ℕ) (p : Fin n → PMF α) (p' : Fin n → PMF β) (m : Fin n → α → β → γ),
    ((each n p).bind fun x => (each n p').map fun x' i => m i (x i) (x' i)) = each n fun i => (p i).bind fun a => (p' i).map (m i a)
  | 0, _, _, _ => by
    show (PMF.pure _).bind _ = PMF.pure _
    rw [PMF.pure_bind]; exact (PMF.pure_map ..).trans (congrArg _ (Subsingleton.elim ..))
  | n + 1, p, p', m => by
    have e {δ : Type} (q : Fin (n + 1) → PMF δ) : each (n + 1) q = (q 0).bind fun a => (each n fun i => q i.succ).map (Fin.cons a) := rfl
    rw [e, e, e, ← each_zip n _ _ fun i => m i.succ]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
    refine congrArg _ (funext fun a => (PMF.bind_comm ..).trans (congrArg _ (funext fun b => congrArg _ (funext fun x => congrArg (PMF.map · _) ?_))))
    funext x' i; cases i using Fin.cases <;> rfl
theorem each_mapped : ∀ (n : ℕ) (p : Fin n → PMF α) (m : Fin n → α → β), ((each n p).map fun x i => m i (x i)) = each n fun i => (p i).map (m i)
  | 0, _, _ => (PMF.pure_map ..).trans (congrArg _ (Subsingleton.elim ..))
  | n + 1, p, m => by
    have e {δ : Type} (q : Fin (n + 1) → PMF δ) : each (n + 1) q = (q 0).bind fun a => (each n fun i => q i.succ).map (Fin.cons a) := rfl
    rw [e, e, ← each_mapped n _ fun i => m i.succ]
    simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
    refine congrArg _ (funext fun a => congrArg (PMF.map · _) ?_)
    funext x i; cases i using Fin.cases <;> rfl
/-- A draw that may fail is a bit, and a value given that it does not fail. -/
theorem split_sure [Inhabited α] (p : PMF (Option α)) :
    ((p.map Option.isNone).bind fun b => (RimeCapped.sure p).map fun y => if b then none else some y) = p := by
  conv_rhs => rw [← bind_given p fun x => x.isNone = true]
  rw [PMF.bind_map, PMF.bind_map]
  refine bind_congr_support p fun x hx => ?_
  cases x with
  | none =>
    have z : p.toOuterMeasure {y | (y.isNone = true) = True} ≠ 0 := event_ne_zero_iff.2 ⟨none, by simp, hx⟩
    show (RimeCapped.sure p).map (fun _ => none) = given p fun y => (y.isNone = true) = ((none : Option α).isNone = true)
    rw [show (fun _ : α => (none : Option α)) = const α none from rfl, PMF.map_const, show ((none : Option α).isNone = true) = True from by simp,
      ← PMF.bind_pure (given _ _), ← PMF.bind_const (given p fun y => (y.isNone = true) = True) (PMF.pure none)]
    exact bind_congr_support _ fun y hy => by have := given_passes z hy; cases y <;> simp_all
  | some a =>
    have t : (fun y : Option α => (y.isNone = true) = ((some a).isNone = true)) = fun y => y.isSome = true := by funext y; cases y <;> simp
    have z : p.toOuterMeasure {y | y.isSome = true} ≠ 0 := event_ne_zero_iff.2 ⟨some a, rfl, hx⟩
    show ((given p fun y => y.isSome = true).map fun y => y.getD default).map some = given p fun y => (y.isNone = true) = ((some a).isNone = true)
    rw [t, PMF.map_comp, ← PMF.bind_pure (given _ _), PMF.map, PMF.bind_bind]
    exact bind_congr_support _ fun y hy => by have := given_passes z hy; cases y <;> simp_all
end Ogive.Pairs.Sym
