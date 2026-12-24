import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Plan
import Common.Hops.Proof.On
import Common.Hops.Proof.Via
/-! # Oracles in the environment, or in the layer -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Lifting
open Classical Common Function Common.Hop
variable {Q S Z Z' α β σ : Type} {R : Q → Type} {RS : S → Type} {V : Z → Type} {V' : Z' → Type}
  (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))

theorem lawWith_random (p : Prog Z V α) (T : Tab V) : lawWith (Env.random ν).answer p T = lazyT ν p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask z k ih =>
    show ((Env.random ν).answer z T).bind _ = _
    cases h : T z with
    | some v => rw [lazyT_ask_some _ h]; simp only [Env.random, h, PMF.pure_bind]; exact ih v T
    | none =>
      rw [lazyT_ask_none _ h]; simp only [Env.random, h, PMF.bind_map]
      exact congrArg _ (funext fun v => ih v _)
theorem law_random (p : Prog Z V α) : (Env.random ν).law p = lazy ν p fun _ => none := by
  rw [lazy_eq_map, ← lawWith_random]; exact PMF.pure_bind ..
/-- The first family of oracles. -/
def first' (p : Prog Z V β) : Prog (Z ⊕ Z') (Two V V') β := p.via fun z => .ask (.inl z) .ret
theorem lazy_first (t : Prog Z V β) {F : β → Prog Z V α} {F' : β → Prog (Z ⊕ Z') (Two V V') α} (T' : Tab V')
    (h : ∀ b T, lazy ν (F b) T = lazy (laws ν ν') (F' b) (beside T T')) (T : Tab V) :
    lazy ν (t.bind F) T = lazy (laws ν ν') ((first' t).bind F') (beside T T') := by
  induction t generalizing T with
  | ret a => exact h a T
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask z k ih =>
    show lazy ν (.ask z _) T = lazy (laws ν ν') (.ask (.inl z) _) (beside T T')
    cases e : T z with
    | some v => rw [lazy_ask_some _ e, lazy_ask_some _ (show beside T T' (.inl z) = some v from e)]; exact ih v T
    | none =>
      rw [lazy_ask_none _ e, lazy_ask_none _ (show beside T T' (.inl z) = none from e)]
      exact congrArg _ (funext fun v => by rw [@beside_left _ _ _ _ (fun a b => propDecidable (a = b))]; exact ih v _)
/-- Calls of the first family are answered by r, and those of the second pass. -/
def both (r : (y : S) → Prog Z V (RS y)) : (y : S ⊕ Z') → Prog (Z ⊕ Z') (Two V V') (Two RS V' y)
  | .inl y => first' (r y) | .inr z => .ask (.inr z) .ret
theorem lazy_aside (r : (y : S) → Prog Z V (RS y)) (P : Prog (S ⊕ Z') (Two RS V') α) (T : Tab V) (T' : Tab V') :
    lazy ν ((Prod.fst <$> P.serve (keeps ν') T').via r) T = lazy (laws ν ν') (P.via (both r)) (beside T T') := by
  induction P generalizing T T' with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T T')
  | ask y k ih =>
    rcases y with y | z
    · exact lazy_first ν ν' (r y) T' (fun b T => ih b T T') T
    · show lazy ν ((Prod.fst <$> (keeps ν' (.inr z) T').bind fun u => (k u.1).serve (keeps ν') u.2).via r) T =
        lazy (laws ν ν') (.ask (.inr z) fun v => (k v).via (both r)) (beside T T')
      cases e : T' z with
      | some v => rw [lazy_ask_some _ (show beside T T' (.inr z) = some v from e)]; simp only [keeps, e]; exact ih v T T'
      | none =>
        rw [lazy_ask_none _ (show beside T T' (.inr z) = none from e)]; simp only [keeps, e]
        exact congrArg (ν' z).bind (funext fun v => by rw [@beside_right _ _ _ _ (fun a b => propDecidable (a = b))]; exact ih v T _)
theorem lazyT_serve (K : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) (T : Tab V) :
    lazyT ν (p.serve K s) T = (lawWith (fun x (u : σ × Tab V) => (lazyT ν (K x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) p (s, T)).map
      fun r => ((r.1, r.2.1), r.2.2) := by
  induction p generalizing s T with
  | ret a => exact (PMF.pure_map (fun r : α × σ × Tab V => ((r.1, r.2.1), r.2.2)) (a, s, T)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b s T)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (lazyT_bind (K x s) _ T).trans ?_
    show _ = PMF.map _ (PMF.bind _ _)
    rw [PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext fun r => ih ..)
theorem lazy_same {I : Type} {p p' : I → Prog Q R α} (h : ∀ i, Quantum.Same (p i) (p' i)) (F : Prog Z V (I × σ))
    (K : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β) (T : Tab V) : lazy ν (play F K l p) T = lazy ν (play F K l p') T := by
  unfold play
  rw [lazy_bind, lazy_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [lazy_bind, lazy_bind, lazyT_serve, lazyT_serve, h]
theorem serve_unit (r : (y : S) → Prog Z V (RS y)) (p : Prog S RS α) :
    Prod.fst <$> p.serve (fun y (_ : Unit) => (·, ()) <$> r y) () = p.via r := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask y k ih =>
    show Prod.fst <$> Prog.bind ((·, ()) <$> r y) _ = (r y).bind _
    rw [Law.map_bind, Law.map_eq, Law.bind_assoc]
    exact congrArg _ (funext fun v => ih v)
theorem via_via {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (r : (x : Q) → Prog Q' R' (R x)) (r' : (x : Q') → Prog Q'' R'' (R' x))
    (p : Prog Q R α) : (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind r' (r x) _).trans (congrArg _ (funext ih))
theorem via_then {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (r : (x : Q) → Prog Q' R' (R x))
    (K : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (p : Prog Q R α) (s : σ) : (p.via r).serve K s = p.serve (fun x s => (r x).serve K s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun u => ih u.1 u.2))
theorem pr_true (p : PMF Bool) : Quantum.Textbook.pr p (· = true) = (p true).toReal :=
  congrArg ENNReal.toReal (PMF.toOuterMeasure_apply_singleton p true)
end MoulinHelped.Adaptive.OnBytes.Superposed.Lifting
