import Graupel.Flat.Proof.Last.Games
/-! # The last lock secret: the solver against its problem -/
noncomputable section
namespace Graupel.Flat.Signer.Fifth
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine placed)
open Graupel.Lock (told coin joined)
open scoped ENNReal
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} (C : Caps)
/-- Answers the calls of the first family by h. -/
def inline (h : (x : Q) → σ → PMF (R x × σ)) : (x : Q ⊕ Z) → σ → Prog Z V (Two R V x × σ)
  | .inl x, s => sample (h x s)
  | .inr z, s => (·, s) <$> call z
theorem lazy_inline (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ)
    (T : Tab V) : lazy ν (p.serve (inline h) s) T = (lawWith h (p.serve (keeps ν) T) s).map fun r => (r.1.1, r.2) := by
  induction p generalizing s T with
  | ret a => exact (PMF.pure_map (fun r : (α × Tab V) × σ => (r.1.1, r.2)) ((a, T), s)).symm
  | draw p k ih =>
    show p.bind _ = PMF.map _ (p.bind _)
    rw [PMF.map_bind]; exact congrArg _ (funext fun b => ih b s T)
  | ask x k ih =>
    cases x with
    | inl x =>
      show (h x s).bind _ = PMF.map _ ((h x s).bind _)
      rw [PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2 T)
    | inr z =>
      show lazy ν (.ask z fun v => (k v).serve (inline h) s) T = PMF.map _ (lawWith h ((keeps ν (.inr z) T).bind _) s)
      simp only [lazy, keeps]
      cases T z with
      | some v => exact ih v s T
      | none =>
        show _ = PMF.map _ ((ν z).bind _)
        rw [PMF.map_bind]; exact congrArg (ν z).bind (funext fun v => ih v s (update T z (some v)))
theorem lazy_closed (ν) (p : Prog Empty Nothing α) (T) : lazy ν p T = fixed (fun _ => ()) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask e k ih => exact e.elim
theorem solver_still (G : Values) (b : Bool) (k : Holder) :
    Still (fun z => call (Sum.inr z)) (lasting C k).ora G (solverWorld C G b) :=
  ⟨fun _ _ => lawWith_call .., fun _ _ _ => (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..)),
    fun _ _ _ => (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..))⟩
/-- The solver's run, as a program whose chance at fixed values is a mean of runs on the acts. -/
theorem solver_run (b : Bool) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) : ∃ p : Prog Inner Inner.Ans Bool,
    (Lock.problem (2 ^ C.bits) b).chance (fun _ => (toLast C).run B ()) = (lazy Inner.dist p (fun _ => none) true).toReal ∧
    ∀ G, fixed G p true = mean lockSecret fun D => mean holders fun k =>
      worth C k G (solver C k G b) (B k.toGiven) .start (⟨fun _ => none, fun _ => none⟩, D) := by
  let h (_ : Unit) (D : LockSecret) := (gridSample (2 ^ C.bits) b D).map (·, D)
  let q : Solving C Bool := play ((toLast C).first ()) (toLast C).host (toLast C).last B
  refine ⟨sample lockSecret >>= fun D => Prod.fst <$> q.serve (inline h) D, ?_, fun G => ?_⟩
  · rw [Lock.problem, chance_on, lazy_closed, Lock.fixed_play, fixed_map, fixed_sample, avg_map]
    refine congrArg ENNReal.toReal (Eq.trans (congrArg _ (funext fun D => ?_)) (bind_true ..).symm)
    refine Eq.trans ?_ (congrArg (· true) (lazy_map Prod.fst (q.serve (inline h) D) _)).symm
    rw [lazy_inline, PMF.map_comp, map_true]
    simp only [Hop.val, comp_def, fixed_map, fixed_sample, fixed_pure, Lock.pure_true]
    exact (congrArg (avg · _) (lawWith_map Prod.fst (q.serve (keeps Inner.dist) fun _ => none) D)).trans (avg_map ..)
  · rw [fixed_bind, fixed_sample, bind_true]
    refine congrArg _ (funext fun D => ?_)
    have e : (fun x s => fixed G (inline h x s)) = solverWorld C G b := by
      funext x s
      cases x with
      | inl x => exact fixed_sample ..
      | inr z => rfl
    rw [fixed_map, Lock.fixed_serve, fst_true, e]
    exact play_eq C (solverNote C) (solverLock C) (solver_still C G b) holders _ D B
end Graupel.Flat.Signer.Fifth
