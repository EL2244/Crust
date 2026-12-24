import RobustTables.Proof.Ahead.Plan
import Common.Tools.Prog

/-! # The oracles of the simulation beside those of the middle game -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Function Classical Firm

namespace Nesting
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The host that answers the first family by `k` and passes the second on. -/
def pass (k : (x : Q) → σ → Prog Q' R' (R x × σ)) : (x : Q ⊕ Z) → σ → Prog (Q' ⊕ Z) (Two R' V) (Two R V x × σ)
  | .inl x, s => lift (k x s)
  | .inr z, s => (·, s) <$> own z
theorem lift_keeps (c : Prog Q R α) (T) : (lift (V := V) c).serve (keeps ν) T = (·, T) <$> c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- A private table may stand below the host. -/
theorem keeps_serve (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (P : Prog (Q ⊕ Z) (Two R V) α) (T) (s : σ) :
    (P.serve (keeps ν) T).serve k s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (P.serve (pass k) s).serve (keeps ν) T := by
  induction P generalizing T s with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b T s)
  | ask x f ih =>
    show (keeps ν x T >>= fun r => (f r.1).serve (keeps ν) r.2).serve k s =
      _ <$> (pass k x s >>= fun r => (f r.1).serve (pass k) r.2).serve (keeps ν) T
    rw [serve_seq, serve_seq, _root_.map_bind]
    simp only [ih]
    rcases x with x | z
    · simp only [keeps, pass, lift_keeps, serve_map, serve_call, bind_map_left]
    · simp only [pass, own, serve_map, serve_call, bind_map_left]
      rcases hz : T z with _ | v
      · simp only [keeps, hz, serve_map, serve_sample, bind_map_left]
      · simp only [keeps, hz, serve_pure, pure_bind]
theorem aside_serve (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (P : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    (aside ν P).serve k s = aside ν (P.serve (pass k) s) := by
  rw [aside, aside, serve_map, keeps_serve, Functor.map_map]
theorem aside_map (f : α → β) (P : Prog (Q ⊕ Z) (Two R V) α) : aside ν (f <$> P) = f <$> aside ν P := by
  rw [aside, aside, serve_map, Functor.map_map, Functor.map_map]
end Nesting
open Nesting

theorem nest : Nest := fun p X C C' Q ν key α τ A h t => by
  refine congrArg (lawWith h · t) ?_
  rw [midRun, ahead, closed, serve_map, aside_serve, serve_serve_pair, feignedRun]
  simp only [aside_map, Functor.map_map]
  congr 5
  funext x s
  rcases x with z | x
  · rfl
  · unfold inside
    dsimp only
    congr 2
    funext y u
    rcases y with (y | y) | y <;> rfl

end RobustTables.Ahead
