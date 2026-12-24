import Freshet.Statement.Reduction
import Common.Tools.OracleTable
import Common.Tools.Prog
import Common.Tools.Law
/-! # Two locks: a call whose answer is dropped

When a digest becomes full, the reduction reads `G` at its salt point and `H` at the points of the salted message, for
every key. The game reads them later, when an honest party finalizes. This file shows that the game may read them at
once: a call whose answer is dropped does not change the law of a result under random oracles (`lazy_drop`, from early
sampling), so the game with the early reads (`step1`) has the same chance of a win as the game. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

section Lazy
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- **Early sampling for results.** The value at a point that the table lacks may be drawn first. -/
theorem lazy_early (z : Z) (p : Prog Z V α) (T : Tab V) (h : T z = none) :
    lazy ν p T = (ν z).bind fun v => lazy ν p (update T z (some v)) := by
  apply ext_mean; intro φ
  rw [mean_bind]
  simp only [lazy_eq_lawWith, mean_map]
  exact ro_early ν z p T h (φ := fun r => φ r.1) (fun _ _ _ => rfl)

/-- **A dropped call.** Calls and draws whose answers are dropped do not change the law of the result. -/
theorem lazy_drop (p : Prog Z V β) (k : Prog Z V α) (T : Tab V) : lazy ν (p >>= fun _ => k) T = lazy ν k T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l f ih =>
    show l.bind (fun b => lazy ν (f b >>= fun _ => k) T) = _
    simp only [ih]; exact PMF.bind_const _ _
  | ask z f ih =>
    show lazy ν (Prog.ask z fun r => f r >>= fun _ => k) T = _
    rcases hT : T z with _ | v
    · simp only [lazy, hT, ih]; exact (lazy_early ν z k T hT).symm
    · simp only [lazy, hT, ih]

/-- Two continuations with the same law from every table give the same law after any program. -/
theorem lazy_bind_congr (p : Prog Z V β) {f g : β → Prog Z V α} (h : ∀ b T, lazy ν (f b) T = lazy ν (g b) T) (T : Tab V) :
    lazy ν (p >>= f) T = lazy ν (p >>= g) T := by
  induction p generalizing T with
  | ret a => exact h a T
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask z k ih =>
    show lazy ν (Prog.ask z fun r => k r >>= f) T = lazy ν (Prog.ask z fun r => k r >>= g) T
    rcases hT : T z with _ | v
    · simp only [lazy, hT]; exact congrArg _ (funext fun v => ih v _)
    · simp only [lazy, hT]; exact ih v T
end Lazy

variable {St : Setting}
/-- The reads that the reduction makes when a digest becomes full: `G` at the multipliers and the salt point, and `H`
at the digest and the challenge of the salted message, under the key of the view and the `w₁` of the voter's table. -/
def touch (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig) : O St Unit :=
  match s.locks v, s.keys (v / St.L), (s.tabs i (v / St.L)).bind fun t => entAt t.2 v with
  | some P, some k, some (_, w1) => do
    let α ← hashG (.mult dig)
    let salt ← hashG (.salt dig (keyPoly (firstLock P α)))
    let mu ← digest hashH (PK.of a k.t) (Core.formatted salt (St.body M))
    let _ ← challengeOf hashH mu w1
    pure ()
  | _, _, _ => pure ()

/-- The extra reads after a move: after a notarize vote that makes its digest full, the reads of `touch`. -/
def extra (a : Rho × Mat) : (m : Move St) → m.Reply × State St → O St Unit
  | .notarize i v M, r => match r.1, r.2.v1 i v with
    | some _, some (_, dig, _) => if (notarizers r.2 v dig).card = St.D then touch a r.2 i v M dig else pure ()
    | _, _ => pure ()
  | _, _ => pure ()

variable (St)
/-- The game's step with the early reads. -/
def step1 (a : Rho × Mat) (m : Move St) (s : State St) : O St (m.Reply × State St) := do
  let r ← step St a m s
  extra a m r
  pure r
/-- The game with the early reads. -/
def game1 (few : State St → Bytes → Prop) (𝒜 : Adversary St) : O St Prop := do
  let a ← sample (unif (Rho × Mat))
  let r ← (𝒜 a).serve (step1 St a) .empty
  let ok ← valid a r.2 r.1
  pure (ok ∧ few r.2 r.1.M)
variable {St}

theorem serve_step1 (a : Rho × Mat) (A : Prog (Move St) Move.Reply Forgery) (s : State St)
    (K : Forgery × State St → O St Prop) (T : Tab Point.Ans) :
    lazy Point.law (A.serve (step1 St a) s >>= K) T = lazy Point.law (A.serve (step St a) s >>= K) T := by
  induction A generalizing s T with
  | ret f => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s T)
  | ask x k ih =>
    show lazy Point.law ((step1 St a x s >>= fun r => (k r.1).serve (step1 St a) r.2) >>= K) T =
      lazy Point.law ((step St a x s >>= fun r => (k r.1).serve (step St a) r.2) >>= K) T
    simp only [step1, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine lazy_bind_congr _ _ (fun r T' => ?_) T
    rw [lazy_drop]; exact ih r.1 r.2 T'

/-- **The early reads change nothing.** -/
theorem game1_eq (few : State St → Bytes → Prop) (𝒜 : Adversary St) :
    lazy Point.law (game1 St few 𝒜) (fun _ => none) = lazy Point.law (game St few 𝒜) (fun _ => none) := by
  simp only [game1, game]
  refine lazy_bind_congr _ _ (fun a T => ?_) _
  exact serve_step1 a (𝒜 a) _ _ T
end Freshet.Views
