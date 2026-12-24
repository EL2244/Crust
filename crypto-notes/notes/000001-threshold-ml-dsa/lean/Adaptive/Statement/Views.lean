import Mathlib

/-!
# Adaptive environments and their views

A *system* answers each act with an output that is a function of the earlier acts, the present
act and a tape of coins. An *environment* chooses each act after all that it has seen. It is a
function, since its own coins (and the secrets of a challenger that it includes) can be fixed.
Lists are written with the newest entry first.
-/

namespace Adaptive

/-- A system: the output for an act, given the earlier acts and the tape. -/
abbrev System (Act Out Tape : Type) := List Act → Act → Tape → Out

/-- An environment: the next act, given all earlier acts with their outputs. -/
abbrev Env (Act Out : Type) := List (Act × Out) → Act

variable {Act Out Tape : Type}

/-- The view of an environment after a number of steps. -/
def view (sys : System Act Out Tape) (env : Env Act Out) (t : Tape) : ℕ → List (Act × Out)
  | 0 => []
  | n + 1 =>
    let v := view sys env t n
    (env v, sys (v.map Prod.fst) (env v) t) :: v

/-- The chance of an event on views, over a uniform tape. -/
noncomputable def chance [Fintype Tape] (sys : System Act Out Tape) (env : Env Act Out) (n : ℕ)
    (W : List (Act × Out) → Prop) : ℝ :=
  (Nat.card {t : Tape // W (view sys env t n)} : ℝ) / Fintype.card Tape

/-- The acts of a fixed list with the outputs that a system gives. -/
def replay (sys : System Act Out Tape) (t : Tape) : List Act → List (Act × Out)
  | [] => []
  | a :: as => (a, sys as a t) :: replay sys t as

/-- **Views.** Suppose that each good list of acts, fixed ahead, has a bijection of tapes that
keeps all outputs. The bijection may depend on the whole list, so on who is corrupted in the end.
Then each event that implies a good list has one chance in both systems, for each environment
that chooses its acts adaptively. -/
def ViewsClaim : Prop :=
  ∀ (Act Out Tape Tape' : Type) [Fintype Tape] [Fintype Tape'] (sys : System Act Out Tape)
    (sys' : System Act Out Tape') (Good : List Act → Prop),
    Fintype.card Tape = Fintype.card Tape' →
    (∀ as, Good as → ∃ φ : Tape ≃ Tape', ∀ t, replay sys t as = replay sys' (φ t) as) →
    ∀ (env : Env Act Out) (n : ℕ) (W : List (Act × Out) → Prop),
      (∀ v, W v → Good (v.map Prod.fst)) → chance sys env n W = chance sys' env n W

end Adaptive
