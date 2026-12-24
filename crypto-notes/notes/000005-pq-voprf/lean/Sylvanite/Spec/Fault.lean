import Sylvanite.Spec.Oracle
/-!
A server that stops at its first fault: a model of code/sylvanite/src/latch.rs. Calls may overlap. A call
touches the latch when it starts and when it ends, so a run is a list of such moves, two for each call.
The model has replies only. Time is outside it: a call that is under way when the latch closes still branches on
its own verdict, and that may also change the order in which calls end.
-/
namespace Sylvanite.Fault
variable {Q R : Type}

/-- Start a call with argument `q`, or end call number `j`. -/
inductive Move (Q : Type)
  | start (q : Q)
  | finish (j : ℕ)

/-- The flag, and the arguments of the calls that were let in. -/
structure Latch (Q : Type) where
  closed : Bool := false
  calls : List Q := []

open Classical in
/-- One move and its reply, if any. `inner q` is what the wrapped function returns. -/
noncomputable def step (fault : R) (inner : Q → R) (s : Latch Q) : Move Q → Latch Q × Option R
  | .start q => if s.closed then (s, some fault) else ({ s with calls := s.calls ++ [q] }, none)
  | .finish j => match s.calls[j]? with
    | none => (s, none)
    | some q => if s.closed ∨ inner q = fault then ({ s with closed := true }, some fault) else (s, some (inner q))

/-- The wrapped function runs between two comparisons of the key's check value; `r` is its result. -/
def between (fault : R) (before after : Bool) (r : R) : R := if before ∧ after then r else fault

/-- The state and the replies after `n` moves. `A` picks each move from the replies so far;
`inner i` is the wrapped function for a call that ends at move `i`. -/
noncomputable def play (fault : R) (inner : ℕ → Q → R) (A : List (Option R) → Move Q) : ℕ → Latch Q × List (Option R)
  | 0 => ({}, [])
  | n + 1 =>
    let p := play fault inner A n
    let o := step fault (inner n) p.1 (A p.2)
    (o.1, p.2 ++ [o.2])

/-- What `A` sees. -/
noncomputable def view (fault : R) (inner : ℕ → Q → R) (A : List (Option R) → Move Q) (n : ℕ) : List (Option R) :=
  (play fault inner A n).2

/-- The function `h`, switched off at move `k`. -/
def cut (fault : R) (h : ℕ → Q → R) (k : ℕ) (i : ℕ) (q : Q) : R := if i < k then h i q else fault

/-- Every call returns what `h` returns, or `fault`. Which of the two may depend on anything. -/
def RightOrFault (fault : R) (h inner : ℕ → Q → R) : Prop := ∀ i q, inner i q = h i q ∨ inner i q = fault

/-- The faults show one number, the move at which the server stopped. -/
def OneNumber : Prop := ∀ {Q R : Type} (fault : R) (h inner : ℕ → Q → R), RightOrFault fault h inner →
  ∀ A n, ∃ k ≤ n, view fault inner A n = view fault (cut fault h k) A n

/-- The run that is cut at `k` follows from the first `k` replies of the faultless run: nothing else of `h` enters. -/
def Replayed : Prop := ∀ {Q R : Type} (fault : R) (h h' : ℕ → Q → R) A k, view fault h A k = view fault h' A k →
  ∀ n, k ≤ n → view fault (cut fault h k) A n = view fault (cut fault h' k) A n

/-- So an event of the secrets and the view, such as a forgery or a guess of the key, is at most as likely as in
the `n + 1` runs that are cut at a fixed move, added up. `ω` holds keys, coins, the hash function and the choices
of the faults, under any measure; the runs on the right are games without faults if `A ω` does not read these choices.
This bounds probabilities. It says nothing useful on the advantage in guessing a bit. -/
def Price : Prop := ∀ {Q R Ω : Type} [MeasurableSpace Ω] (fault : R) (μ : MeasureTheory.Measure Ω) (h inner : Ω → ℕ → Q → R)
  (A : Ω → List (Option R) → Move Q) (W : Ω → List (Option R) → Prop) (n : ℕ),
  (∀ ω, RightOrFault fault (h ω) (inner ω)) →
  μ {ω | W ω (view fault (inner ω) (A ω) n)} ≤
    ∑ k ∈ Finset.range (n + 1), μ {ω | W ω (view fault (cut fault (h ω) k) (A ω) n)}

end Sylvanite.Fault
