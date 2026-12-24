import KeyMoves.Statement.Claims

/-! # Worlds whose replies also show the state, with all secret values set to zero

Symbols, names, counts, steps, sheets and logs stay. Points, masks, shares, rows, cells, wires, own terms and bound cells are zero. -/
noncomputable section
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {σ α : Type}

def Run.veil (r : Run T) : Run T := { r with point := 0, mask := 0, share := 0, row := r.row.map fun _ => 0 }
def Stored.veil (x : Stored T) : Stored T := ⟨0, x.row.map fun y => (0, y.2)⟩
def Load.veil (l : Load T) : Load T := { l with wire := 0, last := l.last.map fun y => (y.1, 0) }
def Local.veil (x : Local T) : Local T := { x with
  runs := fun n => (x.runs n).map Run.veil, firsts := fun name => (x.firsts name).map fun y => (y.1, 0)
  rows := x.rows.map fun y => (y.1, y.2.veil), loads := fun name => (x.loads name).map Load.veil
  cells := fun name j => (x.cells name j).map fun c => (0, c.2) }
/-- The state with all secret values set to zero. -/
def State.veil (st : State T) : State T := { st with place := fun p => (st.place p).veil, bound := st.bound.map fun y => (y.1, 0) }

variable (T) in
/-- A reply with the veiled state after the act. -/
abbrev Shown := Reply T × State T
variable (T) in
/-- An environment that sees these replies. -/
abbrev Watcher (α : Type) := Prog (Act T) (fun _ => Shown T) α
/-- A host whose reply also shows the veiled state. -/
def showing (view : σ → State T) (h : Act T → σ → Tab T (Reply T × σ)) (x : Act T) (s : σ) : Tab T (Shown T × σ) :=
  (fun r => ((r.1, (view r.2).veil), r.2)) <$> h x s
variable (D : Design T) (C : Picks T)
def realOpen : Act T → State T × (ℕ → T.V) → Tab T (Shown T × State T × (ℕ → T.V)) := showing (·.1) (keyed (real D C))
def idealOpen : Act T → (State T × Named T) × (ℕ → T.V) → Tab T (Shown T × (State T × Named T) × (ℕ → T.V)) := showing (·.1.1) (keyed (ideal D C))
/-- The result and the last state, on a uniform table. -/
def watch (h : Act T → σ → Tab T (Shown T × σ)) (s : σ) (A : Watcher T α) : PMF (α × σ) := lazy (fun _ => unif (Val T)) (A.serve h s) fun _ => none
/-- The claim `Realizes` for environments that see the veiled state. -/
def RealizesOpen : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q₁ q₂ q₃ : ℕ) (A : Watcher T Prop),
  D.Ok e₁ e₂ e₃ → C.Ok D → Law.Calls Act.opensCoin A q₁ → Law.Calls Act.weighs A q₂ → Law.Calls Act.tests A q₃ →
  |chance (watch (realOpen D C) ({}, 0) A) (·.1) - chance (watch (idealOpen D C) (({}, {}), 0) A) (·.1)| ≤ q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃

end KeyMoves
