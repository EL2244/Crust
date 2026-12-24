import KeyMoves.Proof.Base

/-! # A fixed list of acts on one table, and the worlds between the real and the ideal one -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {σ : Type}

section Generic
variable (h : Act T → σ → Tab T (Reply T × σ)) (s₀ : σ) (t : Pos T → Val T)
/-- The state after a list of acts, the newest first. -/
def stateAfter : List (Act T) → σ
  | [] => s₀
  | x :: xs => ((tabVal t (h x (stateAfter xs))).map (·.2)).getD (stateAfter xs)
/-- The replies to a list of acts. -/
def replies : List (Act T) → List (Reply T)
  | [] => []
  | x :: xs => ((tabVal t (h x (stateAfter h s₀ t xs))).map (·.1)).getD none :: replies xs
/-- Each act with the state before it. -/
def history : List (Act T) → List (Act T × σ)
  | [] => []
  | x :: xs => (x, stateAfter h s₀ t xs) :: history xs
end Generic

variable (D : Design T) (C : Picks T) (k : ℕ → T.V) (t : Pos T → Val T)
/-- The state of the honest places under the keys `k`. -/
def after : List (Act T) → State T
  | [] => {}
  | x :: xs => ((val t (step D C k x (after xs))).map (·.2)).getD (after xs)
/-- All states so far, the newest first. -/
def states : List (Act T) → List (State T)
  | [] => [{}]
  | x :: xs => after D C k t (x :: xs) :: states xs
theorem states_head (xs : List (Act T)) : ∃ tr, states D C k t xs = after D C k t xs :: tr := by cases xs <;> exact ⟨_, rfl⟩
theorem states_on (xs : List (Act T)) : TraceOn D C k t (states D C k t xs) := by
  induction xs with
  | nil => exact .start
  | cons x xs ih =>
    obtain ⟨tr, htr⟩ := states_head D C k t xs
    simp only [states, after, htr] at ih ⊢
    rcases e : val t (step D C k x (after D C k t xs)) with _ | ⟨o, st'⟩
    · exact .stay ih
    · exact .step ih e

/-- The ideal step with the keys `k₀` in the code of the places. With `own = false` it reads no private table. -/
def midStep (k₀ : ℕ → T.V) (own : Bool) (x : Act T) (z : State T × Named T) : Code T (List (Val T) × State T × Named T) := let st := z.1; let nm := z.2
  match x with
  | .point p name => idealStep D C k (.point p name) z
  | .piece p kid U => idealStep D C k (.piece p kid U) z
  | .stream p su U use => if own then idealStep D C k (.stream p su U use) z else do
    let (s, _) ← st.seed D p su U; guard (Readable D C s U use); let seeds := (nm.seeds su).getD (namedSeeds D st su s)
    pure ([← read D (seeds U) (.seed su U use)], st, { nm with seeds := update nm.seeds su (some seeds) })
  | .link p su l n => if own then idealStep D C k (.link p su l n) z else (fun r => (r.1, r.2, nm)) <$> step D C k₀ (.link p su l n) st
  | x => (fun r => (r.1, r.2, nm)) <$> step D C k₀ x st
def mid (k₀ : ℕ → T.V) (own : Bool) := host (fun z : State T × Named T => z.1.logs) (midStep D C k k₀ own)
theorem mid_ideal : mid D C k 0 true = ideal D C k := by
  have : midStep D C k 0 true = idealStep D C k := by funext x z; cases x <;> rfl
  unfold mid ideal; rw [this]

end KeyMoves
