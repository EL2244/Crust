import Flurry.Statement.Vectors
import ShortLived.Commit
import Common.OracleGames.Statement.Hide
import Common.Prog
import Common.Oracle
/-! # Openings that are picked when they are shown

A player asks for the value of the oracle at a fresh opening in a context, and may later ask to see that opening. In the early
world the opening is drawn first and the oracle is called there. In the late world the value is drawn first, and the opening
is drawn, and the value written there, when the opening is shown. Carry says that a host of the game Hide lies between the
two worlds. A state has a number, numbers rise and stay under m, and each state is shown at most once. -/
noncomputable section
open Common
namespace Flurry.Box
open Classical Function
variable {St Sd α : Type} {Y : St → Type}

inductive Msg (St : Type) | close (s : St) (n : ℕ) | reveal (n : ℕ)
abbrev Msg.Reply (Sd : Type) (Y : St → Type) : Msg St → Type | .close s _ => Option (Y s) | .reveal _ => Option Sd
abbrev Ans (Sd : Type) (Y : St → Type) : St × Sd → Type := fun p => Y p.1
abbrev Player (Sd : Type) (Y : St → Type) (α : Type) := Hide.Player (Msg.Reply Sd Y) (Ans Sd Y) α
/-- The least number that is still free, the states that are not yet shown, the points shown and the written cells. -/
structure Box (Sd : Type) (Y : St → Type) where
  (next : ℕ) (made : ℕ → Option ((s : St) × Sd × Y s)) (shown : List (St × Sd)) (cells : (p : St × Sd) → Option (Y p.1))
def Box.empty : Box Sd Y := ⟨0, fun _ => none, [], fun _ => none⟩
variable [Fintype Sd] [Nonempty Sd] (ν : (s : St) → PMF (Y s)) (m : ℕ)
def world (late : Bool) : (c : Hide.Call (Msg St) (St × Sd)) → Box Sd Y →
    Prog (St × Sd) (Ans Sd Y) (c.Reply (Msg.Reply Sd Y) (Ans Sd Y) × Box Sd Y)
  | .send (.close s n), B => if B.next ≤ n ∧ n < m then do
      let sd ← sample (unif Sd); let v ← if late then sample (ν s) else call (s, sd)
      pure (some v, { B with next := n + 1, made := update B.made n (some ⟨s, sd, v⟩) })
    else pure (none, B)
  | .send (.reveal n), B => (B.made n).elim (pure (none, B)) fun ⟨s, sd, v⟩ => do
      let sd ← if late then sample (unif Sd) else pure sd
      pure (some sd, { B with
        made := update B.made n none, shown := (s, sd) :: B.shown
        cells := if late then update B.cells (s, sd) (some v) else B.cells })
  | .ask p, B | .look p, B => (·, B) <$> (B.cells p).elim (call p) pure
/-- The probability that the player's bit is true, or, in the early world, that a point was shown twice. -/
def chance (late : Bool) (D : Player Sd Y Bool) : ℝ :=
  (lazy (V := Ans Sd Y) (fun p => ν p.1) ((fun r : Bool × Box Sd Y => r.1 = true ∨ late = false ∧ ¬ r.2.shown.Nodup) <$>
    D.serve (world ν m late) Box.empty) (fun _ => none) True).toReal
def Carry : Prop := ∀ (St Sd : Type) (Y : St → Type) [Fintype Sd] [Nonempty Sd] [∀ s, Countable (Y s)]
  (ν : (s : St) → PMF (Y s)) (m : ℕ) (D : Player Sd Y Bool),
  ∃ (Z : Type) (V : Z → Type) (C : Hide.Host (Msg.Reply Sd Y) (Ans Sd Y) V) (out : Bool → C.σ → Prog Z V Bool),
    C.Ok ∧ Hide.Hidden C (m / Fintype.card Sd) ∧
    chance ν m false D ≤ Hide.chance C true D out + m ^ 2 / (2 * Fintype.card Sd) ∧
    Hide.chance C false D out ≤ chance ν m true D
end Flurry.Box
