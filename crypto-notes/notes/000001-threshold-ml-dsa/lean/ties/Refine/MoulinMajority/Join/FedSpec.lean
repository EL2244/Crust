import Refine.MoulinMajority.Join.Step
import Refine.MoulinMajority.Statement.Game
open MoulinMajority
/-! # The relay over the game on bytes at fixed tables, and what it means that the code's world keeps step with it -/
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α : Type} (k : Kit G)

/-- A move of the game on bytes from a joined state. -/
def realAt (X : Tables) (ch : Pick) (x : ByteMove G) (s : OnState G) (f : Feed) : x.Reply × OnState G × Feed :=
  let g := wireAt k X ch x s.1.1 (s.1.2.2, s.2) f; (g.1, joined g.2.1, g.2.2)
/-- A move of the relay over the game on bytes. -/
def relayAt (X : Tables) (ch : Pick) (x : Call G) (r : Count × List (Seen G)) (s : OnState G) (f : Feed) :
    (x.Reply × Count × List (Seen G)) × OnState G × Feed := runC ch (realAt k X ch) (relayed k x r) s f
/-- The first state of the game on bytes, on the seeds of the parties' ML-KEM keys. -/
def firstAt (seeds : Party G → Dig) : OnState G := let pk (j : Party G) := (k.K.gen (seeds j)).1
  (({ pk := pk }, (), .init), { pk := pk }, seeds, [])
/-- At each drawn table a relation, which counts the messages, ties the code's world to the relay and the game on bytes.
It holds at first, each move shows the same reply on both sides and keeps it, each call returns, and a win on the code is
the event last of the game. -/
def Keeps (r : Rest) (M : ℕ) (win : Tables → World G → α → Prop) (last : α → State G → Box.X Bool) : Prop :=
  ∀ d, let X := Tables.of k r d; ∃ Rel : ℕ → World G → Count × List (Seen G) → OnState G → Prop,
    (∀ seeds, Rel 0 { seeds := seeds } ({}, []) (firstAt k seeds)) ∧
    (∀ ch x u n w t s, Rel n w t s → (x.isOra = false → n < M) → let y := relayAt k X ch x t s ⟨List.ofFn u, 0⟩
      (World.move k X u x w).1 = y.1.1 ∧ Rel (if x.isOra then n else n + 1) (World.move k X u x w).2 y.1.2 y.2.1) ∧
    (∀ n w t s, Rel n w t s → w.broke = false) ∧
    ∀ a n w t s, Rel n w t s → win X w a → Tables.valueOf X.ora (last a s.1.2.2.2) = true
end Refine.Moulin
