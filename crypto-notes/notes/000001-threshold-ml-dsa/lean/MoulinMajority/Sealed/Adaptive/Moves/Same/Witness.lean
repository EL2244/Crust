import MoulinMajority.Sealed.Adaptive.Moves.Same.Statement
/-! # The premises on whole names can be met, and two controls

At each table some map ν fits an empty list of first bytes and any one task, where a key generation holds the hash of its committee. No map fits a list with two values under one name. A map that gives another hash for a
committee reads a half of a pair key at another input. These claims are on values. No run of a machine is played here.
Only the clause on committees is shown to be needed, at a pair of a party with itself, which by reading no run names. The clause on first bytes is shown to fail at some list, and the premise on tasks has no control. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Moulin.Proof
open Moulin.Engine (nth)

/-- Some ν fits the hashes of the committees and one task. -/
def Met : Prop := ∀ (G : Setup) (C : Finset (Party G)) (T : Making.Site) o pk cx (t : MoulinMajority.Task (G.static C)) (parts : List Bytes), fixed o (T.cohorts pk) = .pure cx →
  (∀ ρ, t = .keygen ρ → parts.getD 3 [] = cx ρ) → ∃ ν, Fills ν G cx [] ∧ Named ν o pk cx parts t
/-- No ν fits two values of the first bytes under one name. -/
def NoFill : Prop := ∀ (G : Setup) cx (m : MoulinMajority.Sealed.OnBytes.Moves.Made) (y y' : Bytes), y ≠ y' → ¬ ∃ ν, Fills ν G cx [(m, y), (m, y')]
/-- If ν gives another hash for a committee with members, some half of a pair key has another value at some table. -/
def OtherName : Prop := ∀ (G : Setup) (C : Finset (Party G)) ν pk (cx : ℕ → Bytes) top ρ, ∀ a ∈ G.members ρ, (cx ρ).length = 64 → List.ofFn (ν ⟨[], ρ, ρ⟩) ≠ cx ρ →
  ∃ o k, ∃ h : MoulinMajority.Sealed.OnBytes.Moves.Handle (G.static C), fixed (downTable ν o) (MoulinMajority.Sealed.OnBytes.Moves.Making.valueMore pk cx top (.half k a a h)) ≠
    (fixed o (Making.valueMore pk cx (.half (List.ofFn k) ((upHandle ν h).input a a)))).map fun (u : Stream) (n : Fin 64) => nth u n
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
