import Sponge.Sim
import Processor.Game
/-! Indifferentiability of the sponge from three random oracles, and what it gives for games. -/
namespace Threshold.Sponge
open Skel Classical
open E2E (Y)

/-- The calls of the permutation that chunk j of the output of d on M needs. -/
def calls : XQ → Nat := fun (d, M, j) => (padded d M).length / rate d + (64 * j + 63) / rate d
/-- n calls give all chunks of l: a chunk comes with those before it. -/
def Covered (l : List XQ) (n : Nat) : Prop :=
  ∃ C : List XQ, (∀ p ∈ l, ∃ j, p.2.2 ≤ j ∧ (p.1, p.2.1, j) ∈ C) ∧ (C.map calls).sum ≤ n
/-- No pair is fixed, or the pair of cSHAKE256. -/
def Start (T : List (St × St)) : Prop := T = [] ∨ T = pinned
/-- The input is a string of bytes; and it fills one block at most, if the function is SHAKE128. -/
def Octal (p : XQ) : Prop := IsBytes p.2.1
def Short (p : XQ) : Prop := IsBytes p.2.1 ∧ (p.1 = .shake128 → p.2.1.length < 168)

variable (next : Rule) (fit : XQ → Prop) (term : Nat → Nat → Rat)
abbrev Dis := Prog (XQ ⊕ PQ) (Y ⊕ St) Bool
noncomputable def world (π : St → St) : XQ ⊕ PQ → Y ⊕ St := Sum.map (sponge π) (answer π)
/-- Under π, on every path: the queries to the functions fit, and n calls serve for the calls of D and for its chunks and those of l. -/
def Paid (π : St → St) : Dis → List XQ → Nat → Prop
  | .ret _, l, n => Covered l n
  | .ask (.inl p) k, l, n => fit p ∧ Paid π (k (world π (.inl p))) (p :: l) n
  | .ask (.inr p) k, l, n => 1 ≤ n ∧ Paid π (k (world π (.inr p))) l (n - 1)
  | .coin d k, l, n => ∀ b, d.Supp b → Paid π (k b) l n
/-- The chance that D says true: against the sponge and the permutation, and against the oracles and the simulator. -/
noncomputable def real (T : List (St × St)) (D : Dis) : Rat :=
  (perms T).E fun π => (D.run (fun (_ : Unit) q => .pure (world π q, ())) ()).Pr (·.1)
noncomputable def both (s : Sim) : XQ ⊕ PQ → Orc ((Y ⊕ St) × Sim)
  | .inl p => .ask p fun y => .ret (.inl y, s)
  | .inr p => (s.step next p).map fun r => (.inr r.1, r.2)
noncomputable def ideal (T : List (St × St)) (D : Dis) : Rat :=
  ((D.via (both next) (Sim.start T)).run (lazy (MM.univ Y)) []).Pr (·.1.1)
/-- term t N: for t fixed pairs and N calls. The simulator asks at most four chunks for each call. -/
def Indifferentiable : Prop :=
  (∀ T D N, Start T → (∀ π, (perms T).Supp π → Paid fit π D [] N) → real T D ≤ ideal next T D + term T.length N) ∧
    ∀ (s : Sim) p, (s.step next p).Budget (fun _ => 1) 4
/-- The term for inputs of any length. -/
def termLong (t N : Nat) : Rat := (N : Rat) * (N + 1 + 2 * t) / 2 ^ 256

/-- Under O, on every path: the queries fit, n calls give all chunks and those of l, and the result has the property P. -/
def Spends {α : Type} (O : XQ → Y) (P : α → Prop) : Orc α → List XQ → Nat → Prop
  | .ret a, l, n => Covered l n ∧ P a
  | .ask p k, l, n => fit p ∧ Spends O P (k (O p)) (p :: l) n
  | .coin d k, l, n => ∀ b, d.Supp b → Spends O P (k b) l n
end Threshold.Sponge
