import Refine.SeedEngine.Statement.Run
/-! # The coordinator opens what the parties seal

Algorithm 7 of specs/seed-engine.md, on the specification. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- Target j has the keys k j. Two targets hold one name, one pair key and one mark. -/
def Matched (P : Plan) (k : ℕ → keys.Keys) : Prop := ∀ j ∈ allTargets P, (k j).me.val = j ∧ ∀ l ∈ allTargets P, l ≠ j →
  (k j).«name» = (k l).«name» ∧ (keyList (k j).pairs)[l]! = (keyList (k l).pairs)[j]! ∧ markOf (k j) l = markOf (k l) j
/-- **Honest seals open.** All targets seal messages with the lengths of round r under one view, on a plan with no seals or with a guard.
Then the coordinator reads these messages, and each target accepts the sum of tags that ends its reply. -/
def Unseals : Prop := ∀ P (k : ℕ → keys.Keys) (x : ℕ → Party) (b : ℕ → Bytes) r g, Regular P → (P.seals.isSome → guards P ≠ 0) → Matched P k →
  (∀ j ∈ allTargets P, (x j).plan = P ∧ (x j).me = j ∧ (x j).g = g ∧ (x j).done + 1 = r ∧ (b j).length = sentIn P r j) →
  let m := (allTargets P).map fun j => ((x j).seal (k j) (b j)).1
  unsealed P r g m = (allTargets P).map b ∧ ∀ v ∈ ranks P, ∀ c : Bytes, let j := holder P v
    ((x j).seal (k j) (b j)).2.untagged c.length (c ++ sumTo P r m v) = .ok c
/-- The premises can be met, on a plan changed by hand: sealed keys match, and in some round a party seals a message with a list. -/
def SealedMet : Prop := ∃ P k r, Regular P ∧ guards P ≠ 0 ∧ Matched P k ∧ (∀ j ∈ allTargets P, Either (k j) ∧ (k j).terms = P.terms ∧ GuardedAs P (k j)) ∧
  1 ≤ r ∧ r ≤ rounds P ∧ ∃ j ∈ allTargets P, (listers P r).testBit j

end Refine.SeedEngine.Batch
