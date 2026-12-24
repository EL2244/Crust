import Aggregate.Flat.Statement
import Aggregate.Outer.Proof.Reader.Caps
open Aggregate.Iop.Levels

/-! # The six systems: lines of the opening, lengths of messages and counts of rounds and calls -/

noncomputable section
namespace Aggregate.Flat
open Classical Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Reader

/-- Whether a step is a message, and its words. -/
def shape : Step → Bool × ℕ
  | .msg d => (true, d.w)
  | .draw d => (false, d.w)
def single : List (Bool × ℕ) → Bool
  | (true, _) :: (true, _) :: _ => false
  | _ :: l => single l
  | [] => true
theorem single_of : ∀ ss : List Step, single (ss.map shape) = true → Single ss
  | [], _ => trivial
  | [.msg _], _ => trivial
  | .draw _ :: ss, h => single_of ss h
  | .msg _ :: .draw d :: ss, h => single_of (.draw d :: ss) h
  | .msg _ :: .msg _ :: _, h => by cases h
theorem fit_of (ss : List Step) (h : ((ss.map shape).all fun x => x.2 ≤ if x.1 then 1280 else 102) = true) :
    AllFit 1280 102 ss := fun s hs => by
  have := List.all_eq_true.1 h _ (List.mem_map_of_mem hs)
  cases s <;> simpa [shape, Step.Fits] using this

/-- The numbers of a suite: lengths of messages and runs, counts of rounds, calls and places, and the lines of the
opening. -/
def Suite.Numbers (Z : Suite) (R c : ℕ) : Prop := R ≤ 1000 ∧ ∀ x ∈ Z.systems,
  (let ss := checkSteps e2 5 (kind x.2) (Z.steps x.2);
    single (ss.map shape) = true ∧ ((ss.map shape).all fun s => s.2 ≤ if s.1 then 1280 else 102) = true ∧
      rounds ss ≤ R ∧ 1 + ((Z.grinds x.2).length + levelCost 1 (x.2.1 + 13) x.2.2.2) ≤ c) ∧
  (levelsFit (x.2.1 + 13) x.2.2.2 = true ∧ 2 ≤ x.2.2.2.length ∧ x.2.2.2.length ≤ 3 ∧ (∀ l ∈ x.2.2.2, 1 ≤ l.k ∧ l.k ≤ 10) ∧
    placesAt (kind x.2) ≤ 167772157 ∧
    ∀ j ∈ List.range 3, depthAt (kind x.2) j ≤ 32 ∧ commitAt (rounds (Z.steps x.2)) x.2.2.2 j < R ∧
      (0 < j → 0 < commitAt (rounds (Z.steps x.2)) x.2.2.2 j)) ∧
  ClassOk (2 ^ 128) 5 target ⟨x.2.1 + 13, 0, 20, x.2.2.2⟩
instance (Z : Suite) (R c : ℕ) : Decidable (Z.Numbers R c) := by unfold Suite.Numbers; infer_instance

theorem plain_numbers : plain.Numbers 356 2045 := by decide +kernel

end Aggregate.Flat
