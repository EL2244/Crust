import ExactSeeds.Prep.Statement.Sized
import ExactSeeds.Witness.LinesChains
/-! # Witness: the carries that the codes keep

An adder that several rows share counts once. The set of adders is computed as a list without repeats. -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Finset Lines Sizes ExactSeeds.Witness
open scoped BigOperators

deriving instance DecidableEq for Chain
/-- The adders of a chain, as a list. -/
def adderList {ι : Type} : Chain ι → List (Chain ι)
  | .col _ => []
  | .add a b => .add a b :: (adderList a ++ adderList b)
  | .neg a | .two a => adderList a
theorem mem_adderList {ι : Type} {a c : Chain ι} : c ∈ adderList a ↔ c ∈ adders a := by
  induction a <;> simp [adderList, adders, *]
theorem carries_eq {κ ι : Type} [Fintype κ] [DecidableEq ι] (chain : κ → Chain ι) (w : ℕ) (l : List κ) (all : ∀ i, i ∈ l) :
    carries chain w = ((l.flatMap fun i => adderList (chain i)).dedup.map fun c => (c.most w).size - 1).sum := by
  rw [← List.sum_toFinset _ (List.nodup_dedup _), carries]
  refine sum_congr (Finset.ext fun c => ?_) fun _ _ => rfl
  simp [mem_adderList, all]

theorem carries9_large : carries chain9 23 = 9 * 72 :=
  (carries_eq _ _ (List.finRange 9) (List.mem_finRange (n := 9))).trans (by decide +kernel)
theorem carries9_small : carries chain9 10 = 9 * 33 :=
  (carries_eq _ _ (List.finRange 9) (List.mem_finRange (n := 9))).trans (by decide +kernel)
/-- **The carries of the codes.** For each line of 23 bits and of ten bits, the chains keep 72 and 33 carries among nine holders,
146 and 68 among thirteen, 98 and 46 among seventeen and among twenty-five with eight corrupt, and 125 and 60 among twenty-five
with twelve corrupt. The four rows among thirteen are written with no shared adder. For 13, 17 and 25 holders only carries are
counted, and no design, frame or bound on small circuits is shown. -/
theorem codes_carries : (carries chain9 23 = 9 * 72 ∧ carries chain9 10 = 9 * 33) ∧
    (carries chain13 23 = 4 * 146 ∧ carries chain13 10 = 4 * 68) ∧ (carries chain17 23 = 17 * 98 ∧ carries chain17 10 = 17 * 46) ∧
    (carries chain25 23 = 25 * 98 ∧ carries chain25 10 = 25 * 46) ∧
    carries chain25wide 23 = 25 * 125 ∧ carries chain25wide 10 = 25 * 60 := by
  have a := fun w => carries_eq chain13 w (List.finRange 4) List.mem_finRange
  have b := fun w => carries_eq chain17 w (List.finRange 17) (List.mem_finRange (n := 17))
  have c := fun w => carries_eq chain25 w (List.finRange 25) (List.mem_finRange (n := 25))
  have d := fun w => carries_eq chain25wide w (List.finRange 25) (List.mem_finRange (n := 25))
  refine ⟨⟨carries9_large, carries9_small⟩, ?_⟩
  simp only [a, b, c, d]
  decide +kernel
end ExactSeeds.Prep.Witness
