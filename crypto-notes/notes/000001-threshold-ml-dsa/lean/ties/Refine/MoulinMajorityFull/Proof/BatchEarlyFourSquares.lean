import Refine.MoulinMajorityFull.Proof.BatchEarlyThree
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup}

theorem startOf_facts (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) :
    (startOf sz pts0 pt).values = [] ∧ (startOf sz pts0 pt).signs = sz.signs.val ∧ (startOf sz pts0 pt).kept = [] := by
  unfold startOf; split <;> simp [Prog.start]

theorem three_facts (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (k N : ℕ) (r3 : Broadcast G) :
    let M3 := (afterTakes (startOf sz pts0 pt) k).land (landedSums N r3)
    M3.values = landedSums N r3 ∧ M3.signs = sz.signs.val ∧ M3.kept = [] := by
  obtain ⟨h1, h2, h3⟩ := startOf_facts sz pts0 pt
  simp [afterTakes, Prog.land, Prog.take, h1, h2, h3]

theorem three_squaresOk (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (k : ℕ) (r3 : Broadcast G) :
    ((afterTakes (startOf sz pts0 pt) k).land (landedSums sz.signs.val r3)).SquaresOk ↔
      ∀ n < sz.signs.val, (r3.sum n).1 ≠ 0 ∧ IsSquare (r3.sum n).1 := by
  obtain ⟨hv, hs, -⟩ := three_facts sz pts0 pt k sz.signs.val r3
  simp only [Prog.SquaresOk, hv, hs]
  refine forall₂_congr fun n hn => ?_
  rw [landedSums, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range]
end Refine.MoulinMajorityFull.Batch
