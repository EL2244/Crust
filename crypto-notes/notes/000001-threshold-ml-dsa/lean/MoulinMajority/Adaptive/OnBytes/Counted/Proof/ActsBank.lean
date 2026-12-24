import MoulinMajority.Adaptive.Counted.Proof.Bank
/-! # A credit for falls that each move pays ahead -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Acts
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Stored (Framed due)
variable {G : Setup} [Fair G] (Q H S L : ℕ) {m n : ℕ} {z : Stand G}

/-- The credit after m moves that pay. Each pays for a run, and Q towards a patch at the price 32 Q until 16 such shares are cashed for a run. -/
def purse (m n : ℕ) (z : Stand G) : ℕ := (m - 16 * cashed z.w) * Q + credit (32 * Q) H S L (min m G.maxRuns) 0 n z
theorem credit_split (P R U : ℕ) (z : Stand G) : credit P H S L R U n z = (U - cashed z.w) / 2 * P + credit P H S L R 0 n z := by
  simp only [credit, banked, Nat.zero_sub, Nat.zero_div, Nat.add_mul]; omega
theorem purse_move (h : z.Tidy) (few : Few n z) (le : runMoves z.w ≤ m) (x : Move G) :
    Leaves (fun y => y.2.Tidy ∧ Few (n + 4) y.2 ∧ runMoves y.2.w ≤ m + 1 ∧
      purse Q H S L (m + 1) (n + 4) y.2 ≤ purse Q H S L m n z + (Q + 63 * H + 262 * S + 2 * L)) (Stored.answer (.move x) z) := by
  refine ((z.move_steps _ _ x).leaves.and (bank_move 0 H S L (m + 1) n z h few (by omega) x)).mono fun y ⟨s, a, b, c, d⟩ => ⟨a, b, by omega, ?_⟩
  have e₁ := banked_step (cashed y.2.w + cashed z.w) h s (Nat.le_add_right ..)
  have e₂ := banked_step (cashed y.2.w + cashed z.w + 1) h s (by omega)
  have e₃ := (cashed_le y.2.w).1; have e₄ := (cashed_le z.w).1
  have e₅ := Nat.mul_le_mul_right Q (show m + 1 - 16 * cashed y.2.w + banked 0 z.fallen y.2.w * 32 ≤ m - 16 * cashed z.w + banked 0 z.fallen z.w * 32 + 1 by
    simp only [banked] at *; omega)
  have e₆ := Nat.mul_le_mul_right (257 * S + L) (show min (m + 1) G.maxRuns - z.w.runs.length ≤ min m G.maxRuns - z.w.runs.length + 1 by omega)
  simp only [purse, credit, show y.2.fallen = z.fallen from congrArg List.toFinset s.1, ← Nat.mul_assoc, Nat.add_mul] at *
  omega
theorem purse_fall (h : z.Tidy) (few : Few n z) (le : runMoves z.w ≤ m) (short : z.s.stored.length ≤ n) (j : Party G) :
    Leaves (fun y => y.2.Tidy ∧ Few n y.2 ∧ runMoves y.2.w ≤ m + 1 ∧ purse Q H S L (m + 1) n y.2 + (if z.May j then
      ((due z.w.committed (G.committee j)).map fun x => 32 * Q + visits z j x * H).sum + shows z j * S else 0) ≤
      purse Q H S L m n z + (Q + 257 * S + L)) (Stored.answer (.fall j) z) := by
  have key : Leaves (fun y => cashed y.2.w = cashed z.w) (Stored.answer (.fall j) z) := by
    rw [Stored.answer]
    split_ifs; swap; · exact rfl
    refine .map _ ((Stored.patches_kept _ h).mono fun y ⟨_, f⟩ => ?_)
    have g := f.trans (framed_without y j)
    have e := congrArg (List.countP fun y => 16 ≤ y.2.1.past.length ∧ y.2.1.sid ∈ z.w.committed.map (some ·.1)) g.early
    rw [List.countP_map, List.countP_map] at e
    rw [cashed, show (y.without j).w.committed = _ from g.committed]; exact e
  refine (key.and ((banks (32 * Q) H S L (m + 1) n z h few (by omega) short).2 j)).mono fun y ⟨e, a, b, c, d⟩ => ⟨a, b, by omega, ?_⟩
  have e₁ := Nat.mul_le_mul_right Q (show m + 1 - 16 * cashed z.w ≤ m - 16 * cashed z.w + 1 by omega)
  have e₂ := Nat.mul_le_mul_right (257 * S + L) (show min (m + 1) G.maxRuns - z.w.runs.length ≤ min m G.maxRuns - z.w.runs.length + 1 by omega)
  rw [credit_split, credit_split _ _ _ _ _ _ z, e] at d
  simp only [purse, credit, e, Nat.add_mul] at *
  omega
end MoulinMajority.Adaptive.Code.Acts
