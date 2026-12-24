import ExactSeeds.Statement.Further
import ExactSeeds.Proof.DetachRun
import ExactSeeds.Proof.GameTheta
import ExactSeeds.Proof.Delta
/-! # Releases lie within `2^-70` of stock signatures -/
noncomputable section
namespace ExactSeeds.Proof
open Common Online Further

/-- A bound on `p` times a distance gives the distance, once `p` is at least 0.132. -/
theorem close_arith {p d δ x : ℝ} (hp : 0.132 ≤ p) (hd : 0 ≤ d) (hδ : δ ≤ 2 / 3 / 2 ^ 70) (hx : x ≤ 1 / 2 ^ 80)
    (h : p * d ≤ 0.195356 * δ + x) : d ≤ 1 / 2 ^ 70 := by
  have := mul_le_mul_of_nonneg_right hp hd
  have e : (1 : ℝ) / 2 ^ 80 = 1 / 1024 / 2 ^ 70 := by norm_num
  linarith

theorem close_of (hO : Often) : Close := by
  intro H f carry A s mu named n S stock k1 k2 hn hA hp
  have f0 := Terms.fine_nonneg A; have k0 := Terms.kept_nonneg A; have w0 := Terms.wide_nonneg S.B A
  rw [Further.Regular] at hA
  have p : 0.132 ≤ chance H A s mu := hp.elim id fun c => by
    have := (hO H A s mu k1 k2).2
    have e : (1 : ℝ) / 2 ^ 80 ≤ 0.001 := by norm_num
    linarith
  refine ⟨close_arith p (statDist_nonneg _ _) designDelta.2 (x := wide S.B A) (by linarith)
      (distribution H S A s mu named k1 k2 hn),
    close_arith p (statDist_nonneg _ _) designDelta.2 (x := wide S.B A + if S.carry then 2 * kept A else 0)
      (by split_ifs <;> linarith) ((carried H S A s mu named n k1 k2 hn).trans_eq (add_assoc _ _ _))⟩
end ExactSeeds.Proof
