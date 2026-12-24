import Rime.Estimates.Proof.Box.One
import Rime.Estimates.Proof.Box.RenyiEach
open Common.Hop
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Function Shared.Games Common
open scoped ENNReal
theorem start_moment {a : ℝ} (ha : 1 < a) (ρ : Row) {c : ℝ≥0∞}
    (h : moment a (sampled ρ.dist ρ.family) (Piece.hinted ρ.dist ρ.family) 1 ≤ c) :
    moment a (startLaw ρ false) (startLaw ρ true) 1 ≤ c := by
  unfold startLaw
  refine (moment_bind_le (d := c) ha (moment_one ha _) fun ⟨rho, A, g⟩ => ?_).trans_eq (one_mul c)
  exact (Moment.moment_map ha _ _ (fun s : List Pair × Pair => (⟨rho, A, g, s.1, s.2⟩ : Start)) 1).trans h
theorem order_one : (1 : ℝ) < 16384 := by norm_num
theorem exp_order {x y : ℝ} (h : x ≤ 16383 * y) (hy : 0 ≤ y) : Real.exp (x / 16384) ≤ Real.exp y :=
  Real.exp_le_exp.2 (by rw [div_le_iff₀ (by norm_num)]; linarith)
end Rime.Estimates.Rest.Core
