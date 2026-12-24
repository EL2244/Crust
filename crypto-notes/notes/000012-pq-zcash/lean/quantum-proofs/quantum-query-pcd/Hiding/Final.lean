import Hiding.Delete
import Hiding.View
import Hiding.Levels
import Hiding.LeaveHid
/-! Theorem 16. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
lemma gap_tri (p q p' q' p'' q'' : ℝ) : gap p q p'' q'' ≤ gap p q p' q' + gap p' q' p'' q'' := by
  have e : ∀ a b c d : ℝ, gap a b c d = ‖(⟨√a, √b⟩ : ℂ) - ⟨√c, √d⟩‖ := fun a b c d => by rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl
  rw [e, e, e]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M M' : Type} [Fintype M] [Fintype M']
theorem zero_knowledge (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) {n : ℕ} (hn : P.wsum + P.asks * S.w ≤ n)
    (room : n ≤ S.π.n0) (η0 : 0 ≤ η) (z0 : 0 ≤ ζ0) (z1 : 0 ≤ ζ1) (tst : P.Tested S.good fun _ _ => True) :
    |P.acc S.real True (S.start m0) - P.acc S.sim True (S.start m0)| ≤ P.asks * (ζ0 + ζ1 + (4 * (S.l + S.height : ℕ) + 4) * √(n * η)) +
      4 * (P.tsum + P.asks * (√(S.π.iota * S.q) + √m)) * √(P.asks * η) := by
  have : Nonempty (Pf Y D Dig Non m) := ⟨S.L.pf (fun _ => S.L.d0) S.L.n0 0⟩
  have tot : ∀ {Wd : World C (some : Cu → Option Cu) Y (X × Θ) (Pf Y D Dig Non m)}, Wd.Good →
      P.acc Wd True (S.start m0) + P.acc Wd False (S.start m0) = 1 := fun h => (P.acc_total h _).trans (S.start_nn m0)
  have g1 := gap_abs (P.acc0 ..) (P.acc0 ..) (P.acc0 ..) (P.acc0 ..) (tot S.good_real) (tot S.good_B)
  have g2 := gap_abs (P.acc0 ..) (P.acc0 ..) (P.acc0 ..) (P.acc0 ..) (tot S.good_B') (tot S.good_C)
  have f1 := (gap_tri ..).trans (add_le_add (S.far_levels P m0 hn room η0) (S.far_hid P m0 hn room η0))
  have f2 := S.far_calls η0 P m0 hn room
  have v1 := S.tv_view z0 True P (S.start m0) tst
  have v2 := S.tv_view z0 False P (S.start m0) tst
  have v3 := S.tv_point z1 True P (S.start m0)
  have v4 := S.tv_point z1 False P (S.start m0)
  rw [S.start_nn, mul_one] at v1 v2 v3 v4
  have a1 := abs_le.1 (g1.trans f1)
  have a2 := abs_le.1 (g2.trans f2)
  have := tot S.good_B; have := tot S.good_B'; have := tot S.good_C; have := tot S.good_sim
  exact abs_le.2 ⟨by linarith, by linarith⟩
/-- On the branch that f gives, the honest world returns the prover's proof. -/
theorem real_proof (r : X × Θ) (g : S.Rec) (f) (h : S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 (fun _ => True) f ∧
    S.has (S.dat r g) g.2.2.2.1 g.1 (fun _ => True) f) : S.real.pf r g = piR S.L (S.prover r) g.1 g.2.1 g.2.2.1 f := by
  obtain ⟨n, a, b, v, t⟩ := g
  obtain ⟨rfl, rfl⟩ := (S.real_iff r n a b v t f).1 h
  refine congrArg (S.L.pf · n _) (funext fun k => ?_)
  exact if_congr Iff.rfl rfl (S.dat_hist r n a b _ f k)
end Zk
end QueryPcd
