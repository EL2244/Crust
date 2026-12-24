import Cost.Statement.StockQuantum
import Cost.Proof.Stock.Top
import Cost.Proof.Quantum.Usual
import Cost.Proof.Quantum.Below
import Cost.Proof.Control.All
import Quantum.Lift.Proof.Played
/-! # The counted bound at a shadow -/
noncomputable section
namespace Cost.Ladder
open Classical Common Common.Ladder Superposed
open Data (code)

theorem bound_mono {v : Gains} {L qs : ℕ} {p p' : ℝ} (h : p ≤ p') (a : 0 ≤ v.hideX 1 ((2 * L + 3) * qs + 7) ((L * qs : ℕ) * (1 / 2 ^ 6142)))
    (b : 0 ≤ v.freshX 1 ((2 * L + 3) * qs + 7) (L * qs) (1 / 2 ^ 6142)) : stockBound v L qs p ≤ stockBound v L qs p' := by
  have gm {x e a b : ℝ} (hx : 0 ≤ x) (hab : a ≤ b) : grow x e a ≤ grow x e b :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hx) (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left hab _)) _) 2
  exact gm b (gm a (by linarith))
theorem at_depth (p : ℝ) : stockBound (Quantum.sharp (2 ^ 128) (2 ^ 64) (2 ^ 128)) 1000 (2 ^ 64) p + 1 / 2 ^ 395 ≤
    (1 + 1 / 2 ^ 100) * max 0 p + 1 / 2 ^ 185 :=
  (add_le_add_left (bound_mono (le_max_right 0 p) (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) _).trans
    (Quantum.Lifting.depth_size _ (le_max_left ..))
theorem stockQuantum : StockQuantum := by
  obtain ⟨M₁, M₂, M₃, s₁, s₂, s₃, h⟩ := stock_of stockFromLatticesRules 1000 (by norm_num)
  refine ⟨M₁, M₂, M₃, s₁, s₂, s₃, fun O ν A hρ g0 g1 c s w => ?_⟩
  obtain ⟨r₁, r₂, r₃, b⟩ := h O ν _ _ A.shadow s w
  obtain ⟨b₁, b₂⟩ := b _ (Quantum.Lifting.sharp_bounds c)
  have carry (I' α' : Type) [Data I'] [Data α'] [Nonempty α'] (M : Reduction) {T} (fit : ∀ i : I', (code i).size ≤ 2 ^ 18)
      (r : O.RunsProgrammed I' α' M A.shadow (2 ^ 64) T) : O.Carries I' α' M A (2 ^ 64) T (2 ^ 128) (2 ^ 64) (2 ^ 128) :=
    ⟨r, fun i => let x := (ladders O Instance (Bytes × Sig) I' α' M T 1 _ _ _ i (fit i) g0).2 A _ c r
      ⟨x.1, x.2, ((laddersUnroll O).2 Instance (Bytes × Sig) I' α' M T 1 _ _ _ i (fit i) g0).2 A _ c r⟩⟩
  exact ⟨stockSteps O hρ g1, carry _ _ _ size_instance r₁, carry _ _ _ size_instance r₂,
    carry _ _ _ (fun a => le_trans (Nat.le_succ_of_le (Nat.le_add_right ..)) (size_instance (a, 0))) r₃,
    b₁.trans (at_depth _), b₂.trans (at_depth _)⟩
end Cost.Ladder
