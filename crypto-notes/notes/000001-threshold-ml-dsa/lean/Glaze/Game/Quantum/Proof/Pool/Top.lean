import Glaze.Game.Quantum.Proof.Pool.Gains
/-! # The pool against quantum calls: the parts give the claim -/
set_option exponentiation.threshold 700
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Classical JointTest _root_.Quantum

theorem realizes_of (hL : Laid) (hK : Keyed) (hS : Salted) (hX : Measured) (hB : Bound) (hR : Drawn) (hD : Parted) (hT : Tied) (hE : Ends) :
    Quantum.Realizes := by
  intro Γ C n Qr Z V _ ν 𝒜 q d h M row few cnt B
  refine ⟨?_, gained Γ C n Qr Z V ν 𝒜 q d h M row cnt⟩
  have l := hL Γ C n Qr Z V ν 𝒜 q d h M row few cnt
  have k := hK Γ C n Qr Z V ν 𝒜 q d h M row few cnt
  have s := hS Γ C n Qr Z V ν 𝒜 q d h M row few cnt
  have x := hX Γ C n Qr Z V ν 𝒜 q d h M row few cnt
  have b := hB Γ C n Qr Z V ν 𝒜 q d h M row few cnt
  have r := hR Γ C n Qr Z V ν 𝒜 q d h M row few cnt
  have p := hD Γ C n Qr Z V ν 𝒜 q d h M row few cnt
  have last := (hT Γ C n Qr Z V ν 𝒜 q d h M row few cnt).trans (hE Γ C n Qr Z V ν 𝒜 q d h M row few cnt)
  dsimp only at l k s x b r p
  have T (i) : 0 ≤ truly C n.Qa n.Qs Qr i ν 𝒜 := Env.pr_nonneg ..
  have D (i) : 0 ≤ deeply C n.Qa n.Qs Qr i ν 𝒜 := Env.pr_nonneg ..
  have step {a b c x x' e e' : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c) (e0 : 0 ≤ e) (e1 : 0 ≤ e') (x1 : 0 ≤ x') :=
    chains.2.1 a b c x x' e e' b0 (add_nonneg c0 e1) e0 x1
  rw [← add_zero (deeply ..)] at x
  have all := step (D 5) (D 6) (by positivity) (by positivity) (by positivity) (step (D 4) (D 5) (by positivity) (by positivity) (by positivity)
    (step (D 3) (D 4) (by positivity) (by positivity) le_rfl (step (T 2) (D 3) (by positivity) le_rfl (by positivity)
      (step (T 1) (T 2) (by positivity) (by positivity) (by positivity) k s) x) (chains.1 _ _ _ b)) r) p
  refine (Real.sqrt_le_sqrt l).trans (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add last (le_of_eq ?_)) (le_of_eq ?_) all)
  · simp only [poolPlain]; ring
  · simp only [poolRoot, add_zero]

end Glaze.Game.Quantum.Pool
