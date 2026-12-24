import Gyre.Keyed.Quantum.Proof.Top
/-! # The steps joined, for any good suite -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Quantum
variable {p : Setup} {π : Primitives}

theorem down_any (h₀ : Splits) (h₁ : Conceals) (h₂ : Scrubs) (h₃ : Redraws) (h₄ : Follows) {Γ : Suite} (G : Γ.Good) (enc mat H E)
    (𝒜 : Adversary p π) (NG N a : ℕ) {e₁ x e₂ e₃ b : ℝ} (hp : p.Ok) (hT : 2 ≤ p.T) (hr : p.rows ≤ 2 ^ 24) (he : Function.Injective enc)
    (z₁ : 0 ≤ e₁) (zx : 0 ≤ x) (z₂ : 0 ≤ e₂) (m : Meets 𝒜 a e₁ x e₂ e₃)
    (hb : Env.closed.Pr (Late.game (format mat) Γ H E NG N (simulator enc mat Γ H E 𝒜)) ≤ b + e₃) :
    chance p.C True (client enc mat Γ H E NG N 𝒜) ≤ rooted p a e₁ x e₂ e₃ b := by
  have c := fun k => (m k).1
  have a₀ := h₀ p π enc mat Γ G H E 𝒜 NG N a hp hT hr he c e₁ z₁ fun k => (m k).2.1
  have a₁ := games.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 _ _ _ _ ENNReal.toReal_nonneg
    (h₁ p π enc mat Γ G H E 𝒜 NG N a hp hT hr he c x e₂ zx z₂ fun k => (m k).2.2.1)
  have a₂ := h₂ p π enc mat Γ G H E 𝒜 NG N a hp hT hr he c
  have a₃ := h₃ p π enc mat Γ G H E 𝒜 NG N a hp hT hr he c
  have a₄ := h₄ p π enc mat Γ G H E 𝒜 NG N a hp hT hr he c
  have l : wins 1 enc mat Γ H E NG N 𝒜 + e₂ ≤ b + e₃ + 2 * p.N * a / 2 ^ 256 + e₂ := by dsimp only at a₂ a₃ a₄; linarith
  have := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) zx) (add_le_add_left (Real.sqrt_le_sqrt l) x) 2
  unfold rooted; change wins 0 enc mat Γ H E NG N 𝒜 ≤ _ at a₁; linarith
/-- The shadow of a quantum adversary meets the three rules. -/
theorem meets_shadow (A : Attacker (Public p.N π) (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)) {a q d k : ℕ}
    (caps : A.Caps Sum.isLeft 1 q d k) (ha : ∀ key, Law.Calls Sum.isRight (A.shadow key) a) :
    Meets A.shadow a (collisions p q d k a) (2 * √(d * q / 2 ^ 256)) (k / 2 ^ 256) (chains p π q d k a) := fun key => by
  let B : Attacker Unit _ _ _ := ⟨A.S, A.start, fun _ => A.tree key⟩
  have cB : B.Caps Sum.isLeft 1 q d k := ⟨caps.1, fun _ => caps.2 key⟩
  refine ⟨ha key, ?_, ?_, ?_⟩
  · have := allClaims.2.2.2.2.2.2.2.2.1 _ _ _ B _ 1 q d k cB 2 (2 * busy p * a) (1 / 2 ^ 512) (by positivity)
    unfold collisions; norm_num at this ⊢; exact this
  · have := allClaims.2.2.1.1 _ _ _ B _ 1 q d k cB 1 0 (1 / 2 ^ 256)
    simp only [div_eq_mul_inv, one_mul, Nat.cast_one, Nat.cast_zero, zero_add] at this ⊢; exact this
  · have := allClaims.2.2.2.2.2.2.2.2.2.1 _ _ _ B Sum.isLeft hashes q d k (sizes p π) (chained p π * a) (parted p * a) (Late.share p)
      ⟨caps.1, fun _ => fewer ((caps.2 key).mono (fun f u => ⟨⟨1, u⟩, calls_fewer u le_rfl⟩) le_rfl le_rfl le_rfl)
        (fun x u => (Bool.and_eq_true_iff.1 u).1) le_rfl⟩ (share_nonneg p) fun _ _ => le_rfl
    unfold chains; push_cast at this; exact this
end Gyre.Keyed.Typed.Lifted
