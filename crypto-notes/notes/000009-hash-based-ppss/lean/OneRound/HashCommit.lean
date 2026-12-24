import OneRound.Sharing

/-! The one-round protocol with the PRF and the commitments built from the random oracle (Corollary 6). -/

open scoped Classical

namespace OneRound

variable {X : Type} (Y : X → Type) (Ctx F Rand Γ : Type) [Fintype Rand] [Inhabited Rand] [Fintype Γ]

/-- The commitment `γ = H(c, x, ω)` with the opening `ω`, for a domain of the oracle beside `Y`. -/
@[reducible] noncomputable def hashCom : Commitment (Both Y fun _ : Ctx × F × Rand => Γ) Ctx F where
  Rand := Rand
  Γ := Γ
  Opening := Rand
  commit c x ω := .ask (.inr (c, x, ω)) fun γ => .ret (γ, ω)
  opens c γ x ω := .ask (.inr (c, x, ω)) fun γ' => .ret (decide (γ' = γ))
  complete _ _ _ _ := decide_eq_true rfl

namespace Sharing

variable (Server Key : Type) (T : ℕ)

/-- The oracle `H₁`: any oracle `Y`, a domain for the PRF and a domain for the commitments. -/
abbrev Domains := Both (Both Y fun _ : Key × Sets Server T × (Server → Option Γ) => F) fun _ : Ctx × F × Rand => Γ

variable {Ctx F Server T}

@[reducible] noncomputable def hashed (f₀ B : ℕ) (index : Server ↪ ℕ) (point : Server ↪ F)
    (ctx : Sets Server T → Server → Ctx) : Params (Domains Y Ctx F Rand Γ Server Key T) Server F :=
  { T, f₀, B, index, point, Ctx, ctx, Com := hashCom _ Ctx F Rand Γ }

variable {Y Rand Γ Key}

/-- The PRF on its domain. -/
def domainPRF (key : Key) (ℓ : Sets Server T × (Server → Option Γ)) : Alg (Domains Y Ctx F Rand Γ Server Key T) F :=
  (hashPRF key ℓ).left

end Sharing

end OneRound
