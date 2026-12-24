import Faest.Spec.Statement
/-! # Unmodified FAEST v3 has the same closed-form bound as FAEST′

Compare the first bound of `PreUnforgeableClosed` with `qp = 0`: the assumption games and the constants are the same. The
reductions are those of `EufCma` and `SufCma`, which program all three challenges, so this checks the bound of
`rem:v3` but not that one proof serves both schemes. The proof is in `Potluck/Unmodified/Closed.lean`. -/
namespace Faest.Unmodified

def eps (C : Ctx) (Q qs : Nat) : Rat := (if C.P.em then 9 else 25) * (Q + 1024 * (qs + 1) : Nat) / 2 ^ C.P.lam

noncomputable def eufClosed (C : Ctx) (B : C.Forger) (Q qs : Nat) (η : Rat) : Rat :=
  C.advTree η (C.treeAdv B) + (1 + η) *
    (C.advOW (C.inverterCapped B) + (if C.P.em then C.advInj (C.injAdv B) else 0) + eps C Q qs)

noncomputable def sufClosed (C : Ctx) (B : C.Forger) (Q qs : Nat) (η : Rat) : Rat :=
  C.advTree η (C.sufTreeAdv B) + (1 + η) *
    (C.advOW (C.sufInverterCapped B) + (if C.P.em then C.advInj (C.sufInjAdv B) else 0) + C.advSPR (C.sprAdv B) + eps C Q qs)

/-- Randomised and deterministic signing, with `Q` queries to each hash. -/
def SameBound : Prop := ForAll fun _ C det A q qs η => ∀ Q, qs ≤ 2 ^ 64 → (∀ t, q t ≤ Q) →
  C.advEUFWire det A ≤ eufClosed C (C.adapt det A) Q qs η ∧ C.advSUFWire det A ≤ sufClosed C (C.adapt det A) Q qs η

/-- The same when the forger chooses `ρ`, as it does in `preGame`. -/
def SameBoundChosenRho : Prop := ForAllRho fun _ C A q qs η => ∀ Q, qs ≤ 2 ^ 64 → (∀ t, q t ≤ Q) →
  C.advEUF A ≤ eufClosed C A Q qs η ∧ C.advSUF A ≤ sufClosed C A Q qs η

end Faest.Unmodified
