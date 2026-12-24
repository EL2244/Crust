import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
/-! A register and a query over a sum of two oracles, seen from the left one. -/
namespace Sylvanite.Quantum
variable {Q₁ Q₂ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}

/-- Two functions side by side. -/
def joinH (H₁ : ∀ q, R₁ q) (H₂ : ∀ q, R₂ q) : ∀ q, SumR R₁ R₂ q
  | .inl q => H₁ q
  | .inr q => H₂ q

/-- The same register, with the left part of its domain. -/
@[reducible] def Reg.left (M : Reg (Q₁ ⊕ Q₂)) : Reg Q₁ where
  W := M.W
  D := M.D.toLeft
  init := M.init

/-- The query when the right oracle is the function `H₂`. -/
def Query.left {M : Reg (Q₁ ⊕ Q₂)} (q : Query (SumR R₁ R₂) M) (H₂ : ∀ q, R₂ q) :
    Query R₁ M.left where
  at' w := (q.at' w).bind Sum.getLeft?
  σ H := q.σ (joinH H H₂)
  dom w c h := by
    rcases e : q.at' w with _ | c' | c' <;> simp [e] at h
    subst h; simpa using q.dom w _ e
  reads H H' w h := q.reads _ _ w fun c e => by
    rcases c with c | c
    · exact h c (by simp [e])
    · rfl
  keeps H w := by rw [q.keeps]

end Sylvanite.Quantum
