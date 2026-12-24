import Sylvanite.Spec.Lemmas.Math.Quantum.LocalMore
/-! Embeddings of inputs, and restriction to a part of the oracle and patching as instances of `Local`. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Q Q₁ Q₂ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
/-- Some inputs of `Q` stand for distinct inputs of `Q₁`. -/
structure Emb (R₁ : Q₁ → Type) (R : Q → Type) where
  dec : ∀ q, Option (Σ x, R₁ x ≃ R q)
  inj : ∀ q q' a a', dec q = some a → dec q' = some a' → a.1 = a'.1 → q = q'

namespace Emb
variable (E : Emb R₁ R)

/-- `H₁` on the embedded inputs and `H` elsewhere. -/
def join (H₁ : ∀ q, R₁ q) (H : ∀ q, R q) (q : Q) : R q := (E.dec q).elim (H q) fun a => a.2 (H₁ a.1)

/-- Keeps the embedded part and simulates the rest. -/
def keep : Local R R₁ R where
  Φ := E.join
  link q := (E.dec q).elim (ask (Q := Q₁ ⊕ Q) (R := SumR R₁ R) (.inr q)) fun a =>
    a.2 <$> ask (Q := Q₁ ⊕ Q) (R := SumR R₁ R) (.inl a.1)
  link_eval H₁ H q := by cases h : E.dec q <;> simp [join, h, joinH, PMF.pure_map]
  link_cost q := by
    cases E.dec q
    · exact (Cost.ask _).mono (Nat.zero_le _)
    · exact (Cost.ask _).map _
  src q := (E.dec q).map (·.1)
  side q := {q}
  dep q H₁ H₁' H H' h h' := by
    cases e : E.dec q with
    | none => simp [join, e, h' q]
    | some a => simp [join, e, h a.1 (by simp [e])]

/-- Simulates the embedded part and keeps the rest: `H` patched by an independent table. -/
def drop : Local R R R₁ where
  Φ H H₁ := E.join H₁ H
  link q := (E.dec q).elim (ask (Q := Q ⊕ Q₁) (R := SumR R R₁) (.inl q)) fun a =>
    a.2 <$> ask (Q := Q ⊕ Q₁) (R := SumR R R₁) (.inr a.1)
  link_eval H₁ H q := by cases h : E.dec q <;> simp [join, h, joinH, PMF.pure_map]
  link_cost q := by
    cases E.dec q
    · exact Cost.ask _
    · exact ((Cost.ask _).map _).mono (Nat.zero_le _)
  src q := if (E.dec q).isNone then some q else none
  side q := (E.dec q).elim ∅ fun a => {a.1}
  dep q H H' H₁ H₁' h h' := by
    cases e : E.dec q with
    | none => simp [join, e, h q (by simp [e])]
    | some a => simp [join, e, h' a.1 (by simp [e])]

variable [DecidableEq Q] [DecidableEq Q₁]

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]

theorem unif_map {q x} (e : R₁ x ≃ R q) : (unif R₁ x).map e = unif R q := by
  ext r
  rw [PMF.map_apply, tsum_eq_single (e.symm r) fun b hb => if_neg fun h => hb (by simp [h])]
  simp [Fintype.card_congr e]

end Emb

/-- The right summand. -/
def Emb.inr : Emb R₂ (SumR R₁ R₂) where
  dec | .inr q => some ⟨q, .refl _⟩ | .inl _ => none
  inj := by rintro (q | q) (q' | q') a a' h h' e <;> cases h <;> cases h'; cases e; rfl

def Emb.comp {Q₀ : Type} {R₀ : Q₀ → Type} (E : Emb R₀ R₁) (E' : Emb R₁ R) : Emb R₀ R where
  dec q := (E'.dec q).bind fun a => (E.dec a.1).map fun b => ⟨b.1, b.2.trans a.2⟩
  inj q q' a a' h h' e := by
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h h'
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨x', hx', y', hy', rfl⟩ := h'
    exact E'.inj _ _ _ _ hx hx' (E.inj _ _ _ _ hy hy' e)

instance (q : Empty) : Fintype (Empty.elim q : Type) := q.elim
instance (q : Empty) : Nonempty (Empty.elim q : Type) := q.elim

end Sylvanite.Quantum
