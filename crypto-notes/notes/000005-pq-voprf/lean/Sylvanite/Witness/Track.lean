import Sylvanite.Witness.PrfTools
/-!
Properties of all paths of a program, with a ghost state that follows the queries and answers.
-/
namespace Sylvanite.Witness
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ γ γ' : Type}

/-- From ghost state `g`: each query meets `pre`, and if each answer moves the ghost state along
`step`, the result meets `P`. -/
def Tr (pre : Q → γ → Prop) (step : ∀ q, R q → γ → γ → Prop) (P : α → γ → Prop) :
    Comp Q R α → γ → Prop
  | .pure a, g => P a g
  | .query q k, g => pre q g ∧ ∀ r g', step q r g g' → Tr pre step P (k r) g'
  | .sample p k, g => ∀ b ∈ p.support, Tr pre step P (k b) g

namespace Tr
variable {pre : Q → γ → Prop} {step : ∀ q, R q → γ → γ → Prop} {P P' : α → γ → Prop}
  {P₂ : β → γ → Prop} {pre' : Q' → γ' → Prop} {step' : ∀ q, R' q → γ' → γ' → Prop}

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} {g} (h : Tr pre step P c g)
    (hf : ∀ a g, P a g → Tr pre step P₂ (f a) g) : Tr pre step P₂ (c >>= f) g := by
  induction c generalizing g with
  | pure a => exact hf a g h
  | query q k ih => exact ⟨h.1, fun r g' e => ih r (h.2 r g' e)⟩
  | sample p k ih => exact fun b m => ih b (h b m)

theorem mono {c : Comp Q R α} {g} (h : Tr pre step P c g) (e : ∀ a g, P a g → P' a g) :
    Tr pre step P' c g := by
  induction c generalizing g with
  | pure a => exact e a g h
  | query q k ih => exact ⟨h.1, fun r g' s => ih r (h.2 r g' s)⟩
  | sample p k ih => exact fun b m => ih b (h b m)

theorem map {c : Comp Q R α} {f : α → β} {g} (h : Tr pre step P c g)
    (hf : ∀ a g, P a g → P₂ (f a) g) : Tr pre step P₂ (f <$> c) g := h.bind hf

theorem coin (p : PMF α) {g} (h : ∀ a, P a g) : Tr pre step P (coin p) g := fun a _ => h a

theorem ask {q : Q} {P : R q → γ → Prop} {g} (h : pre q g) (e : ∀ r g', step q r g g' → P r g') :
    Tr pre step P (ask q) g := ⟨h, e⟩

/-- Handlers that keep the relation `I` between their state and the two ghost states. -/
theorem sim {I : σ → γ → γ' → Prop} {h : ∀ q, σ → Comp Q' R' (R q × σ)}
    (hI : ∀ q s g g₁, pre q g → I s g g₁ →
      Tr pre' step' (fun o g₂ => ∃ g', step q o.1 g g' ∧ I o.2 g' g₂) (h q s) g₁)
    {c : Comp Q R α} {g} (hc : Tr pre step P c g) {s g₁} (hs : I s g g₁) :
    Tr pre' step' (fun o g₂ => ∃ g', P o.1 g' ∧ I o.2 g' g₂) (c.sim h s) g₁ := by
  induction c generalizing s g g₁ with
  | pure a => exact ⟨g, hc, hs⟩
  | query q k ih =>
    exact (hI q s g g₁ hc.1 hs).bind fun o g₂ ⟨g', e, i⟩ => ih _ (hc.2 _ g' e) i
  | sample p k ih => exact fun b m => ih b (hc b m) hs

theorem subst {I : γ → γ' → Prop} {h : ∀ q, Comp Q' R' (R q)}
    (hI : ∀ q g g₁, pre q g → I g g₁ →
      Tr pre' step' (fun r g₂ => ∃ g', step q r g g' ∧ I g' g₂) (h q) g₁)
    {c : Comp Q R α} {g} (hc : Tr pre step P c g) {g₁} (hs : I g g₁) :
    Tr pre' step' (fun a g₂ => ∃ g', P a g' ∧ I g' g₂) (c.subst h) g₁ := by
  induction c generalizing g g₁ with
  | pure a => exact ⟨g, hc, hs⟩
  | query q k ih =>
    exact (hI q g g₁ hc.1 hs).bind fun r g₂ ⟨g', e, i⟩ => ih _ (hc.2 _ g' e) i
  | sample p k ih => exact fun b m => ih b (hc b m) hs

/-- A program of weight zero leaves the ghost state alone, if weightless queries do. -/
theorem quiet {w : Q → ℕ} {g}
    (hw : ∀ q, w q = 0 → pre q g ∧ ∀ r g', step q r g g' → g' = g) {c : Comp Q R α}
    (hc : c.Cost w 0) (ha : Always (P · g) c) : Tr pre step (fun a g' => g' = g ∧ P a g) c g := by
  induction c with
  | pure a => exact ⟨rfl, ha⟩
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    obtain ⟨a, b⟩ := hw q (by omega)
    exact ⟨a, fun r g' e => b r g' e ▸ ih r ((h2 r).mono (by omega)) (ha r)⟩
  | sample p k ih => exact fun b m => ih b (hc.of_sample b) (ha b m)

/-- Any program whose queries are all passed through `h`, when each `h q` keeps the ghost state. -/
theorem still {Q₀ : Type} {R₀ : Q₀ → Type} {h : ∀ q, Comp Q R (R₀ q)} {g}
    (hh : ∀ q, Tr pre step (fun _ g' => g' = g) (h q) g) (c : Comp Q₀ R₀ α) :
    Tr pre step (fun _ g' => g' = g) (c.subst h) g := by
  induction c with
  | pure a => rfl
  | query q k ih => exact (hh q).bind fun r _ e => e ▸ ih r
  | sample p k ih => exact fun b _ => ih b

theorem always {P : α → Prop} {c : Comp Q R α} {g} (ht : ∀ q r g, ∃ g', step q r g g')
    (h : Tr pre step (fun a _ => P a) c g) : Always P c := by
  induction c generalizing g with
  | pure a => exact h
  | query q k ih => exact fun r => let ⟨g', e⟩ := ht q r g; ih r (h.2 r g' e)
  | sample p k ih => exact fun b m => ih b (h b m)

end Tr
end Sylvanite.Witness
