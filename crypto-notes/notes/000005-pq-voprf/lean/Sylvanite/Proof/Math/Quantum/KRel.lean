import Sylvanite.Proof.Math.Quantum.ThinLazy
/-! Two Kraus programs on different registers that agree along a map of vectors. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {B B' : Type} [Fintype B] [Fintype B'] {α α' β β' : Type} (e : Vec B → Vec B')

/-- Related results with equal values give equal expectations. -/
def KRel (r : α → α' → Prop) (m : KProg B α) (m' : KProg B' α') : Prop :=
  ∀ F F', (∀ a a' φ, r a a' → F a φ = F' a' (e φ)) → ∀ ψ, wp m F ψ = wp m' F' (e ψ)

namespace KRel
variable {e} {r : α → α' → Prop} {r' : β → β' → Prop} {m : KProg B α} {m' : KProg B' α'}

theorem pure {a a'} (h : r a a') : KRel e r (Pure.pure a) (Pure.pure a') := fun _ _ hF ψ => hF _ _ ψ h

theorem bind {k : α → KProg B β} {k' : α' → KProg B' β'} (h : KRel e r m m')
    (hk : ∀ a a', r a a' → KRel e r' (k a) (k' a')) : KRel e r' (m >>= k) (m' >>= k') :=
  fun F F' hF ψ => by
    rw [wp_bind, wp_bind]
    exact h _ _ (fun a a' φ h => hk a a' h F F' hF φ) ψ

theorem map {f : α → β} {f' : α' → β'} (h : KRel e r m m') (hf : ∀ a a', r a a' → r' (f a) (f' a')) :
    KRel e r' (f <$> m) (f' <$> m') := fun F F' hF ψ => by
  rw [wp_map, wp_map]
  exact h _ _ (fun a a' φ h => hF _ _ φ (hf a a' h)) ψ

theorem congr {n : KProg B α} {n' : KProg B' α'} (h : KRel e r m m')
    (h₁ : ∀ F ψ, wp n F ψ = wp m F ψ) (h₂ : ∀ F ψ, wp n' F ψ = wp m' F ψ) : KRel e r n n' :=
  fun F F' hF ψ => by rw [h₁, h₂]; exact h F F' hF ψ

theorem sample {γ : Type} (p : PMF γ) {k : γ → KProg B α} {k' : γ → KProg B' α'}
    (h : ∀ c, KRel e r (k c) (k' c)) : KRel e r (.sample p k) (.sample p k') :=
  fun F F' hF ψ => tsum_congr fun c => congrArg _ (h c F F' hF ψ)

theorem coin (p : PMF α) : KRel e Eq (Comp.coin p : KProg B α) (Comp.coin p) :=
  sample p fun _ => pure rfl

theorem measure [Fintype α] {K : α → Lin B} {K' : α → Lin B'} (h : ∀ a ψ, e (K a ψ) = K' a (e ψ)) :
    KRel e Eq (Quantum.measure K) (Quantum.measure K') := fun F F' hF ψ => by
  rw [wp_measure, wp_measure]
  exact Finset.sum_congr rfl fun a _ => by rw [← h]; exact hF _ _ _ rfl

variable {X σ σ' : Type} {RX : X → Type} {h : ∀ x, σ → KProg B (RX x × σ)}
  {h' : ∀ x, σ' → KProg B' (RX x × σ')} {I : σ → σ' → Prop}

theorem sim (step : ∀ x s s', I s s' → KRel e (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (h x s) (h' x s'))
    (c : Comp X RX α) {s s'} (hs : I s s') :
    KRel e (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (c.sim h s) (c.sim h' s') := by
  induction c generalizing s s' with
  | pure a => exact pure ⟨rfl, hs⟩
  | sample p k ih => exact sample p fun b => ih b hs
  | query x k ih =>
    refine bind (step x s s' hs) ?_
    rintro ⟨a, t⟩ ⟨_, t'⟩ ⟨rfl, ht⟩
    exact ih a ht
end KRel
end Sylvanite.Quantum
