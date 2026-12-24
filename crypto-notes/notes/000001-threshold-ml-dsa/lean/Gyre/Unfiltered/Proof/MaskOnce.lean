import Gyre.Unfiltered.Proof.Base3
open Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Mask
open Classical Finset
open scoped ENNReal

variable {Q α β γ ι : Type} {R : Q → Type}

theorem bind_congr_leaf {p : Prog Q R α} {f g : α → Prog Q R β} (h : ∀ a, Leaf p a → f a = g a) :
    p >>= f = p >>= g := by
  induction p with
  | ret a => exact h a (.ret a)
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i fun a ha => h a (.coin i ha))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r fun a ha => h a (.ask r ha))

def Balance (p₁ p₂ p₃ p₄ : P Bool) : Prop := ∀ T, prob p₁ T + prob p₂ T = prob p₃ T + prob p₄ T

theorem Balance.bind {q : P α} {f₁ f₂ f₃ f₄ : α → P Bool}
    (h : ∀ a, Leaf q a → Balance (f₁ a) (f₂ a) (f₃ a) (f₄ a)) :
    Balance (q >>= f₁) (q >>= f₂) (q >>= f₃) (q >>= f₄) := by
  intro T
  simp only [prob_bind]
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine tsum_congr fun r => ?_
  by_cases hr : r ∈ (run q T).support
  · rw [← mul_add, ← mul_add, h r.1 (leaf_of_run hr) r.2]
  · have : run q T r = 0 := by simpa using hr
    simp [this]

theorem Balance.eqv {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : P Bool} (h : Balance q₁ q₂ q₃ q₄) (h₁ : Eqv p₁ q₁) (h₂ : Eqv p₂ q₂)
    (h₃ : Eqv p₃ q₃) (h₄ : Eqv p₄ q₄) : Balance p₁ p₂ p₃ p₄ := fun T => by
  rw [h₁.prob, h₂.prob, h₃.prob, h₄.prob]; exact h T

inductive Once (ok : ι → Prop) (keep : ι → γ → Prop) : ((ι → P γ) → P Bool) → Prop
  | never (w : P Bool) : Once ok keep fun _ => w
  | here (i : ι) (K : γ → P Bool) : ok i → Once ok keep fun G => G i >>= K
  | bind {δ : Type} (q : P δ) (Φ : δ → (ι → P γ) → P Bool) : (∀ a, Leaf q a → Once ok keep (Φ a)) →
      Once ok keep fun G => q >>= fun a => Φ a G
  | congr (Φ Ψ : (ι → P γ) → P Bool) : Once ok keep Φ →
      (∀ G, (∀ i c, Leaf (G i) c → keep i c) → Ψ G = Φ G) → Once ok keep Ψ

variable {ok : ι → Prop} {keep : ι → γ → Prop} {Φ : (ι → P γ) → P Bool}

theorem Once.move (h : Once ok keep Φ) (D : P β) (G : β → ι → P γ) (hG : ∀ b i c, Leaf (G b i) c → keep i c) :
    Eqv (D >>= fun b => Φ (G b)) (Φ fun i => D >>= fun b => G b i) := by
  induction h with
  | never w => exact Eqv.drop D w
  | here i K _ => exact Eqv.of_eq (bind_assoc _ _ _).symm
  | bind q Φ _ ih => exact (Eqv.comm D q fun b a => Φ a (G b)).trans (Eqv.bind_right ih)
  | congr Φ Ψ _ e ih =>
    rw [e _ fun i c hc => by obtain ⟨b, -, hb⟩ := leaf_bind.1 hc; exact hG b i c hb]
    simpa only [fun b => e (G b) (hG b)] using ih

theorem Once.eqv (h : Once ok keep Φ) {G G' : ι → P γ} (hG : ∀ i c, Leaf (G i) c → keep i c)
    (hG' : ∀ i c, Leaf (G' i) c → keep i c) (e : ∀ i, ok i → Eqv (G i) (G' i)) : Eqv (Φ G) (Φ G') := by
  induction h with
  | never w => exact Eqv.refl w
  | here i K hi => exact (e i hi).bind_left K
  | bind q Φ _ ih => exact Eqv.bind_right ih
  | congr Φ Ψ _ e ih => rw [e _ hG, e _ hG']; exact ih

theorem Once.balance (h : Once ok keep Φ) {G₁ G₂ G₃ G₄ : ι → P γ} (h₁ : ∀ i c, Leaf (G₁ i) c → keep i c)
    (h₂ : ∀ i c, Leaf (G₂ i) c → keep i c) (h₃ : ∀ i c, Leaf (G₃ i) c → keep i c)
    (h₄ : ∀ i c, Leaf (G₄ i) c → keep i c)
    (e : ∀ i, ok i → ∀ K : γ → P Bool, Balance (G₁ i >>= K) (G₂ i >>= K) (G₃ i >>= K) (G₄ i >>= K)) :
    Balance (Φ G₁) (Φ G₂) (Φ G₃) (Φ G₄) := by
  induction h with
  | never w => exact fun _ => rfl
  | here i K hi => exact e i hi K
  | bind q Φ _ ih => exact Balance.bind ih
  | congr Φ Ψ _ e ih => rw [e _ h₁, e _ h₂, e _ h₃, e _ h₄]; exact ih

end Gyre.Unfiltered.Mask
