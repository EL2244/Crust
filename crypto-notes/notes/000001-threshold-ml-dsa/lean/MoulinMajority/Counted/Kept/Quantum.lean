import MoulinMajority.Counted.Kept.Combined
import MoulinMajority.Counted.Proof.Quantum
/-! # The quantum row covers these reductions, with their chains -/
open Cost Cost.Circuit MoulinMajority.Counted.Combined MoulinMajority.Counted.Forgery MoulinMajority.Counted.Kept.Base
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept
open Classical Shared.Games Shared.GamesMoulin Common Quantum Cost.Val Moulin.Proof MoulinMajority
open Cost.Data (code)

variable {I' Q' α' : Type} {R' : Q' → Type} [Data I'] [Data Q'] [∀ z, Data (R' z)] [Data α'] [Nonempty α'] {E : Library}
  {M : Reduction} {c : ℕ → ℕ} {G : Setup} {α : Type} [Data α] {x : Caps} {below : Bool}
theorem covered {y} {A : Attacker _ (Forgery.Call G) _ α} (h : Forgery.Fast x y E c A.shadow M I' R' α' below)
    (l : Linked x y E c A.shadow M I' R' α' below) : ∃ (φ : Shape) (Φ : Val → ℕ) (C : ℕ → Chain),
    M.size + 16 * φ.text + text C ≤ c 0 ∧ Covered I' α' R' E M Forgery.Call.isOra A (fun _ => below) (c 3) (2 ^ 14)
      (2 ^ 20 + 2 ^ 16 * G.n) (Forgery.spent x y c G) fun s => Forgery.Kept (G := G) x E c R' M φ Φ s ∧ Links (G := G) x E c R' below code C M φ s ∧
      ∀ j < 5, ∀ a ≥ (room x c).size, ∀ g u v w, Wired (lends below) a g M φ (site j u v w)
        (fun d => units c a g j (u + v + w) (perms j d)) s :=
  let ⟨_, _, _, _, hk⟩ := h; let ⟨φ, Φ, C, h0, hT⟩ := l; ⟨φ, Φ, C, h0, Base.covered hk hT⟩
theorem Combined.covered {y} {A : Attacker _ (Combined.Call G) Reply _} (h : Combined.Fast x y E c A.shadow M I' R' α' below)
    (l : Linked x y E c A.shadow M I' R' α' below) : ∃ (φ : Shape) (Φ : Val → ℕ) (C : ℕ → Chain),
    M.size + 16 * φ.text + text C ≤ c 0 ∧ Covered I' α' R' E M Combined.Call.isOra A (fun _ => below) (c 3) (2 ^ 14)
      (2 ^ 20 + 2 ^ 16 * G.n) (Combined.spent x y c G) fun s => Combined.Kept (G := G) x E c R' M φ Φ s ∧
      Links x E c R' below (fun z => code (.inl z : Combined.Call G)) C M φ s ∧
      ∀ j < 5, ∀ a ≥ (room x c).size, ∀ g u v w, Wired (lends below) a g M φ (.node (.known (num 0)) (site j u v w))
        (fun d => units c a g j (u + v + w) (perms j d)) s :=
  let ⟨_, _, _, _, hk⟩ := h; let ⟨φ, Φ, C, h0, hT⟩ := l; ⟨φ, Φ, C, h0, Base.covered hk hT⟩
end MoulinMajority.Counted.Kept
