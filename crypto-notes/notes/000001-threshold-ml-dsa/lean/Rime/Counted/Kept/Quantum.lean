import Cost.Proof.Table
import Rime.Counted.Covered
import Rime.Counted.Kept.Claim
open Cost.Circuit Rime.Counted Rime.Counted.Kept
noncomputable section
namespace Cost.Superposed
open Classical Shared.Games Shared.GamesRime Common Quantum Cost.Val
open Cost.Data (code)
variable {I' Q' α' : Type} {R' : Q' → Type} [Data I'] [Data Q'] [∀ z, Data (R' z)] [Data α'] [Nonempty α'] {M : Reduction} {c : ℕ → ℕ}
  {D : Val → PMF ℤ} {x : Caps} {y : Prices} {i T : ℕ} {below : Q' → Bool}
/-- The quantum row keeps all that Fast says of each state, the chains among it. -/
theorem _root_.Rime.Counted.Kept.quantum {A : Attacker _ (Call x) _ _} (h : Kept.Fast x D y i c T A.shadow M I' R' α' below) : let E := library x D y i
    ∃ (φ : Shape) (Φ : Val → ℕ) (C : ℕ → Chain),
      M.size + 16 * φ.text + ∑ j ∈ Finset.range 2, ((C j).step.size + (C j).fin.size) ≤ c 0 ∧
      Covered I' α' R' E M Sum.isLeft A below (c 3) (2 ^ 23) (2 ^ 18) T fun s =>
        M.Quick (Rime.Shake.Replies x.ρ x.W Bytes x.L) R' E Sum.isLeft (2 ^ 23) (c 1)
          (fun z => steps y c (kind x z) (code z).size) s ∧ Copies x D y i c Sum.isLeft M R' φ Φ s ∧
        ∀ j < 2, ∀ a ≥ (room x c).size, ∀ g,
          (∀ w, Wired (lends x i) a g M φ (site j w) (fun d => units c a g j w (perms x j d)) s) ∧
          Chained x i j (C j) E (Kept.Truly E R' (2 ^ 23)) M.ans φ a g (c (223 + 70 * j)) (takes j c g) (ends j c a g) s :=
  let ⟨φ, Φ, C, h0, hT, hk⟩ := h; ⟨φ, Φ, C, h0, covered_of_costs hk hT⟩
end Cost.Superposed
