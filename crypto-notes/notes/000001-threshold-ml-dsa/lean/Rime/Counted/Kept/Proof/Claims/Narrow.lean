import Quantum.Proof.BaseServe
import Rime.Counted.Kept.Claim
import Rime.Counted.Proof.Library.More
open Cost
noncomputable section
namespace Rime.Counted.Kept
open Classical Finset Common Cost.Val Rime Rime.Counted
open Cost.Data (code)
variable {x : Caps} {D : Val → PMF ℤ} {y : Prices} {A : Adversary x}
section
variable {i T : ℕ} {c : ℕ → ℕ} {M : Reduction} {I' Q' α' : Type} {R' : Q' → Type} [Data I'] [Data Q'] [∀ z, Data (R' z)] [Data α']
  [Nonempty α'] {below : Q' → Bool}
theorem kind_lt : ∀ z : Call x, kind x z < 2
  | .inl (.inl _) => Nat.zero_lt_two | .inl (.inr _) | .inr _ => Nat.one_lt_two
theorem Fast.narrow (h : Fast x D y i c T A M I' R' α' below) : Counted.Fast x D y i c Sum.isLeft T A M I' R' α' below := by
  obtain ⟨φ, Φ, C, h0, hT, hk⟩ := h
  exact ⟨φ, Φ, le_of_add_le_left h0,
    hT.more (fun v hv => ⟨hv.1, hv.2.1, fun z _ a ha g => (hv.2.2 _ (kind_lt z) a ha g).1⟩) le_rfl le_rfl, hk⟩
end
variable {c : Row → ℕ → ℕ → ℕ}
theorem AllFast.narrow {T} {F : Family x Reduction} (h : AllFast x D y c T A F) : Counted.AllFast x D y c Sum.isLeft T A F :=
  ⟨fun use j => (h.1 use j).narrow, fun r hr => let g := h.2 r hr
    ⟨fun j hj m hm => (g.1 j hj m hm).narrow, fun j => (g.2.1 j).narrow, g.2.2.1.narrow, g.2.2.2.narrow⟩⟩
end Rime.Counted.Kept
