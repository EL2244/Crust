import Flurry.Statement.Quantum
/-! # The count of table entries binds -/
noncomputable section
open Common
namespace Flurry.Wit
open Setup
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {σ Y : Type} {U : Y → Type}

/-- If a routine answers alike from tables that agree at the called point, as `Solves` asks, then a state answers otherwise than a
state with empty tables at no more points of `H` than its tables have entries. -/
theorem countBinds {data : σ → Tables G} {ans : Tables G → (x : Move G I K) → Prog Y U x.Reply}
    (h : ∀ x s s', x.isHash → Tables.Same x (data s) (data s') → ans (data s) x = ans (data s') x) {s₀ : σ}
    (e : (data s₀).size = 0) (s : σ) :
    {y | ans (data s) (.core (.h y)) ≠ ans (data s₀) (.core (.h y))}.encard ≤ (data s).size := by
  have z : {y | (data s₀).2 y ≠ none} = ∅ := Set.encard_eq_zero.1 (le_antisymm (e ▸ le_max_right ..) zero_le)
  refine le_trans (Set.encard_le_encard ?_) (le_max_right _ {y | (data s).2 y ≠ none}.encard)
  exact fun y hy n => hy (h (.core (.h y)) s s₀ rfl (n.trans (not_not.1 (Set.eq_empty_iff_forall_notMem.1 z y)).symm))
end Flurry.Wit
