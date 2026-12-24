import NistP.Inversion.CountBack
import NistP.Inversion.TreeSound

/-!
# The search of `Tree.lean` for the standard inputs
-/
namespace NistP.Inversion

/-- STATUS: if `checkBits` is true for all `N > 0` parts, then for odd `f ≤ 2^b` and `0 ≤ g ≤ f (1 + 2^-16)` we have `|f| < q` or
`g = 0` after `n` steps. -/
theorem Tree.input_sound {T : Tree.Tune} {r : Rule} {b n q e N : Nat} (hN : 0 < N)
    (h : ∀ i < N, Tree.checkBits T r b n q e N i = true) {f g : Int} (hi : Input b f g) :
    |(run r (start f g) n).f| < q ∨ (run r (start f g) n).g = 0 := by
  refine Tree.check_misses (S := .bits b) (Nat.succ_pos _) hN h hi.odd ?_
  simp only [Tree.Start.has, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hi.f_nonneg, ?_⟩, ?_⟩, hi.g_le⟩
  · show f ≤ ((2 ^ b : Nat) : Int)
    exact_mod_cast hi.f_le
  · show 0 * f ≤ 65536 * g
    have := hi.g_nonneg; omega

end NistP.Inversion
