import Refine.Mldsa.Proof.Listed
import Refine.Mldsa.Witness
/-! # Keys from key generation that pass the test on listed keys -/
namespace Refine.Mldsa.Witness
open Fips204 Fips204.Witness Fips204.Twin
set_option maxRecDepth 100000

/-- The key of this seed passes, as a check for the kernel. -/
noncomputable def fills (p : Params) (seed : Bytes) : Bool := now zetasN fun Z => keyT p Z seed fun _ pk _ =>
  decide (pk.length = p.pkLen ∧ ((List.range p.k).map fun r => endsOf (Pack.number (part pk (32 + 320 * r) 320))).sum ≤ 96)
theorem fills_spec {p seed pk sk} (hp : Stock p) (h : fills p seed = true) (e : keyGen p real used seed = some (pk, sk)) : Filled p pk := by
  rw [fills, now_eq] at h
  obtain ⟨_, pk', sk', e', -, h⟩ := key_spec hp h
  cases e.symm.trans (keyGenInternal_keeps _ _ _ (by unfold Bound.Le; decide) _ e')
  exact (filled_iff ..).2 (of_decide_eq_true h)
/-- NIST's published keys pass. -/
theorem published_fill (set : mldsa.params.Set) : fills (par set) (keyCase set).seed = true := by cases set <;> decide +kernel

end Refine.Mldsa.Witness
