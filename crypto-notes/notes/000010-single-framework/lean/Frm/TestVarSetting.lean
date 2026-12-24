import Frm.ArrMain
/-! Tests of the condition on keys of MACs in the setting of a configuration. -/
namespace Frm.Test.Setting
open Skel Skel.Dist Frm.Arr

/-- N parties with values in a vector space. -/
abbrev space (N : Nat) : Arr := ⟨⟨false, false, false, true, false, false⟩, .echo, .macs 1 1, N, 1, 0, 0, 0, 1, false⟩

/-- A ring with zero divisors has no setting. A fixed key has a guessing bound of 1 or more, no bound is negative, and with no parties
the bound 0 is met. -/
theorem mac_keys : (Env (space 0) (Fin 4) (Fin 4) (Fin 4) → False) ∧
    (∀ (E : Env (space 1) Rat Rat Rat) lam, E.keys lam = .pure (fun _ _ _ => 0) → 1 ≤ E.eps lam) ∧
    (∀ (E : Env (space 0) Rat Rat Rat) lam, E.eps lam ≠ -1) ∧ ∃ E : Env (space 0) Rat Rat Rat, ∀ lam, E.eps lam = 0 := by
  refine ⟨fun E => absurd ((E.mac rfl).1 2 2 rfl) (by decide), fun E lam h => ?_, fun E lam h => ?_,
    ⟨⟨nofun, nofun, nofun, nofun, fun _ => .zero, fun _ => 0, .zero, .zero, fun _ => ⟨fun a d h => ?_, fun _ => ⟨nofun, Rat.le_refl⟩⟩, nofun⟩,
      fun _ => rfl⟩⟩
  · simpa [h, Pr, ind] using ((E.mac rfl).2 lam).1 0 0 fun _ => 0
  · exact absurd (h ▸ ((E.mac rfl).2 lam).2) (by decide +kernel)
  · exact Rat.mul_eq_zero.1 h

end Frm.Test.Setting
