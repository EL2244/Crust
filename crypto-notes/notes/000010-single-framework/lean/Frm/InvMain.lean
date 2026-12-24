import Frm.InvInst
namespace Frm.Inv
open Skel Skel.Dist Comp Lean.Grind Classical
variable {Pt K G In HX HY : Type} [Field K] [Mod K G] (P : Pol Pt) (n : Nat) (uY : List HY) (u : List K)

theorem zero_err {H B A C A' C' : Type} {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (h : Realizes (n * 0) R S I) :
    Realizes 0 R S I := Le.mono h (le_of_eq' (Rat.mul_zero _))

/-- If conv (k g) takes each value on at most t nonces, s = 0 has probability at most t / |nonces| for x ≠ 0. -/
theorem rare_zero (g : G) (conv : G → K) {t : Nat} (ht : ∀ c, ((nz u).filter fun k => decide (conv (k •• g) = c)).length ≤ t)
    {x : K} (hx : x ≠ 0) (h : K) :
    (unif (nz u)).Pr (fun k => decide (sig g conv x k h = 0)) ≤ ((nz u).length : Rat)⁻¹ * t := by
  unfold Pr; rw [E_unif]
  refine Rat.mul_le_mul_of_nonneg_left ?_ (inv_nonneg' (by exact_mod_cast Nat.zero_le _))
  have a : ∀ (l : List K) (p : K → Bool), lsum l (fun k => ind (p k)) = ((l.filter p).length : Rat) := fun l p => by
    induction l with
    | nil => rfl
    | cons y l ih => cases c : p y <;> simp [List.filter_cons, c, ih, Rat.natCast_add, Rat.add_comm]
  refine Rat.le_trans (lsum_le (g := fun k => ind (decide (conv (k •• g) = -h * x⁻¹))) fun k hk => ?_) ?_
  · have k0 : k ≠ 0 := by simpa [nz] using (List.mem_filter.1 hk).2
    by_cases c : sig g conv x k h = 0
    · have : conv (k •• g) = -h * x⁻¹ := by unfold sig at c; generalize conv (k •• g) = r at *; grind
      simp [this, ind_le_one]
    · simp [c, ind_nonneg]
  · rw [a]; exact_mod_cast ht _

section
variable (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)
/-- **ECDSA, nonce point opened after the message**: the plain signer with output (r, s). If conv (k g) takes each value on at
most t nonces, the error is t / (number of nonces) for each slot, the probability of s = 0. -/
theorem ecdsa_late {t : Nat} (ht : ∀ c, ((nz u).filter fun k => decide (conv (k •• g) = c)).length ≤ t) :
    Realizes (n * (((nz u).length : Rat)⁻¹ * t)) (ideal (ecdsaLate u g conv pt hs).prg P z4 uY ((ecdsaLate u g conv pt hs).src n))
      ((simA P n).comp ((ecdsa u g conv pt hs).simB n)) (((ecdsa u g conv pt hs).alg (Pt := Pt)).res P true uY) :=
  ideal_plain _ P n uY (Rat.mul_nonneg (inv_nonneg' (by exact_mod_cast Nat.zero_le _)) (by exact_mod_cast Nat.zero_le _))
    (ecdsa_hides u g conv pt hs fun _ hx h => rare_zero u g conv ht hx (hs h))
end

end Frm.Inv
