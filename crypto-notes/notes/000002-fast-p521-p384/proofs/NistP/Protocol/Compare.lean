import NistP.Protocol.Points
import NistP.Protocol.EcdsaExec

/-!
# Comparing `r` with `X / Z^2` without an inversion

ECDSA verification asks whether `x mod n = r` for the x-coordinate `x = X / Z^2` of a point in Jacobian
coordinates. Since `n < p < 2n`, `x` is `r` or `r + n`, so two multiplications replace the inversion.
The device is well known; see the verification of libsecp256k1 (Bouncy Castle credits it to Maxwell).
-/
namespace NistP.Curve
variable {C : Curve}

/-- STATUS: For `x < p` and `r < n`, `x mod n = r` exactly if `x = r` or `x = r + n`. -/
theorem mod_n_eq_iff {x r : ℕ} (hx : x < C.p) (hr : r < C.n) :
    x % C.n = r ↔ x = r ∨ x = r + C.n := by
  have h2 := C.p_lt_two_n
  constructor
  · intro h
    by_cases hn : x < C.n
    · left; rw [← h, Nat.mod_eq_of_lt hn]
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro (h | h)
    · rw [h, Nat.mod_eq_of_lt hr]
    · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private theorem cand_iff {x X Z : C.F} (hZ : Z ≠ 0) (hX : X = x * Z ^ 2) {t : ℕ} (ht : t < C.p) :
    (t : C.F) * Z ^ 2 = X ↔ x.val = t := by
  rw [hX, mul_left_inj' (pow_ne_zero 2 hZ)]
  constructor
  · intro h; rw [← h, ZMod.val_cast_of_lt ht]
  · intro h; rw [← h, ZMod.natCast_zmod_val]

/-- STATUS: If `x = X / Z^2` with `Z ≠ 0` and `r < n`, then `x mod n = r` exactly if `r Z^2 = X`, or
`r + n < p` and `(r + n) Z^2 = X`. -/
theorem x_mod_n_iff {x X Z : C.F} (hZ : Z ≠ 0) (hX : X = x * Z ^ 2) {r : ℕ} (hr : r < C.n) :
    x.val % C.n = r ↔
      (r : C.F) * Z ^ 2 = X ∨ (r + C.n < C.p ∧ ((r + C.n : ℕ) : C.F) * Z ^ 2 = X) := by
  rw [mod_n_eq_iff (ZMod.val_lt x) hr, cand_iff hZ hX (hr.trans C.n_lt_p)]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => (cand_iff hZ hX h.1).1 h.2⟩
  have hl : r + C.n < C.p := h ▸ ZMod.val_lt x
  exact ⟨hl, (cand_iff hZ hX hl).2 h⟩

private theorem mod_eq_iff (t X Z : ℕ) :
    t * (Z * Z) % C.p = X % C.p ↔ (t : C.F) * (Z : C.F) ^ 2 = X := by
  rw [← ZMod.natCast_eq_natCast_iff']; push_cast; rw [sq]

/-- STATUS: The executable test `xMatches r X Z` decides `x mod n = r` for `x = X / Z^2`,
`Z ≠ 0`. -/
theorem xMatches_iff {x : C.F} {X Z r : ℕ} (hZ : (Z : C.F) ≠ 0) (hX : (X : C.F) = x * (Z : C.F) ^ 2)
    (hr : r < C.n) : Exec.xMatches C.toParams r X Z = true ↔ x.val % C.n = r := by
  have hZ' : Z % C.p ≠ 0 := fun h => hZ ((ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero h))
  rw [x_mod_n_iff hZ hX hr, ← mod_eq_iff, ← mod_eq_iff]
  simp [Exec.xMatches, hZ']

/-- STATUS: The test refuses `Z = 0`, the point at infinity. -/
theorem xMatches_zero {X Z r : ℕ} (hZ : (Z : C.F) = 0) : Exec.xMatches C.toParams r X Z = false := by
  have hZ' : Z % C.p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 hZ)
  simp [Exec.xMatches, hZ']

/-- The condition `r + n < p` is needed: without it `x = 1` would pass for `r = p - n + 1`. -/
example : let c := params384; let r := c.p - c.n + 1
    r < c.n ∧ (r + c.n) * (1 * 1) % c.p = 1 % c.p ∧ 1 % c.n ≠ r ∧ Exec.xMatches c r 1 1 = false := by
  decide +kernel

/-- The second candidate is needed: `x = n + 5` has `x mod n = 5`. -/
example : Exec.xMatches params521 5 ((params521.n + 5) * 9) 3 = true := by decide +kernel

end NistP.Curve
