import NistP.Spec.PrimeCheck
import NistP.Spec.ExecJac
import NistP.Spec.Count

/-!
# Soundness of the primality checker

The usual proof bounds the number of points modulo a prime factor `l ≤ √N` by Hasse's theorem and
asks for `q > (N^(1/4) + 1)^2`. The trivial bound `2 l + 1` is enough if `q > 2 √N + 1`, which
certificates with small cofactors satisfy with a wide margin. Théry and Hanrot (TPHOLs 2007)
check certificates in Coq with the same bound.
-/
namespace NistP

theorem noDivisorUpTo_sound {n : ℕ} : ∀ {i : ℕ}, noDivisorUpTo n i = true →
    ∀ d, 2 ≤ d → d ≤ i + 1 → ¬d ∣ n
  | 0, _, d, h1, h2 => by omega
  | i + 1, h, d, h1, h2 => by
    simp only [noDivisorUpTo, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.lt_or_ge d (i + 2) with h3 | h3
    · exact noDivisorUpTo_sound h.2 d h1 (by omega)
    · obtain rfl : d = i + 2 := by omega
      intro e
      rw [Nat.mod_eq_zero_of_dvd e] at h
      simp at h

theorem trialPrime_sound {n r : ℕ} (h : trialPrime n r = true) : n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine Nat.prime_def_le_sqrt.2 ⟨by omega, fun d hd hs => noDivisorUpTo_sound h3 d hd ?_⟩
  have := Nat.sqrt_lt.2 h2
  omega

/-- If `isOrder` accepts then, in any field in which `N` is zero, `(x, y)` is a point on the curve
with coefficient `a` through it, and `q` kills it. -/
theorem isOrder_sound {F : Type*} [Field F] [DecidableEq F] {N a x y q : ℕ} (hN : (N : F) = 0)
    {a' b : F} (ha : (a : F) = a') (hb : (y : F) ^ 2 = (x : F) ^ 3 + a' * x + b)
    (h : isOrder N a x y q = true) :
    ∃ hP : (short a' b).Nonsingular (x : F) (y : F), q • (.some _ _ hP : Pt a' b) = 0 := by
  simp only [isOrder, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨hy, hg⟩, hm⟩ := h
  have h2 := cast_ne_zero_of_gcd hN hg
  have hP := nonsingular_of_two_mul_ne_zero hb (by exact_mod_cast h2)
  refine ⟨hP, ?_⟩
  have hA : IsAff (.some _ _ hP : Pt a' b) (x : F) (y : F) := ⟨hP, rfl⟩
  have h1 := isMul_sound hN ha hA hm
  rw [Nat.cast_sub hy.le, hN, zero_sub] at h1
  have hq : q = q - 1 + 1 := by
    simp only [isMul, Bool.and_eq_true, Nat.blt_eq] at hm
    omega
  rw [hq, succ_nsmul, h1.point_eq hA.neg, neg_add_cancel]

theorem ecppStep_sound {N a x y q : ℕ} (h : ecppStep N a x y q = true) (hq : q.Prime) :
    N.Prime := by
  simp only [ecppStep, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h1, h4⟩, ho⟩ := h
  by_contra hN
  have := Fact.mk (Nat.minFac_prime h1.ne')
  have hsq := Nat.minFac_sq_le_self (by omega) hN
  have h0 : (N : ZMod N.minFac) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.minFac_dvd N)
  obtain ⟨hP, hz⟩ := isOrder_sound h0 rfl
    (b := (y : ZMod N.minFac) ^ 2 - (x : ZMod N.minFac) ^ 3 - a * x) (by ring) ho
  have hd := prime_dvd_card hq (WeierstrassCurve.Affine.Point.some_ne_zero hP) hz
  have hle := (Nat.le_of_dvd Nat.card_pos hd).trans card_le
  rw [ZMod.card] at hle
  have : (q - 1) * (q - 1) ≤ (2 * N.minFac) * (2 * N.minFac) :=
    Nat.mul_self_le_mul_self (by omega)
  nlinarith

/-- STATUS: A number whose certificate the checker `ecpp` accepts is prime. -/
theorem ecpp_sound {r : ℕ} : ∀ {l : List (ℕ × ℕ × ℕ × ℕ)} {N : ℕ}, ecpp r N l = true → N.Prime
  | [], _, h => trialPrime_sound h
  | (_, _, _, _) :: _, _, h => by
    simp only [ecpp, Bool.and_eq_true] at h
    exact ecppStep_sound h.1 (ecpp_sound h.2)

end NistP
