import Sylvanite.Spec.Lemmas.Math.PkCert.SlotsMore
/-!
Defines `IsBits`: a ring element is ∑ 2^t b_t with idempotent b_t. Naturals and integers in [0, 2^n) satisfy it;
`tabSum` commutes with the cast from ℤ when 0 < h.
-/
namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
variable {N h : ℕ} [NeZero N]
/-- `v = ∑ 2^t b_t` for some `n` values with `b_t² = b_t`. -/
def IsBits {A : Type} [CommRing A] (n : ℕ) (v : A) : Prop :=
  ∃ b : ℕ → A, (∀ t < n, b t * b t = b t) ∧ v = ∑ t ∈ range n, 2 ^ t * b t

theorem isBits_nat {A : Type} [CommRing A] {n b : ℕ} (hb : b < 2 ^ n) : IsBits n (b : A) := by
  induction n generalizing b with
  | zero => exact ⟨0, by simp, by simp at hb; simp [hb]⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih (b := b % 2 ^ n) (Nat.mod_lt _ (by positivity))
    have h2 : b / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    refine ⟨Function.update c n ((b / 2 ^ n : ℕ) : A), fun t ht => ?_, ?_⟩
    · by_cases htn : t = n
      · subst htn; rw [Function.update_self]
        generalize b / 2 ^ t = u at h2
        interval_cases u <;> simp
      · rw [Function.update_of_ne htn]; exact hc t (by omega)
    · rw [sum_range_succ, Function.update_self, sum_congr rfl fun t ht => by
        rw [Function.update_of_ne (mem_range.1 ht).ne], ← e]
      exact_mod_cast congrArg (Nat.cast : ℕ → A) (Nat.mod_add_div b (2 ^ n)).symm

namespace Grp
variable {n κ : ℕ} {T : ℕ → ℤ}
theorem isBits_int {A : Type} [CommRing A] {n : ℕ} {v : ℤ} (h : 0 ≤ v ∧ v < 2 ^ n) :
    IsBits n (v : A) := by
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
  exact_mod_cast isBits_nat (A := A) (by exact_mod_cast h.2 : b < 2 ^ n)

omit [NeZero N] in
theorem tabSum_cast {A : Type} [CommRing A] {g : ℕ → A} {g' : ℕ → ℤ} (hh : 0 < h)
    (hg : ∀ j < h, g j = g' j) (k : ℕ) : tabSum N h κ T g k = (tabSum N h κ T g' k : ℤ) := by
  simp only [tabSum]
  push_cast
  rw [hg 0 hh]
  congr 1
  exact sum_congr rfl fun j hj => by rw [hg j (mem_Ico.1 hj).2]

end Grp
end Sylvanite.Math.PkCert
