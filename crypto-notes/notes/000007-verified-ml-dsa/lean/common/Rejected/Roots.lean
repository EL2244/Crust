import Rejected.Basic
open Finset Real
namespace Rejected
noncomputable section
open Classical

namespace Roots
theorem zeta_pow (e : ℕ) : zeta ^ e = ((1753 ^ e : ℕ) : Zq) := by
  unfold zeta; push_cast; rfl

theorem pow_mod_ne : ∀ e < 512, 0 < e → 1753 ^ e % 8380417 ≠ 1 % 8380417 := by decide +kernel
end Roots

theorem zeta_pow_256 : zeta ^ 256 = -1 := by
  have h : ((1753 ^ 256 + 1 : ℕ) : Zq) = ((0 : ℕ) : Zq) := by
    rw [ZMod.natCast_eq_natCast_iff', q_val]; decide +kernel
  rw [Roots.zeta_pow]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem zeta_pow_ne_one {e : ℕ} (h0 : 0 < e) (h : e < 512) : zeta ^ e ≠ 1 := by
  intro he
  rw [Roots.zeta_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', q_val] at he
  exact Roots.pow_mod_ne e h h0 he

theorem root_pow_256 (s : Fin 256) : root s ^ 256 = -1 := by
  unfold root
  rw [← pow_mul, mul_comm, pow_mul, zeta_pow_256, pow_succ, pow_mul]; simp

theorem Roots.zeta_ne_zero : zeta ≠ 0 := by
  intro h
  have := zeta_pow_256
  rw [h, zero_pow (by norm_num)] at this
  exact one_ne_zero (neg_eq_zero.1 this.symm)

theorem root_ne_zero (s : Fin 256) : root s ≠ 0 := pow_ne_zero _ Roots.zeta_ne_zero

theorem Roots.zeta_pow_inj {a b : ℕ} (ha : a < 512) (hb : b < 512) (h : zeta ^ a = zeta ^ b) : a = b := by
  have key : ∀ {a b : ℕ}, b < 512 → a < b → zeta ^ a ≠ zeta ^ b := by
    intro a b hb hab h
    apply zeta_pow_ne_one (e := b - a) (by omega) (by omega)
    have h2 : zeta ^ a * zeta ^ (b - a) = zeta ^ a * 1 := by
      rw [← pow_add, mul_one, h]; congr 1; omega
    exact mul_left_cancel₀ (pow_ne_zero _ Roots.zeta_ne_zero) h2
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd h (key hb h1)
  · exact h1
  · exact absurd h.symm (key ha h1)

theorem root_injective : Function.Injective root := by
  intro s t h
  have hs := s.isLt; have ht := t.isLt
  have := Roots.zeta_pow_inj (by omega) (by omega) h
  exact Fin.ext (by omega)

theorem vandermonde {F ι : Type} [Field F] (T : Finset ι) (x d : ι → F)
    (hx : ∀ s ∈ T, ∀ t ∈ T, x s = x t → s = t)
    (h : ∀ t < T.card, ∑ s ∈ T, d s * x s ^ t = 0) : ∀ s ∈ T, d s = 0 := by
  induction T using Finset.induction_on generalizing d with
  | empty => intro s hs; simp at hs
  | insert s0 T hs0 ih =>
    rw [card_insert_of_notMem hs0] at h
    have h1 : ∀ s ∈ T, d s * (x s - x s0) = 0 := by
      apply ih (fun s => d s * (x s - x s0))
      · intro s hs t ht; exact hx s (mem_insert_of_mem hs) t (mem_insert_of_mem ht)
      · intro t ht
        have a1 := h t (by omega)
        have a2 := h (t + 1) (by omega)
        rw [sum_insert hs0] at a1 a2
        have a3 : ∑ s ∈ T, d s * (x s - x s0) * x s ^ t
            = ∑ s ∈ T, d s * x s ^ (t + 1) - x s0 * ∑ s ∈ T, d s * x s ^ t := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun s _ => by ring
        rw [a3]
        linear_combination a2 - x s0 * a1
    have h2 : ∀ s ∈ T, d s = 0 := by
      intro s hs
      rcases mul_eq_zero.1 (h1 s hs) with h3 | h3
      · exact h3
      · exfalso
        have := hx s (mem_insert_of_mem hs) s0 (mem_insert_self _ _) (sub_eq_zero.1 h3)
        exact hs0 (this ▸ hs)
    intro s hs
    rcases mem_insert.1 hs with rfl | hs
    · have a1 := h 0 (by omega)
      rw [sum_insert hs0, sum_eq_zero (fun s hs => by rw [h2 s hs, zero_mul])] at a1
      simpa using a1
    · exact h2 s hs

end
end Rejected
