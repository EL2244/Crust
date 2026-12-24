import Rejected.Basic
import OnLists.DsaEq
open Finset Real
namespace Rejected
noncomputable section
open Classical

export OnLists (modpm)
def decompose (γ2 : ℕ) (r : Zq) : ℤ × ℤ := OnLists.decompose γ2 r.val

namespace Fips
def decI (g x : ℤ) : ℤ × ℤ :=
  if x - modpm x (2 * g) = 8380417 - 1 then (0, modpm x (2 * g) - 1) else ((x - modpm x (2 * g)) / (2 * g), modpm x (2 * g))

theorem hq : ((q : ℕ) : ℤ) = 8380417 := by rw [q_val]; rfl

theorem val_lt (r : Zq) : (r.val : ℤ) < 8380417 := by
  rw [← hq]; exact_mod_cast ZMod.val_lt r

theorem decompose_eq (γ2 : ℕ) (r : Zq) : decompose γ2 r = decI γ2 r.val := by
  have : ((r.val : ℕ) : ℤ) % 8380417 = r.val := Int.emod_eq_of_lt (by positivity) (val_lt r)
  simp only [decompose, OnLists.decompose, decI, this]
theorem bits_eq {γ2 : ℕ} {D : ℤ} (h : ((γ2 : ℤ) = 95232 ∧ D = 44) ∨ ((γ2 : ℤ) = 261888 ∧ D = 16)) (r : Zq) :
    highBits γ2 r = ((decompose γ2 r).1 : Zq) ∧ lowBits γ2 r = (decompose γ2 r).2 :=
  ⟨congrArg _ (OnLists.highBits_eq (h.imp (·.1) (·.1)) _), OnLists.lowBits_eq (h.imp (·.1) (·.1)) _⟩

theorem decA {g D : ℤ} (h : (g = 95232 ∧ D = 44) ∨ (g = 261888 ∧ D = 16)) (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 8380417) :
    0 ≤ (decI g x).1 ∧ (decI g x).1 < D ∧ (if (decI g x).1 = 0 then -g else -g + 1) ≤ (decI g x).2 ∧
    (decI g x).2 ≤ g ∧ (x = 2 * g * (decI g x).1 + (decI g x).2 ∨ x = 2 * g * (decI g x).1 + (decI g x).2 + 8380417) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold decI modpm
    by_cases h2 : x % (2 * 95232) ≤ 2 * 95232 / 2 <;> simp only [h2, if_true, if_false] <;> split_ifs <;> (try dsimp only at *) <;> omega
  · unfold decI modpm
    by_cases h2 : x % (2 * 261888) ≤ 2 * 261888 / 2 <;> simp only [h2, if_true, if_false] <;> split_ifs <;> (try dsimp only at *) <;> omega

theorem decB {g D : ℤ} (h : (g = 95232 ∧ D = 44) ∨ (g = 261888 ∧ D = 16)) (n t : ℤ) (h0 : 0 ≤ n) (h1 : n < D)
    (h2 : (if n = 0 then -g else -g + 1) ≤ t) (h3 : t ≤ g) : decI g ((2 * g * n + t) % 8380417) = (n, t) := by
  have hx0 : 0 ≤ (2 * g * n + t) % 8380417 := Int.emod_nonneg _ (by norm_num)
  have hx1 : (2 * g * n + t) % 8380417 < 8380417 := Int.emod_lt_of_pos _ (by norm_num)
  obtain ⟨a1, a2, a3, a4, a5⟩ := decA h _ hx0 hx1
  generalize decI g ((2 * g * n + t) % 8380417) = p at *
  obtain ⟨m, s⟩ := p
  dsimp only at *
  have hm : ((2 * g * n + t) % 8380417 = 2 * g * n + t ∧ 0 ≤ 2 * g * n + t) ∨
      ((2 * g * n + t) % 8380417 = 2 * g * n + t + 8380417 ∧ 2 * g * n + t < 0) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs at h2 <;> omega
  generalize (2 * g * n + t) % 8380417 = x at *
  have : m = n ∧ s = t := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs at * <;> omega
  rw [this.1, this.2]
end Fips

end
end Rejected
