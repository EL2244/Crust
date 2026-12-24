import Mathlib
import Common.Basic
open Common
namespace Rime.Constants
open Finset
def Beside (n y : ℕ) : Prop := (n % 65536 / 4096 + 17 - y) % 16 ≤ 2
instance (n y : ℕ) : Decidable (Beside n y) := by unfold Beside; infer_instance
def ph (X : ℕ) : ℕ := (X % 8380417 * 65536 + 4190208) / 8380417
theorem ph_step (X d : ℕ) (h1 : 1 ≤ d) (h4 : d ≤ 4) :
    (ph X + 13000 ≤ ph (X + 1671168 * d) ∧ ph (X + 1671168 * d) ≤ ph X + 52400) ∨
    (ph X + 13000 ≤ ph (X + 1671168 * d) + 65536 ∧ ph (X + 1671168 * d) + 65536 ≤ ph X + 52400) := by
  unfold ph
  have hW : X % 8380417 < 8380417 := Nat.mod_lt _ (by norm_num)
  have hs : (X + 1671168 * d) % 8380417 = (X % 8380417 + 1671168 * d) % 8380417 := by omega
  rw [hs]
  generalize X % 8380417 = W at *
  by_cases h : W + 1671168 * d < 8380417
  · left; rw [Nat.mod_eq_of_lt h]; interval_cases d <;> omega
  · right
    have e : (W + 1671168 * d) % 8380417 = W + 1671168 * d - 8380417 := by omega
    rw [e]; interval_cases d <;> omega
theorem apart {X d c y : ℕ} (h1 : 1 ≤ d) (h4 : d ≤ 4) (hy : y < 16) (a : Beside (ph X + c) y)
    (b : Beside (ph (X + 1671168 * d) + c) y) : False := by
  have := ph_step X d h1 h4
  unfold Beside at a b
  generalize ph X = u at *
  generalize ph (X + 1671168 * d) = v at *
  omega
theorem one_side (S : Finset ℕ) (f : ℕ → ℕ) (t c y : ℕ) (hy : y < 16)
    (hS : ∀ h ∈ S, h < 1020 ∧ Beside (ph (f h * 8192 + t * 4096) + c) y)
    (hf : ∀ h ∈ S, ∀ h' ∈ S, h < h' → f h' = f h + (h' - h)) : #S ≤ 204 := by
  have key : ∀ h ∈ S, ∀ h' ∈ S, h < h' → h % 204 ≠ h' % 204 := fun h m h' m' l e => by
    have a := hS h m; have b := hS h' m'
    have e' : f h' * 8192 + t * 4096 = f h * 8192 + t * 4096 + 1671168 * ((h' - h) / 204) := by
      rw [hf h m h' m' l]; omega
    rw [e'] at b
    exact apart (by omega) (by omega) hy a.2 b.2
  refine (card_le_card_of_injOn (· % 204) (t := range 204) (fun h _ => ?_) fun h m h' m' e => ?_).trans (by simp)
  · simpa using Nat.mod_lt h (by norm_num)
  · rcases lt_trichotomy h h' with l | l | l
    · exact absurd e (key h m h' m' l)
    · exact l
    · exact absurd e.symm (key h' m' h m l)
theorem count_high (m o t c y : ℕ) (hm : 1024 ≤ m) (ho : o < m) (hy : y < 16) :
    #{h ∈ range 1024 | Beside (ph ((o + h) % m * 8192 + t * 4096) + c) y} ≤ 412 := by
  set P := fun h => Beside (ph ((o + h) % m * 8192 + t * 4096) + c) y
  have sub : {h ∈ range 1024 | P h} ⊆ ({h ∈ range 1020 | P h ∧ o + h < m} ∪ {h ∈ range 1020 | P h ∧ m ≤ o + h}) ∪ Ico 1020 1024 := by
    intro h hh
    simp only [mem_filter, mem_range, mem_union, mem_Ico] at hh ⊢
    by_cases l : h < 1020
    · by_cases w : o + h < m
      · exact .inl (.inl ⟨l, hh.2, w⟩)
      · exact .inl (.inr ⟨l, hh.2, by omega⟩)
    · exact .inr ⟨by omega, hh.1⟩
  have a := one_side {h ∈ range 1020 | P h ∧ o + h < m} (fun h => (o + h) % m) t c y hy
    (fun h hh => by simp only [mem_filter, mem_range] at hh; exact ⟨hh.1, hh.2.1⟩) fun h hh h' hh' l => by
      simp only [mem_filter, mem_range] at hh hh'
      rw [Nat.mod_eq_of_lt hh.2.2, Nat.mod_eq_of_lt hh'.2.2]; omega
  have b := one_side {h ∈ range 1020 | P h ∧ m ≤ o + h} (fun h => (o + h) % m) t c y hy
    (fun h hh => by simp only [mem_filter, mem_range] at hh; exact ⟨hh.1, hh.2.1⟩) fun h hh h' hh' l => by
      simp only [mem_filter, mem_range] at hh hh'
      rw [Nat.mod_eq_sub_mod hh.2.2, Nat.mod_eq_sub_mod hh'.2.2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have := card_union_le {h ∈ range 1020 | P h ∧ o + h < m} {h ∈ range 1020 | P h ∧ m ≤ o + h}
  rw [Nat.card_Ico]; omega
theorem count_low_of (n k : ℕ) [NeZero n] (hk : 0 < k) (S : Finset ℕ) : #{w : ZMod n | w.val / k ∈ S} ≤ #S * k := by
  refine (card_le_card_of_injOn (t := S ×ˢ range k) (fun w => (w.val / k, w.val % k)) (fun w hw => ?_)
    fun w _ w' _ e => ?_).trans (by rw [card_product, card_range])
  · rw [mem_coe, mem_filter] at hw
    rw [mem_coe, mem_product, mem_range]
    exact ⟨hw.2, Nat.mod_lt _ hk⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ZMod.val_injective _ (by rw [← Nat.div_add_mod w.val k, ← Nat.div_add_mod w'.val k, e1, e2])
theorem count_low (S : Finset ℕ) : #{w : Fq | w.val / 8192 ∈ S} ≤ #S * 8192 := count_low_of _ _ (by norm_num) S
end Rime.Constants
