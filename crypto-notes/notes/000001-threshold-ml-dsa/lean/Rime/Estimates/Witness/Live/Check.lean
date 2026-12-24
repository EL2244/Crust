import Rime.Estimates.Witness.Live.Samp
import Rime.Witness.Live.Check
open Common
namespace Rime.Estimates.Live
open Finset Rime.Live
def Checks (nb nom lam : ℕ) (off c₁ c₂ : ℤ) : Prop :=
  ((-2 ^ nb ≤ c₁ ∧ c₁ < 2 ^ nb) ∧ -2 ^ nb ≤ c₂ ∧ c₂ < 2 ^ nb) ∧
  let mean : ℤ := 49 * ((5 * c₁ ^ 2 + 12 * c₂ ^ 2) * (2 ^ 88 / nom) / 2 ^ 48) / 2 ^ 10 + 1
  off + lam * mean + 1176 ≤ 0 ∧ mean ≠ 4 * 2 ^ 30
instance (nb nom lam : ℕ) (off c₁ c₂ : ℤ) : Decidable (Checks nb nom lam off c₁ c₂) := by unfold Checks; infer_instance
def const (c : ℤ) : Fin 256 → ℤ := fun m => if m = 0 then c else 0
theorem times_const (c : ℤ) : times (const c) (conj (const c)) = const (c ^ 2) := by
  funext k
  have e : conj (const c) = const c := by
    funext m; unfold conj const; split
    · simp
    · rw [if_neg (by rwa [neg_eq_zero]), neg_zero]
  rw [e, times, sum_eq_single 0 (fun b _ hb => by simp [const, hb]) (by simp)]
  simp only [const, Fin.zero_le, if_true, sub_zero]; split <;> simp [sq]
theorem part_mono {n : ℕ} (c : ℤ) (l : Fin n) : part (fun k : Fin (n * 256) => if k.val % 256 = 0 then c else 0) l = const c := by
  funext m
  have : (finProdFinEquiv (l, m)).val % 256 = m.val := by simp [finProdFinEquiv, Nat.add_mul_mod_self_left]
  simp only [part, const, this, Fin.val_eq_zero_iff]
theorem gram_mono (c₁ c₂ : ℤ) : gram (mono c₁ c₂) = const (5 * c₁ ^ 2 + 12 * c₂ ^ 2) := by
  funext m
  simp only [gram, mono, part_mono, times_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, const]
  split
  · push_cast; ring
  · simp
theorem step_head (a a' : Vector ℤ 128) (h : ∀ m : Fin 128, m ≠ 0 → a[m] = a'[m]) (b ok k) :
    mgfStep (a, b, ok) k = mgfStep (a', b, ok) k := by
  have v : (fun m : Fin 128 => if m = 0 then (0 : ℤ) else max (-2 ^ 27) (min a[m] (2 ^ 27))) =
      fun m : Fin 128 => if m = 0 then (0 : ℤ) else max (-2 ^ 27) (min a'[m] (2 ^ 27)) := by
    funext m; split
    · rfl
    · rw [h m ‹_›]
  have w : (fun m : Fin 128 => decide (m = 0 ∨ |a[m]| ≤ 2 ^ 27)) = fun m => decide (m = 0 ∨ |a'[m]| ≤ 2 ^ 27) := by
    funext m; by_cases e : m = 0
    · simp only [e, true_or]
    · rw [h m e]
  unfold mgfStep
  rw [v, w]
theorem fold_head (a a' : Vector ℤ 128) (h : ∀ m : Fin 128, m ≠ 0 → a[m] = a'[m]) (l : List ℕ) :
    (l.foldl mgfStep (a, 0, true)).2 = (l.foldl mgfStep (a', 0, true)).2 := by
  cases l with
  | nil => rfl
  | cons k l => rw [List.foldl_cons, List.foldl_cons, step_head a a' h]
theorem logMgf_head (a : Vector ℤ 128) (h : ∀ m : Fin 128, m ≠ 0 → a[m] = 0) : logMgf a = (1176, true) := by
  rw [← logMgf_zero, logMgf, logMgf]
  exact fold_head _ _ (fun m hm => by rw [h m hm]; simp) _
attribute [local irreducible] logMgf
theorem spread_head (lam : ℕ) (off : ℤ) (un : Vector ℤ 128) (h : ∀ m : Fin 128, m ≠ 0 → un[m] = 0) : spread lam off un = true ↔
    off + lam * (49 * un[0] / 2 ^ 10 + 1) + 1176 ≤ 0 ∧ 49 * un[0] / 2 ^ 10 + 1 ≠ 4 * 2 ^ 30 := by
  have r : logMgf (.ofFn fun m => lam * un[m] / 2 ^ 10) = (1176, true) := logMgf_head _ fun m hm => by
    have := h m hm
    simp only [Fin.getElem_fin, Vector.getElem_ofFn] at this ⊢
    rw [this, mul_zero, Int.zero_ediv]
  have s : ∑ m ∈ (univ : Finset (Fin 128)).erase 0, un[m] ^ 2 = 0 :=
    sum_eq_zero fun m hm => by rw [h m (ne_of_mem_erase hm)]; rfl
  unfold spread
  simp only [r, s, Bool.and_eq_true, decide_eq_true_eq, true_and, mul_zero, Int.zero_ediv, mul_self_pos, sub_ne_zero]
  exact and_congr Iff.rfl ne_comm
theorem keyCheck_mono (nb nom lam : ℕ) (off c₁ c₂ : ℤ) : keyCheck nb nom lam off (mono c₁ c₂) = true ↔ Checks nb nom lam off c₁ c₂ := by
  have b {n : ℕ} (hn : 0 < n) (c : ℤ) : (∀ i : Fin (n * 256), -2 ^ nb ≤ (if i.val % 256 = 0 then c else 0) ∧
      (if i.val % 256 = 0 then c else 0) < 2 ^ nb) ↔ -2 ^ nb ≤ c ∧ c < 2 ^ nb := by
    refine ⟨fun h => by simpa using h ⟨0, by omega⟩, fun h i => ?_⟩
    have : (0 : ℤ) < 2 ^ nb := by positivity
    split
    · exact h
    · omega
  have c (x : ℤ) (m : Fin 128) (h : m ≠ 0) : const x (m.castLE (by decide : 128 ≤ 256)) = 0 :=
    by
    unfold const; rw [if_neg]; intro e; have v := congrArg Fin.val e; exact h (Fin.ext v)
  rw [keyCheck, gram_mono, Bool.and_eq_true, spread_head _ _ _ fun m hm => by
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, c _ m hm, zero_mul, Int.zero_ediv]]
  simp only [mono, b (by decide : 0 < 5), b (by decide : 0 < 6), Checks, decide_eq_true_eq, Vector.getElem_ofFn]
  rfl
end Rime.Estimates.Live
