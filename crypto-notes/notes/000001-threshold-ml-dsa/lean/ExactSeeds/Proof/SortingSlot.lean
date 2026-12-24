import ExactSeeds.Proof.SortingTree
import Mathlib.Data.Nat.Nth
/-! # One slot: the block, the rank inside it, the place and the payload -/
namespace ExactSeeds.Proof.Sorter
open Finset ExactSeeds.Sorter
open scoped BigOperators

theorem ones_le_iff {φ : Row} {a : ℕ} (ha : φ a = 1) (x : ℕ) : ones φ x ≤ ones φ a ↔ x ≤ a :=
  ⟨fun h => by_contra fun hn => absurd (ones_lt φ ha (not_le.1 hn)) (not_lt.2 h), ones_mono φ⟩

/-! ## The place inside a block -/

/-- The last step of `pick`, on four flags. -/
def atRow (g res : Row) : Row := fun t =>
  ∑ r ∈ range 4, res r * (upto (hot t (syms g t)) r + upto (hot (t + 1) (syms g (t + 1))) r)
def lastRow (g res : Row) (ν : Bit) : Row := fun t =>
  if t < 3 then atRow g res t else ν + atRow g res 0 + atRow g res 1 + atRow g res 2
theorem atRow_good {g : Row} {a : ℕ} (ha : a < 4) (hg : g a = 1) : atRow g (only (ones g a)) = only a := by
  funext t
  rw [atRow, sum_only_mul, if_pos (mem_range.2 ((ones_le g a).trans_lt ha)), hot_syms g le_rfl, hot_syms g le_rfl, upto_only,
    upto_only, only]
  simp only [ones_le_iff hg]
  split_ifs <;> first | omega | decide
theorem lastRow_good {g : Row} {a t : ℕ} (ha : a < 4) (hg : g a = 1) (ht : t < 4) :
    lastRow g (only (ones g a)) 1 t = only a t := by
  rw [lastRow, atRow_good ha hg]
  interval_cases a <;> interval_cases t <;> decide
theorem pre_eq (f : Row) : hot 4 (conv 4 (syms f 2) (syms (fun t => f (2 + t)) 2)) = only (ones f 4) := by
  have h := ones_add f 2 2
  rw [syms_eq, syms_eq, conv_binom (h ▸ ones_le f 4), ← h, hot_binom (ones_le f 4)]
theorem pick_eq (m : ℕ) (f ρ : Row) (ν s₀ s₁ : Bit) (star res : Row)
    (h₀ : ∑ r ∈ range 8, ρ r * (1 + upto (only (ones f 4)) r) = s₀) (h₁ : ν + s₀ = s₁)
    (hs : (fill ν (min m 5) fun s => s₁ * only (ones f 4) s) = star)
    (hr : (fill ν 4 fun r => ∑ s ∈ range 5, star s * ρ (s + r)) = res) (g : Row) (hg : ∀ t, s₀ * f t + s₁ * f (4 + t) = g t)
    (t : ℕ) : pick m f ρ ν t = if t < 4 then fill s₀ 4 (fun i => lastRow g res ν i + s₁ * lastRow g res ν i) t
      else fill s₁ 4 (fun i => s₁ * lastRow g res ν i) (t - 4) := by
  obtain rfl : (fun t => s₀ * f t + s₁ * f (4 + t)) = g := funext hg
  subst hr hs h₁ h₀
  rw [← pre_eq]; rfl
theorem pick_good {m a : ℕ} {f : Row} (ha : a < 8) (hf : f a = 1) (hm : ones f a < m) {t : ℕ} (ht : t < 8) :
    pick m f (only (ones f a)) 1 t = only a t := by
  have hρ := ones_le f a
  have h4 := ones_le f 4
  have h₀ : ∑ r ∈ range 8, only (ones f a) r * (1 + upto (only (ones f 4)) r) = 1 + if 4 ≤ a then 1 else 0 := by
    rw [sum_only_mul, if_pos (mem_range.2 (by omega)), upto_only]; simp only [ones_le_iff hf]
  by_cases h : 4 ≤ a
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    have hadd := ones_add f 4 a
    have hle := ones_le (fun t => f (4 + t)) a
    rw [pick_eq m f _ 1 0 1 (only (ones f 4)) (only (ones (fun t => f (4 + t)) a)) (by rw [h₀, if_pos h, add_self]) (add_zero _)
      (fill_only (by omega) fun r _ _ => one_mul _)
      (fill_only (by omega) fun r _ _ => by
        rw [sum_only_mul _ _ fun s => only _ (s + r), if_pos (mem_range.2 (by omega)), hadd]; simp [only])
      (fun t => f (4 + t)) fun t => by simp]
    split_ifs with h4
    · rw [fill_zero fun r _ _ => by rw [one_mul, add_self]]
      simp [only]; omega
    · rw [fill_only (N := a) (by omega) fun r _ hr => by rw [one_mul]; exact lastRow_good (by omega) hf hr]
      have : a = t - 4 ↔ 4 + a = t := by omega
      simp [only, this]
  · rw [pick_eq m f _ 1 1 0 (only 0) (only (ones f a)) (by rw [h₀, if_neg h, add_zero]) (add_self _)
      (fill_only (by omega) fun r hr _ => by simp [only, hr.ne])
      (fill_only (by omega) fun r _ _ => by
        rw [sum_only_mul _ _ fun s => only _ (s + r), if_pos (mem_range.2 (by omega)), zero_add])
      f fun t => by simp]
    split_ifs with h4
    · rw [fill_only (N := a) (by omega) fun r _ hr => by rw [zero_mul, add_zero, lastRow_good (by omega) hf hr]]
    · rw [fill_zero fun r _ _ => zero_mul _]
      simp [only]; omega
theorem pick_zero (m : ℕ) (f : Row) : pick m f 0 0 = 0 := by
  funext t
  rw [pick_eq m f 0 0 0 0 0 0 (by simp) (by simp) (fill_zero (by simp)) (fill_zero (by simp)) 0 (by simp),
    fill_zero (by simp [lastRow, atRow]), fill_zero (by simp)]
  simp

/-! ## A slot -/

variable {T : Layout} {φ : Row} (pay : ℕ → Row)
theorem upto_before (h : Fine T φ) {b j : ℕ} (hb : b ≤ T.size) (hj : j < T.slots) :
    upto (T.before φ b) j = if ones φ (8 * b) ≤ j then 1 else 0 := by
  rw [← upto_only]
  exact sum_congr rfl fun k hk => before_good h hb (by have := mem_range.1 hk; omega)
theorem rank_term (h : Fine T φ) {b j : ℕ} (hb : b < T.size) (hj : j < T.slots) (r : ℕ) :
    T.before φ b (j - r) * above T.block (T.leaf φ b) r =
      if ones φ (8 * b) = j - r ∧ r < span φ (8 * b) 8 then 1 else 0 := by
  rw [before_good h hb.le (by omega), (leaf_good h hb).2, above_only, only]
  have := (leaf_good h hb).1
  split_ifs <;> first | omega | simp
theorem ones_block (φ : Row) (b : ℕ) : ones φ (8 * (b + 1)) = ones φ (8 * b) + span φ (8 * b) 8 := ones_step 8 b

/-- The flag at place `a` lies in the slot of its rank. -/
theorem slot_good (h : Fine T φ) {a : ℕ} (ha : a < 8 * T.size) (hf : φ a = 1) : ones φ a < T.slots ∧
    T.nu φ (ones φ a) = 1 ∧ T.place φ (ones φ a) = bits a ∧ T.got φ pay (ones φ a) = pay a := by
  have hN := ones_lt φ hf ha
  have hj := hN.trans_le h.le_slots
  have hb : a / 8 < T.size := by omega
  have hsplit : 8 * (a / 8) + a % 8 = a := Nat.div_add_mod a 8
  have hnu : T.nu φ (ones φ a) = 1 := by rw [Layout.nu, total_good h, above_only, if_pos ⟨hN, h.le_slots⟩]
  have hsel : ∀ b ∈ range T.size, T.sel φ (ones φ a) b = only (a / 8) b := fun b hb => by
    have hb := mem_range.1 hb
    rw [Layout.sel, upto_before h hb.le hj, upto_before h hb hj, only]
    simp only [ones_le_iff hf]
    split_ifs <;> first | omega | decide
  have hfetch : ∀ x : Row, T.fetch φ (ones φ a) x = fun t => x (8 * (a / 8) + t) := fun x => funext fun t => by
    rw [Layout.fetch, sum_congr rfl fun b hb => by rw [hsel b hb], sum_only_mul _ _ fun b => x (8 * b + t),
      if_pos (mem_range.2 hb)]
  have hf' : φ (8 * (a / 8) + a % 8) = 1 := by rwa [hsplit]
  have hρ : ones φ a = ones φ (8 * (a / 8)) + span φ (8 * (a / 8)) (a % 8) := by rw [← ones_span, hsplit]
  have hlt : span φ (8 * (a / 8)) (a % 8) < span φ (8 * (a / 8)) 8 := ones_lt _ hf' (by omega)
  have hm : span φ (8 * (a / 8)) (a % 8) < min T.block (ones φ a + 1) := by
    have := (leaf_good h hb).1; omega
  have hrank : T.rank φ (ones φ a) = only (span φ (8 * (a / 8)) (a % 8)) := by
    rw [Layout.rank, hnu]
    refine fill_only hm fun r _ hr => ?_
    rw [sum_eq_single_of_mem (a / 8) (mem_range.2 hb), rank_term h hb hj, only]
    · split_ifs <;> first | omega | rfl
    · intro b hb hne
      rw [rank_term h (mem_range.1 hb) hj, if_neg]
      have h1 := ones_le_iff hf (8 * b)
      have h2 := ones_le_iff hf (8 * (b + 1))
      rw [ones_block] at h2
      omega
  have hone : ∀ t ∈ range 8, T.one φ (ones φ a) t = only (a % 8) t := fun t ht => by
    rw [Layout.one, hfetch, hrank, hnu]
    exact pick_good (f := fun t => φ (8 * (a / 8) + t)) (a := a % 8) (by omega) hf' hm (mem_range.1 ht)
  refine ⟨hj, hnu, funext fun i => ?_, funext fun i => ?_⟩
  · rw [Layout.place, bits]
    by_cases hi : i < 3
    · have h1 : (a % 8).testBit i = a.testBit i := by simpa [hi] using Nat.testBit_mod_two_pow a 3 i
      rw [if_pos hi, sum_congr rfl fun t ht => hone t (mem_filter.1 ht).1, sum_only]
      simp only [mem_filter, mem_range, h1, show a % 8 < 8 by omega, true_and]
    · have h2 : (a / 8).testBit (i - 3) = a.testBit i := by
        simpa [show i - 3 + 3 = i by omega] using Nat.testBit_div_two_pow (n := 3) a (i - 3)
      rw [if_neg hi, sum_congr rfl fun b hb => hsel b (mem_filter.1 hb).1, sum_only]
      simp only [mem_filter, mem_range, h2, hb, true_and]
  · rw [Layout.got, sum_congr rfl fun t ht => by rw [hone t ht], sum_only_mul, if_pos (mem_range.2 (by omega)), hfetch]
    simp only [hsplit]
/-- The slots from the count on have zeros. -/
theorem slot_empty (h : Fine T φ) {j : ℕ} (hj : j < T.slots) (hN : ones φ (8 * T.size) ≤ j) :
    T.nu φ j = 0 ∧ T.place φ j = 0 ∧ T.got φ pay j = 0 := by
  have hnu : T.nu φ j = 0 := by rw [Layout.nu, total_good h, above_only, if_neg (by omega)]
  have hle : ∀ b ≤ T.size, ones φ (8 * b) ≤ j := fun b hb => (ones_mono φ (by omega)).trans hN
  have hsel : ∀ b ∈ range T.size, T.sel φ j b = 0 := fun b hb => by
    have hb := mem_range.1 hb
    rw [Layout.sel, upto_before h hb.le hj, upto_before h hb hj, if_pos (hle _ hb.le), if_pos (hle _ hb), add_self]
  have hrank : T.rank φ j = 0 := by
    rw [Layout.rank, hnu]
    refine fill_zero fun r _ hr => sum_eq_zero fun b hb => ?_
    have := hle (b + 1) (mem_range.1 hb)
    rw [ones_block] at this
    rw [rank_term h (mem_range.1 hb) hj, if_neg (by omega)]
  have hone : T.one φ j = 0 := by rw [Layout.one, hrank, hnu, pick_zero]
  refine ⟨hnu, funext fun i => ?_, funext fun i => ?_⟩
  · rw [Layout.place, hone, sum_eq_zero fun b hb => hsel b (mem_filter.1 hb).1]; simp
  · simp [Layout.got, hone]
end ExactSeeds.Proof.Sorter

namespace ExactSeeds.Proof
open ExactSeeds.Sorter Proof.Sorter
theorem sorted : Sorted := fun T φ pay hok => by
  have h := ok_iff.1 hok
  refine ⟨h.le_slots, fun j hj => ⟨fun hN => ?_, slot_empty pay h hj⟩⟩
  rw [ones_eq] at hN
  have hc : ∀ hf : (Set.ofPred (φ · = 1)).Finite, j < hf.toFinset.card := fun hf => hN.trans_le (Nat.count_le_card hf _)
  have := (slot_good pay h (Nat.nth_lt_of_lt_count hN) (Nat.nth_mem j hc)).2
  rwa [ones_eq, Nat.count_nth hc] at this
theorem overflow : Overflow := fun T φ pay hok j => by
  have h : ¬ Fine T φ := fun h => one_ne ((ok_good h).symm.trans hok)
  have hnu : T.nu φ j = 0 := by rw [Layout.nu, total_bad h, above_zero]
  simp [Layout.live, Layout.mark, trim, hnu, hok]
end ExactSeeds.Proof
