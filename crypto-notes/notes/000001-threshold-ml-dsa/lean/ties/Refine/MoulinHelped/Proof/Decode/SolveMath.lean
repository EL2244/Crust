import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import MoulinHelped.Proof.Game.Field
/-! # Echelon forms -/
noncomputable section
namespace Refine.Helped.Plan
open Rust
open Classical Finset
variable {K : Type} [_root_.Field K]

def SolvesAll (N m : ℕ) (M : ℕ → ℕ → K) (z : ℕ → K) : Prop := ∀ i < m, ∑ c ∈ range N, M i c * z c = M i N
structure Ech (N m c : ℕ) (M0 M : ℕ → ℕ → K) (ps : List ℕ) : Prop where
  same : ∀ z, SolvesAll N m M z ↔ SolvesAll N m M0 z
  le : ps.length ≤ m
  below : ∀ i, ps.length ≤ i → i < m → ∀ k < c, M i k = 0
  lt : ∀ j (h : j < ps.length), ps[j] < c
  unit : ∀ j (h : j < ps.length), ∀ i < m, M i ps[j] = if i = j then 1 else 0
def cleared (M : ℕ → ℕ → K) (r c : ℕ) : ℕ → ℕ → K := fun i k =>
  if i = r then M r k * (M r c)⁻¹ else M i k - M i c * (M r k * (M r c)⁻¹)
variable {N m c : ℕ} {M0 M : ℕ → ℕ → K} {ps : List ℕ}

theorem ech_start (N m : ℕ) (M : ℕ → ℕ → K) : Ech N m 0 M M [] :=
  ⟨fun _ => Iff.rfl, by simp, fun _ _ _ _ h => by omega, fun _ h => by simp at h, fun _ h => by simp at h⟩
theorem Ech.skip (h : Ech N m c M0 M ps) (h0 : ∀ i, ps.length ≤ i → i < m → M i c = 0) : Ech N m (c + 1) M0 M ps :=
  ⟨h.same, h.le, fun i h1 h2 k hk => by
    by_cases e : k = c
    · rw [e]; exact h0 i h1 h2
    · exact h.below i h1 h2 k (by omega), fun j hj => (h.lt j hj).trans (by omega), h.unit⟩
theorem Ech.swap (h : Ech N m c M0 M ps) {p : ℕ} (h1 : ps.length ≤ p) (h2 : p < m) :
    Ech N m c M0 (fun i => M (Equiv.swap ps.length p i)) ps := by
  have hlt : ∀ i < m, Equiv.swap ps.length p i < m := fun i hi => by rw [Equiv.swap_apply_def]; split_ifs <;> omega
  refine ⟨fun z => Iff.trans ⟨fun s i hi => ?_, fun s i hi => s _ (hlt i hi)⟩ (h.same z), h.le,
    fun i h3 h4 => h.below _ ?_ (hlt i h4), h.lt, fun j hj i hi => ?_⟩
  · simpa using s _ (hlt i hi)
  · rw [Equiv.swap_apply_def]; split_ifs <;> omega
  · rw [h.unit j hj _ (hlt i hi)]
    refine if_congr ?_ rfl rfl
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
theorem solves_cleared {r : ℕ} (hr : r < m) (h0 : M r c ≠ 0) (z : ℕ → K) : SolvesAll N m (cleared M r c) z ↔ SolvesAll N m M z := by
  have key (i : ℕ) : ∑ k ∈ range N, cleared M r c i k * z k - cleared M r c i N =
      if i = r then (∑ k ∈ range N, M r k * z k - M r N) * (M r c)⁻¹
      else (∑ k ∈ range N, M i k * z k - M i N) - M i c * (M r c)⁻¹ * (∑ k ∈ range N, M r k * z k - M r N) := by
    unfold cleared
    split_ifs
    · rw [sub_mul, sum_mul]; congr 1; exact sum_congr rfl fun k _ => by ring
    · rw [mul_sub, mul_sum, sub_sub_sub_comm, ← sum_sub_distrib]
      congr 1
      · exact sum_congr rfl fun k _ => by ring
      · ring
  constructor
  · intro s
    have hr' : ∑ k ∈ range N, M r k * z k - M r N = 0 := by
      have := key r
      rw [s r hr, sub_self, if_pos rfl] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (inv_ne_zero h0)
    intro i hi
    by_cases e : i = r
    · rw [e]; exact sub_eq_zero.1 hr'
    · have := key i
      rw [s i hi, sub_self, if_neg e, hr', mul_zero, sub_zero] at this
      exact sub_eq_zero.1 this.symm
  · intro s i hi
    rw [← sub_eq_zero, key i, s r hr, s i hi]; simp
theorem Ech.clear (h : Ech N m c M0 M ps) (h2 : ps.length < m) (h0 : M ps.length c ≠ 0) :
    Ech N m (c + 1) M0 (cleared M ps.length c) (ps ++ [c]) := by
  have hz : ∀ k < c, M ps.length k = 0 := h.below _ le_rfl h2
  refine ⟨fun z => (solves_cleared h2 h0 z).trans (h.same z), by simpa using h2, fun i h3 h4 k hk => ?_, fun j hj => ?_,
    fun j hj i hi => ?_⟩
  · simp only [List.length_append, List.length_singleton] at h3
    rw [cleared, if_neg (by omega)]
    by_cases e : k = c
    · rw [e, mul_inv_cancel₀ h0]; simp
    · rw [hz k (by omega), h.below i (by omega) h4 k (by omega)]; simp
  · by_cases e : j < ps.length
    · rw [List.getElem_append_left e]; exact (h.lt j e).trans (by omega)
    · rw [List.getElem_append_right (by omega)]; simp
  · by_cases e : j < ps.length
    · rw [List.getElem_append_left e, cleared, hz _ (h.lt j e), h.unit j e i hi]
      split_ifs <;> first | omega | simp
    · have : j = ps.length := by simp at hj; omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero, cleared, mul_inv_cancel₀ h0]
      split_ifs <;> simp
theorem Ech.none (h : Ech N m N M0 M ps) {i : ℕ} (h1 : ps.length ≤ i) (h2 : i < m) (h0 : M i N ≠ 0) (z : ℕ → K) :
    ¬ SolvesAll N m M0 z := fun s => h0 (by
  rw [← (h.same z).2 s i h2]; exact sum_eq_zero fun k hk => by rw [h.below i h1 h2 k (mem_range.1 hk), zero_mul])
theorem Ech.some (h : Ech N m N M0 M ps) (h0 : ∀ i, ps.length ≤ i → i < m → M i N = 0) {z : ℕ → K}
    (h1 : ∀ j (h : j < ps.length), z ps[j] = M j N) (h2 : ∀ k < N, k ∉ ps → z k = 0) : SolvesAll N m M0 z := by
  refine (h.same z).1 fun i hi => ?_
  by_cases e : i < ps.length
  · rw [sum_eq_single ps[i] (fun k hk hne => ?_) fun hk => absurd (mem_range.2 (h.lt i e)) hk]
    · rw [h.unit i e i hi, if_pos rfl, one_mul, h1 i e]
    · by_cases hk' : k ∈ ps
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk'
        rw [h.unit j hj i hi, if_neg (fun e => hne (by subst e; rfl)), zero_mul]
      · rw [h2 k (mem_range.1 hk) hk', mul_zero]
  · rw [h0 i (by omega) hi]; exact sum_eq_zero fun k hk => by rw [h.below i (by omega) hi k (mem_range.1 hk), zero_mul]
theorem Ech.inj (h : Ech N m c M0 M ps) {i j : ℕ} (hi : i < ps.length) (hj : j < ps.length) (e : ps[i] = ps[j]) : i = j := by
  have h1 := h.unit i hi i (hi.trans_le h.le)
  have h2 := h.unit j hj i (hi.trans_le h.le)
  rw [← e, h1, if_pos rfl] at h2
  by_contra hne; rw [if_neg hne] at h2; exact one_ne_zero h2
end Refine.Helped.Plan
