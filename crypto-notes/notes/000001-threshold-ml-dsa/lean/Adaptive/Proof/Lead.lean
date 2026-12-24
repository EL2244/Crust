import Mathlib

/-! # Elements that follow the least honest party

A simulator keeps one element for each honest party but the least. A party that is corrupted gets its own
element, or, if it is the least, the element of the next least. `Match rem H E E'` says that this rule hands out the real
elements `E` from the simulator's `E'` when the parties of `rem` are corrupted in turn. -/

namespace Adaptive.Lead
open Finset

variable {X : Type}

/-- The least party of a set, and 0 for the empty set. -/
noncomputable def lead (H : Finset ℕ) : ℕ := sInf (H : Set ℕ)

theorem lead_mem {H : Finset ℕ} (h : H.Nonempty) : lead H ∈ H := by
  have := Nat.sInf_mem (s := (H : Set ℕ)) (by simpa using h); simpa [lead] using this
theorem lead_le {H : Finset ℕ} {k : ℕ} (h : k ∈ H) : lead H ≤ k := Nat.sInf_le (by simpa using h)
theorem lead_erase {H : Finset ℕ} {i : ℕ} (h : H.Nonempty) (hi : i ≠ lead H) : lead (H.erase i) = lead H := by
  have m : lead H ∈ H.erase i := mem_erase.2 ⟨hi.symm, lead_mem h⟩
  exact le_antisymm (lead_le m) (lead_le (mem_of_mem_erase (lead_mem ⟨_, m⟩)))

/-- The party whose element the corrupted party `i` gets. -/
noncomputable def donor (H : Finset ℕ) (i : ℕ) : ℕ := if i = lead H then lead (H.erase i) else i

/-- The parties of `H` that outlast `rem`. -/
def left (H : Finset ℕ) (rem : List ℕ) : Finset ℕ := H.filter (· ∉ rem)

theorem left_cons (H : Finset ℕ) (i : ℕ) (rem : List ℕ) : left H (i :: rem) = left (H.erase i) rem := by
  ext k; simp only [left, mem_filter, List.mem_cons, mem_erase]; tauto
theorem left_nil (H : Finset ℕ) : left H [] = H := by simp [left]
theorem left_subset (H : Finset ℕ) (rem : List ℕ) : left H rem ⊆ H := filter_subset _ _

def Match : List ℕ → Finset ℕ → (ℕ → X) → (ℕ → X) → Prop
  | [], H, E, E' => ∀ k ∈ H, k ≠ lead H → E k = E' k
  | i :: rem, H, E, E' => (i ∈ H → E i = E' (donor H i)) ∧ Match rem (H.erase i) E E'

/-- `Match` reads the real elements inside `H` alone, and not that of the survivor. -/
theorem Match.congr {rem : List ℕ} {H : Finset ℕ} {E E₂ E' : ℕ → X} (m : Match rem H E E')
    (hne : (left H rem).Nonempty) (e : ∀ k ∈ H, k ≠ lead (left H rem) → E₂ k = E k) : Match rem H E₂ E' := by
  induction rem generalizing H with
  | nil => intro k hk hl; rw [left_nil] at e; rw [e k hk hl]; exact m k hk hl
  | cons i rem ih =>
    have hi : i ≠ lead (left H (i :: rem)) := fun c => by
      have := lead_mem hne; rw [← c] at this; simp [left] at this
    rw [left_cons] at e hne
    refine ⟨fun c => ?_, ih m.2 hne fun k hk => e k (mem_of_mem_erase hk)⟩
    rw [e i c (by rwa [left_cons] at hi)]; exact m.1 c

theorem Match.map {Y : Type} (φ : X → Y) {rem : List ℕ} {H : Finset ℕ} {E E' : ℕ → X} (m : Match rem H E E') :
    Match rem H (fun k => φ (E k)) fun k => φ (E' k) := by
  induction rem generalizing H with
  | nil => exact fun k hk hl => congrArg φ (m k hk hl)
  | cons i rem ih => exact ⟨fun c => congrArg φ (m.1 c), ih m.2⟩

/-- The real elements but the survivor's and the simulator's elements but the least party's have one sum. -/
theorem Match.sum {M : Type} [AddCommMonoid M] (φ : X → M) {rem : List ℕ} {H : Finset ℕ} {E E' : ℕ → X}
    (m : Match rem H E E') (hne : (left H rem).Nonempty) :
    ∑ k ∈ H.erase (lead (left H rem)), φ (E k) = ∑ k ∈ H.erase (lead H), φ (E' k) := by
  induction rem generalizing H with
  | nil =>
    rw [left_nil]
    exact sum_congr rfl fun k hk => congrArg φ (m k (mem_of_mem_erase hk) (ne_of_mem_erase hk))
  | cons i rem ih =>
    rw [left_cons] at hne ⊢
    have r := ih m.2 hne
    by_cases c : i ∈ H
    · have hs : lead (left (H.erase i) rem) ∈ H.erase i := left_subset _ _ (lead_mem hne)
      have hE : (H.erase i).Nonempty := ⟨_, hs⟩
      have hH : H.Nonempty := ⟨i, c⟩
      rw [← add_sum_erase _ _ (mem_erase.2 ⟨(ne_of_mem_erase hs).symm, c⟩), erase_right_comm, r, m.1 c]
      by_cases d : i = lead H
      · rw [donor, if_pos d, ← d, add_sum_erase _ (fun k => φ (E' k)) (lead_mem hE)]
      · rw [donor, if_neg d, lead_erase hH d, erase_right_comm,
          add_sum_erase _ (fun k => φ (E' k)) (mem_erase.2 ⟨d, c⟩)]
    · rw [erase_eq_of_notMem c] at r ⊢; exact r

/-- A permutation of `H` lays the simulator's elements out as the real ones, and gives the survivor the least party's place. -/
theorem exists_perm (rem : List ℕ) (H : Finset ℕ) (hne : (left H rem).Nonempty) :
    ∃ π : Equiv.Perm ℕ, (∀ k, k ∉ H → π k = k) ∧ π (lead (left H rem)) = lead H ∧
      ∀ (X : Type) (E' : ℕ → X), Match rem H (fun k => E' (π k)) E' := by
  induction rem generalizing H with
  | nil => exact ⟨1, fun _ _ => rfl, by simp [left_nil], fun _ _ _ _ _ => rfl⟩
  | cons i rem ih =>
    rw [left_cons] at hne ⊢
    obtain ⟨π, fix, top, m⟩ := ih (H.erase i) hne
    have hs : lead (left (H.erase i) rem) ∈ H.erase i := left_subset _ _ (lead_mem hne)
    have hH : H.Nonempty := ⟨_, mem_of_mem_erase hs⟩
    have fi : π i = i := fix i (notMem_erase i H)
    by_cases d : i = lead H
    · set h := lead (left (H.erase i) rem)
      refine ⟨π * Equiv.swap i h, fun k hk => ?_, by simp [fi, ← d], fun X E' => ⟨fun _ => ?_, ?_⟩⟩
      · have a : k ≠ i := fun c => hk (c ▸ d ▸ lead_mem hH)
        have b : k ≠ h := fun c => hk (c ▸ mem_of_mem_erase hs)
        simp [Equiv.swap_apply_of_ne_of_ne a b, fix k fun c => hk (mem_of_mem_erase c)]
      · simp [donor, if_pos d, top]
      · exact (m X E').congr hne fun k hk hl => by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase hk) hl]
    · exact ⟨π, fun k hk => fix k fun c => hk (mem_of_mem_erase c), by rw [top, lead_erase hH d],
        fun X E' => ⟨fun _ => by simp [donor, if_neg d, fi], m X E'⟩⟩

end Adaptive.Lead
