import Refine.MoulinMajorityFull.Proof.FieldRoots
open Moulin
namespace Refine.MoulinMajorityFull.Roots
open Moulin.Proof

abbrev Table := List (ℕ × ℕ)
abbrev SLOTS : ℕ := 2 ^ 18
def slot (t : ℕ) : ℕ := t * 11400714819323198485 % 2 ^ 64 / 2 ^ 46
theorem slot_lt (t : ℕ) : slot t < SLOTS := by simp only [slot, SLOTS]; omega
def step (s j : ℕ) : ℕ := (s + j) % SLOTS
theorem step_lt (s j : ℕ) : step s j < SLOTS := Nat.mod_lt _ (by norm_num)
def entry (T : Table) (i : ℕ) : ℕ × ℕ := T[i]?.getD (0, 0)

def Sound (T : Table) : Prop := ∀ i, (entry T i).1 ≠ 0 →
  (entry T i).1 < P ∧ (entry T i).2 < P ∧ Sq ((entry T i).1 : Fp) ∧ ((entry T i).2 : Fp) ^ 2 * ((entry T i).1 : Fp) = 1
def Distinct (T : Table) : Prop :=
  ∀ i i', i < SLOTS → i' < SLOTS → (entry T i).1 ≠ 0 → (entry T i).1 = (entry T i').1 → i = i'
def Chained (T : Table) : Prop := ∀ i < SLOTS, (entry T i).1 ≠ 0 →
  ∃ d, step (slot (entry T i).1) d = i ∧ ∀ j < d, (entry T (step (slot (entry T i).1) j)).1 ≠ 0

structure Good (T : Table) : Prop where
  len : T.length = SLOTS
  sound : Sound T
  complete : ∀ t : Fp, Sq t → ∃ i, (entry T i).1 = t.val
  distinct : Distinct T
  chained : Chained T
  gap : ∃ i < SLOTS, (entry T i).1 = 0

theorem entry_out {T : Table} (h : T.length = SLOTS) {i : ℕ} (hi : SLOTS ≤ i) : entry T i = (0, 0) := by
  simp [entry, List.getElem?_eq_none (h ▸ hi)]

theorem entry_set (T : Table) (p : ℕ) (e : ℕ × ℕ) (hp : p < T.length) (i : ℕ) :
    entry (T.set p e) i = if p = i then e else entry T i := by
  unfold entry; rw [List.getElem?_set]; split_ifs <;> simp_all

theorem probe_lt {T : Table} (h : ∃ i < SLOTS, (entry T i).1 = 0) {s j : ℕ} (hs : s < SLOTS)
    (hj : ∀ j' < j, (entry T (step s j')).1 ≠ 0) : j < SLOTS := by
  by_contra hc
  obtain ⟨i, hi, h0⟩ := h
  have e : step s ((i + SLOTS - s) % SLOTS) = i := by simp only [step, SLOTS] at *; omega
  exact hj _ (by simp only [SLOTS] at *; omega) (e ▸ h0)

theorem probe_miss {T : Table} (hT : Good T) {t j : ℕ} (ht : t ≠ 0)
    (hj : ∀ j' < j, (entry T (step (slot t) j')).1 ≠ t) (h0 : (entry T (step (slot t) j)).1 = 0) :
    ∀ i, (entry T i).1 ≠ t := by
  intro i hi
  have hiS : i < SLOTS := by
    by_contra hc; rw [entry_out hT.len (by omega)] at hi; exact ht hi.symm
  obtain ⟨d, hd, hch⟩ := hT.chained i hiS (hi ▸ ht)
  rw [hi] at hd hch
  rcases lt_trichotomy d j with h | rfl | h
  · exact hj d h (hd ▸ hi)
  · rw [hd, hi] at h0; exact ht h0
  · exact hch j h h0

theorem probe_miss_sq {T : Table} (hT : Good T) {t j : ℕ} (ht : t ≠ 0) (htP : t < P)
    (hj : ∀ j' < j, (entry T (step (slot t) j')).1 ≠ t) (h0 : (entry T (step (slot t) j)).1 = 0) :
    ¬ Sq (t : Fp) := fun hs => by
  obtain ⟨i, hi⟩ := hT.complete _ hs
  rw [ZMod.val_natCast_of_lt htP] at hi
  exact probe_miss hT ht hj h0 i hi

theorem gap_of_count {T : Table} (h : T.length = SLOTS) (hc : T.countP (fun e => e.1 != 0) < SLOTS) :
    ∃ i < SLOTS, (entry T i).1 = 0 := by
  by_contra hne
  push Not at hne
  have ha : ∀ a ∈ T, (fun e : ℕ × ℕ => e.1 != 0) a = true := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simpa [entry, List.getElem?_eq_getElem hi] using hne i (h ▸ hi)
  have := List.countP_eq_length.2 ha
  omega
end Refine.MoulinMajorityFull.Roots
