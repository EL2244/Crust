import Adaptive.Statement.ZeroSum
import Adaptive.Proof.Views

set_option linter.unusedSectionVars false

namespace Adaptive.ZeroSum

open Finset

variable {N : ℕ} {L Γ : Type} [DecidableEq L] [AddCommGroup Γ] (S : L → Finset (Fin N))

/-- The system that explains each send by a fixed table of values. -/
def gen (w : L → Fin N → Γ) : System (Act N L Γ) (Out N L Γ) (Tape N L Γ)
  | as, .send i ℓ _, t =>
    if (book S as).MaySend S i ℓ then .message (w ℓ i + pad S t ℓ i) else .nothing
  | as, .corrupt i, t => if i ∈ (book S as).corrupt then .nothing else .masks (masksOf t i)

theorem corrupt_mono (a : Act N L Γ) (as : List (Act N L Γ)) {i : Fin N}
    (h : i ∈ (book S as).corrupt) : i ∈ (book S (a :: as)).corrupt := by
  cases a with
  | send j ℓ v => simp only [book, Book.step]; split <;> exact h
  | corrupt j => simp only [book, Book.step]; exact mem_insert_of_mem h

theorem sent_stable (a : Act N L Γ) (as : List (Act N L Γ)) {ℓ : L} {i : Fin N} {v : Γ}
    (h : (book S as).sent ℓ i = some v) : (book S (a :: as)).sent ℓ i = some v := by
  cases a with
  | send j ℓ' v' =>
    simp only [book, Book.step]
    split
    · rename_i hm
      have : ¬ (ℓ = ℓ' ∧ i = j) := by
        rintro ⟨rfl, rfl⟩
        have := hm.2.2
        simp [h] at this
      simp [this, h]
    · exact h
  | corrupt j => exact h

theorem isSome_mono (a : Act N L Γ) (as : List (Act N L Γ)) {ℓ : L} {i : Fin N}
    (h : ((book S as).sent ℓ i).isSome = true) : ((book S (a :: as)).sent ℓ i).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  simp [sent_stable S a as hv]

theorem sent_mem (as : List (Act N L Γ)) {ℓ : L} {i : Fin N}
    (h : ((book S as).sent ℓ i).isSome = true) : i ∈ S ℓ := by
  induction as with
  | nil => simp [book] at h
  | cons a as ih =>
    cases a with
    | send j ℓ' v' =>
      simp only [book, Book.step] at h
      split at h
      · rename_i hm
        by_cases e : ℓ = ℓ' ∧ i = j
        · obtain ⟨rfl, rfl⟩ := e; exact hm.2.1
        · simp only [e, if_false] at h; exact ih h
      · exact ih h
    | corrupt j => exact ih h

theorem send_sent (as : List (Act N L Γ)) {i : Fin N} {ℓ : L} (v : Γ)
    (hm : (book S as).MaySend S i ℓ) : (book S (.send i ℓ v :: as)).sent ℓ i = some v := by
  simp [book, Book.step, hm]

theorem gen_congr (w w' : L → Fin N → Γ) (u u' : Tape N L Γ) (as : List (Act N L Γ))
    (h1 : ∀ i ∈ (book S as).corrupt, masksOf u i = masksOf u' i)
    (h2 : ∀ ℓ i, ((book S as).sent ℓ i).isSome = true →
      w ℓ i + pad S u ℓ i = w' ℓ i + pad S u' ℓ i) :
    replay (gen S w) u as = replay (gen S w') u' as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [replay]
    rw [ih (fun i hi => h1 i (corrupt_mono S a as hi))
      (fun ℓ i hi => h2 ℓ i (isSome_mono S a as hi))]
    congr 2
    cases a with
    | send i ℓ v =>
      simp only [gen]
      split
      · rename_i hm
        rw [h2 ℓ i (by simp [send_sent S as v hm])]
      · rfl
    | corrupt i =>
      simp only [gen]
      split
      · rfl
      · rw [h1 i (by simp [book, Book.step])]

theorem real_eq_gen (extra w : L → Fin N → Γ) (u : Tape N L Γ) (as : List (Act N L Γ))
    (h : ∀ ℓ i v, (book S as).sent ℓ i = some v → w ℓ i = v + extra ℓ i) :
    replay (real S extra) u as = replay (gen S w) u as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [replay]
    rw [ih (fun ℓ i v hv => h ℓ i v (sent_stable S a as hv))]
    congr 2
    cases a with
    | send i ℓ v =>
      simp only [real, gen]
      split
      · rename_i hm
        rw [h ℓ i v (send_sent S as v hm)]
      · rfl
    | corrupt i => rfl

theorem pad_add (u m : Tape N L Γ) (ℓ : L) (i : Fin N) :
    pad S (u + m) ℓ i = pad S u ℓ i + pad S m ℓ i := by
  simp only [pad, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by abel

theorem pad_edge (m : Tape N L Γ) (ℓ : L) (i j : Fin N) (a : Γ) (hi : i ∈ S ℓ) (hj : j ∈ S ℓ)
    (hm : ∀ x y, m ℓ x y = if x = i ∧ y = j then a else 0) (k : Fin N) :
    pad S m ℓ k = (if k = i then a else 0) - (if k = j then a else 0) := by
  simp only [pad, hm, sum_sub_distrib]
  congr 1
  · by_cases h : k = i <;> simp [h, hj]
  · by_cases h : k = j <;> simp [h, hi]

theorem pad_star (m : Tape N L Γ) (ℓ : L) (c : Fin N) (d : Fin N → Γ) (hc : c ∈ S ℓ)
    (hm : ∀ x y, m ℓ x y = if y = c then d x else 0) (k : Fin N) :
    pad S m ℓ k = d k - (if k = c then ∑ x ∈ S ℓ, d x else 0) := by
  simp only [pad, hm, sum_sub_distrib]
  congr 1
  · simp [hc]
  · by_cases h : k = c <;> simp [h]

end Adaptive.ZeroSum
