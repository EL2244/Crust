import RimeCapped.Levers.Witness.Any.Admit
import RimeCapped.Levers.Witness.Any.Zero
import RimeCapped.Levers.Proof.Any.Rows.All
/-! # Rows 41 to 49 are live and admit a pair -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function Real Common Levers.Row
open RimeCapped.Any (threeOfFive fiveOfNine sevenOfTen)
open RimeCapped.Wit (log_le)
open Levers.Wit (flat expo flat_ball flat_peak under_sums places_first)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem widest_sound (r off rate) : (widest r off rate).Sound := by
  refine ⟨fun c k => ⟨sub_add_cancel c _ ▸ k.2.1, k.2.2⟩, ?_, fun _ _ h => h, fun _ _ h => ⟨h.1, fun z hz => by
    have := h.2 z hz
    convert this using 3
    exact Iff.rfl⟩⟩
  have := Share.fitShare (1, 0.013) (by simp) (fun i => if i = 0 then 1 else 0) (fun i => by split_ifs <;> simp) (by decide +kernel)
  refine le_trans (by norm_num) (this.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (Nat.cast_nonneg _)))
  obtain ⟨b, a, -, p⟩ := mem_filter.1 hc
  exact mem_filter.2 ⟨b, a, (sub_add_cancel c _).symm ▸ b, fun v => (p v).trans (mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg v))⟩
theorem widest_check (r off rate y) : (widest r off rate).check 0 fun _ => some y := by
  refine ⟨?_, fun z hz => le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ h => ?_))) (Nat.zero_le _)⟩
  · simp [bare, Row.excess, energy]; positivity
  · have := (h _ rfl).2
    simp [bare, nu, Row.inner, Row.shift, turn, scale_zero, hz] at this
    exact absurd this (not_lt.2 (by positivity))
theorem flat_fits (r : Ints) (off rate) : (r.row (widest r off rate)).Fits (flat + (r.row (widest r off rate)).fixed) := by
  refine ⟨fun i h => ?_, ?_⟩
  · obtain rfl : i = 0 := by simpa using h
    exact (show flat 0 + 1 = 1 by decide +kernel)
  · rw [add_sub_cancel_right]; exact ⟨flat_ball, flat_peak⟩
theorem flat_mem (r : Ints) (off rate) : flat + (r.row (widest r off rate)).fixed ∈ fits (r.row (widest r off rate)) := mem_filter.2 ⟨flat_ball, flat_fits r off rate⟩
/-- The keys that count the places of a row. -/
def counting (r : Ints) (t : Programs r) : (r.row t).Keys := fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩
theorem first_set {r} (hr : r ∈ rows) (t : Programs r) : ∃ I, places (ρ := r.row t) 0 0 (counting r t) = some I ∧ ∀ p, p ∈ I.1 ↔ p.divNat ≠ 0 ∧ p.modNat.val < r.m := by
  obtain ⟨-, -, hm, hA, hW⟩ := (Rows.plain r hr).1
  obtain ⟨I, e, k⟩ := places_first (ρ := r.row t) hm (o := 0) (x := 0) (keys := counting r t) (fun _ => rfl) (by simp [Levers.Ints.edge]) fun p => by
    rw [Pi.zero_apply, Pi.zero_apply, ZMod.val_zero, zero_add, zero_add,
      Nat.div_eq_of_lt (Nat.div_lt_self (dA_pos (divides ((Dvd.intro _ rfl).trans hA) hW) p) one_lt_two), Nat.cast_zero]
  exact ⟨I, e, fun p => (k p).trans (by simp [Scored])⟩
theorem admits_first {r} (hr : r ∈ rows) {I : (bare r).Places} (hI : ∀ p ∈ I.1, p.modNat.val < r.m) : Admissible (ρ := bare r) I flat := by
  have key (a : r.m ≤ 40 ∧ 0 < r.fm ∧ r.fm ≤ 2 ^ 16 ∧ 16 ≤ r.fe) := fun pos L1 L2 sum => admissible_of under_sums (ρ := bare r) rfl rfl (I := I)
    (fun p hp => (hI p hp).trans_le a.1) (v1 := r.shape.m0 * (r.X1 / 2 ^ 20)) (v2 := r.shape.m0 * (r.X2 / 2 ^ 20))
    (δ := r.chi * (1 - (1 - r.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / r.bB) - r.chi * (1 - (1 - r.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / r.bA))
    rfl rfl rfl rfl (add_sub_cancel _ _) rfl pos L1 L2 (le_trans sum (sub_le_sub_left (log_le a.2.1 a.2.2.1 a.2.2.2) (r.nr / 2 ^ 16)))
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine key (by decide) ?_ ?_ ?_ ?_ <;> norm_num [bare, expo, threeOfFive, fiveOfNine, sevenOfTen]
theorem rowsAdmit : RowsAdmit := fun r hr off rate => by
  obtain ⟨I, -, k⟩ := first_set hr (widest r off rate)
  exact ⟨flat_fits r off rate, I, k, admits_first hr fun p hp => ((k p).1 hp).2⟩
theorem allowed (r : Ints) : let κ := r.choice (1 / 2 ^ 60) 0; 0 ≤ κ.piece ∧ 0 < κ.nonce ∧ 0 ≤ κ.finer ∧ 0 < κ.d0 :=
  ⟨by simp [Ints.choice, Levers.Ints.choice]; positivity, by simp [Ints.choice, Levers.Ints.choice], by simp [Ints.choice, Levers.Ints.choice],
    by simp [Ints.choice, Levers.Ints.choice]⟩
theorem rowsLive : RowsLive := fun r hr off rate C => by
  obtain ⟨I, -⟩ := first_set hr (widest r off rate)
  obtain ⟨k₁, k₂, k₃, k₄⟩ := allowed r
  obtain ⟨D, near, pass, win⟩ := zero_live (Rows.rowsFit r hr _ (widest_sound r off rate) C (1 / 2 ^ 60) 0) rfl k₁ k₂ k₃ k₄ (y := (I, flat))
    (flat_mem r off rate) (widest_check r off rate _)
  have b : ∀ r ∈ rows, ∀ t C, hashes (r.sharing t C) 4 1 ≤ 2 ^ 128 := by
    have : ∀ r ∈ rows, r.shape.N ≤ 10 ∧ r.K ≤ 10 := by decide
    intro r hr t C
    have := this r hr
    unfold hashes; dsimp only; omega
  exact ⟨widest_sound r off rate, by norm_num, D, near, pass, fun msg => ⟨guess_counted D _ _, b r hr _ C, win msg⟩⟩
end RimeCapped.Levers.Any.Wit
