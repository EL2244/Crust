import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.KeyAlgVal
/-! # The run beside a corrupt member: Signs -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Seen.Beside
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf holding)
open MoulinMajority.Witness hiding honest Keys Ready Signs Hands Stored Named KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open MoulinMajority.Witness.Beside
open MoulinMajority.Witness.More MoulinMajority.Linking.Mch
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}
/-- The key of Witness/Correct, with wide integers 0. -/
theorem key_zero (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) : ∃ T δ N κ key, let u := keepK T δ keyR N (fun _ => κ) fun _ => 0
    KeyEarly T δ keyR N (fun _ => κ) ∧ KeyLate g T δ keyR N (fun _ => κ) (fun _ => 0) 5 key ∧ key.t = 0 ∧
    (∀ j, Ask.store key (shareOf (firstLate g mk0 univ u (D mk0 T δ keyR N))) ∈ (lateAt g mk0 univ u (keyQ mk0 (D mk0 T δ keyR N)) 4 j).1) ∧
    ∃ c : ℕ → Vals, c 0 = 0 ∧ ∀ j, shareOf (firstLate g mk0 univ u (D mk0 T δ keyR N)) (u j) = curve 1 c ((trio 1).point j) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hnonce : ∀ j, (keyR 0).nonces j = .inl j.val ∧ ∀ j' i, (keyR 0).nonces j' = .inl i → i < 3 := fun j =>
    ⟨rfl, fun j' i h => by
      simp only [keyR, if_true, Sum.inl.injEq] at h
      have := j'.2; simp [trio] at this; omega⟩
  obtain ⟨T, N, κ, hT, he⟩ := key_early_of' planned shifts sg0 sg0_ne δ hδ keyR hnonce rfl fun t htm T hT =>
    program_sure_make t 0 htm _ fun n h1 h2 => (hT n h2).trans (sg0_gate n h1)
  have hold : mk0.parties = univ := trio_on_zero
  have hz : ZeroKeep mk0 (keepK T δ keyR N (fun _ => κ) fun _ => 0) := Witness.zero_out _ mk0 0 _ _ ⟨0, by decide⟩ κ _ _ (trio_ok 1) rfl mk0_ok
    (agree_ownOf mk0 T (dithOf mk0 δ)) (replies_true mk0 (own' mk0 T δ) keyR fun _ => ⟨rfl, empty_subset _⟩) (he.done _) hT
    (pad_cancel_all mk0 T δ (dealers_all mk0 rfl (by rw [hold]; rfl))) fun j _ => by
      simp only [keepK, entryAt, show N - 1 + 1 = N by have := he.long; omega, own_ge_twoC mk0 T δ keyR he.zero he.long j, passed_zero (P := []) (by simp)]
      simp; rfl
  have ne : (univ : Finset (Party (trio 1))).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  have hnf := (late_goes _ g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl ne hA hz).nofail
  obtain ⟨key, hhome, -, hT0, hst, hrep⟩ := store_T g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl ne hA hz
  obtain ⟨c, hc0, hc⟩ := share_zero g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok hz
  exact ⟨T, δ, N, _, key, he, key_late_of' (fun _ => Witness.wide_zero _) hnf (fun j => ⟨4, by omega, _, hst j⟩)
    (fun j => ⟨5, le_rfl, hrep j⟩) hhome, hT0, hst, c, hc0, fun j => hc j (by rw [hold]; exact mem_univ _)⟩
end MoulinMajority.Sealed.Keys.Seen.Beside
