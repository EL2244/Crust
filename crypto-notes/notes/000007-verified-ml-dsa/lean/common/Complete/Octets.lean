import OnProgram.Fips
import Signer.JoinFacts
/-! A signature is a string of bytes. -/
namespace MlDsa.Complete
open Sig.Encode PPf Lang Signer.Spec

theorem setAll_bytes {y l : Bytes} (i : Nat) (hy : IsBytes y) (hl : IsBytes l) : IsBytes (setAll y i l) := by
  induction l generalizing y i with
  | nil => exact hy
  | cons a l ih =>
    exact ih _ (fun b hb => (List.mem_or_eq_of_mem_set hb).elim (hy b) fun e => e ▸ hl a List.mem_cons_self) fun b hb => hl b (List.mem_cons_of_mem _ hb)
theorem rows_bytes (h : Nat → Nat → Bool) (n : Nat) (hw : weightTo h n < 256) : IsBytes (packRows h n).1 ∧ (packRows h n).2 = weightTo h n := by
  induction n with
  | zero => exact ⟨fun b hb => by rw [List.eq_of_mem_replicate hb]; decide, rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (Nat.lt_of_le_of_lt (weightTo_mono h (Nat.le_succ n)) hw)
    have e : packRow (h n) (packRows h n) = (setAll (packRows h n).1 (weightTo h n) (ones (h n)), weightTo h (n + 1)) := by
      unfold packRow
      rw [show packRows h n = ((packRows h n).1, weightTo h n) by rw [← b], fold_eq]; rfl
    simp only [packRows, e]
    exact ⟨fun x hx => (List.mem_or_eq_of_mem_set hx).elim
      (setAll_bytes _ a (fun j hj => List.mem_range.1 (List.mem_filter.1 hj).1) x) fun e => e ▸ hw, trivial⟩
attribute [local irreducible] stream hint hintOk failZ failR cent Fips.signMu maskO ballO bitPack in
theorem sig_bytes {O : Oracle} {sk μ rnd σ : Bytes} (h : Gives O (Fips.signMu sk μ rnd) (some σ)) : IsBytes σ := by
  obtain ⟨r, a, b, c⟩ := gives_signMuF O sk μ rnd
  cases a.unique h
  obtain ⟨ρ, k, d, rfl⟩ := (c fun s => nomatch b s).2 σ rfl
  rw [Pass.sig, if_pos d]
  exact sigEncode_lt _ _ _
end MlDsa.Complete
