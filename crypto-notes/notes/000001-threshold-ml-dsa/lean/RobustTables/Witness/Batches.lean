import RobustTables.Witness.Batches.Numbers
import RobustTables.Witness.Batches.Wins
import RobustTables.Witness.Batches.Controls
import RobustTables.Witness.Batches.Run
import RobustTables.Witness.Batches.Remarks
import RobustTables.MainBatches

/-! # Witnesses for robust batches

**Limits.** Each run on messages has no corrupt party and stops when the preparers take their results. Its end is read on stages and on names of items, not on points. No run passes, holds,
commits, audits, signs, opens a batch, fails a check or shows `e_u`. The forger that wins asks for the key and touches no batch. All layouts fold with 13 levels, so the form with no fold has
no witness. The instance is not cheap. Its frame names over `2^48` bundles, and it numbers all strings, messages and digests by choice. -/
noncomputable section
namespace RobustTables.Batch.Witness
open Common Common.KeyOnly Finset SeedEngine MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra)

/-- Three small terms and a factor give the bound in numbers. -/
theorem sum_le {a l e t fl f R : ℝ} (B : a ≤ l + e + f * (t + fl + R)) (T₁ : l + f * t < bits 125) (T₂ : f * fl < bits 93) (er : e < bits 122) (hf : f ≤ 1.002)
    (R0 : 0 ≤ R) : a ≤ bits 92 + 1.002 * R := by
  have z := mul_le_mul_of_nonneg_right hf R0
  have w : bits 125 + bits 122 + bits 93 ≤ bits 92 := by rw [Numbers.b 125, Numbers.b 122, Numbers.b 93, Numbers.b 92]; norm_num
  rw [mul_add, mul_add] at B
  linarith
set_option exponentiation.threshold 1100 in
/-- **One instance meets all premises, reads each request that fits, and has the bound in numbers,** among 4 holders beside 1 and among 25 beside 8, for each pair of sets. The error at
`2^128` calls of the hashes of batches and `2^120` other moves lies between `2^-123` and `2^-122`. Take up to `2^65` attempts, `2^128` for each of `h`, `h'` and `h''`, `2^120` for `m` and `a`, and
`2^113` for `b`. Then the terms beside the end term sum to at most `2^-92`, both toward key-only forgery and toward the lattice problems. -/
theorem onBatches_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F),
    (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ Met p d F Y ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 →
      ∃ (E : Extra (F.setting C C')) (X : Rules F C C'), Serves E X ∧ Joined Y E X (bits 256) ∧ Realized E X ∧
        bits 123 < error X E (2 ^ 128) (2 ^ 120) ∧ error X E (2 ^ 128) (2 ^ 120) < bits 122 ∧
        ∀ (N : ℕ) (P : KeyShown → Player Y E (Bytes × Sig)) (y : ℝ), N ≤ 2 ^ 65 → (∀ w, (P w).Calls (2 ^ 128) (2 ^ 128) (2 ^ 128) (2 ^ 120) (2 ^ 113) (2 ^ 120)) →
          let n := 2 * 2 ^ 120 + 3 * F.most * 2 ^ 113; let A := Firm.reduce C C'.1 N (drawn 17 d) (roundings 17) fun w => translate X (P w)
          onMessages X N (drawn 17 d) P ≤ bits 92 + 1.002 * (2 ^ (0.19 + y / 256) * max (endTerm C C'.1 N A (2 ^ 128 + 1088 * n) (66 * n)) (bits y)) ∧
          onMessages X N (drawn 17 d) P ≤
            bits 92 + 1.002 * (2 ^ (0.19 + y / 256) * max (latticeTerm (MoulinTables.forger C C'.1 N A) (2 ^ 128 + 1088 * n) (66 * n)) (bits y)) := by
  intro x hx
  obtain ⟨p, d, F, Y, e, M⟩ := premises_met x hx
  refine ⟨p, d, F, Y, e, M, fun C C' h => ?_⟩
  obtain ⟨_, j⟩ := M.joined
  obtain ⟨E, X, -, s, J⟩ := j C C' h
  have hN : p.N ≤ 25 := by
    have : p.N = x.1 := congrArg Prod.fst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only at this <;> omega
  have re := MainBatches.served p F Y C C' E X _ J
  have er := error_numbers (X := X) (E := E) hN M.sized.hash.1.ge s.sizes.1.ge s.sizes.2.1.ge s.sizes.2.2.ge
    (fun c => s.sizes.2.2.ge.trans (J.fields.2 c)) (h := 2 ^ 128) (m := 2 ^ 120) le_rfl le_rfl
  refine ⟨E, X, s, J, re, error_above J.fields.1 ((SeedEngine.Witness.residues_of_onto (.id F.R.K) Function.surjective_id).trans
    (Nat.card_eq_fintype_card.trans M.sized.fields.1)) M.sized.fields.2.1 M.sized.fields.2.2.2 _, er, fun N P y hQ calls => ?_⟩
  have T := terms_numbers (F := F) hN (N := N) (h := 2 ^ 128) (h' := 2 ^ 128) (m := 2 ^ 120) (b' := 2 ^ 113) (a := 2 ^ 120) hQ le_rfl le_rfl le_rfl le_rfl
    (by rw [M.sized.most]; norm_num)
  have pos (z : ℝ) : 0 ≤ (2 : ℝ) ^ (0.19 + y / 256) * max z (bits y) :=
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le ((Real.rpow_pos_of_pos two_pos _).le.trans (le_max_right _ _))
  exact ⟨sum_le (MainBatches.onBatches p F Y d C C' E X N P _ _ _ _ _ _ (bits 256) y J re M.chains.1 M.chains.2 hQ calls) T.1 T.2 er (factors_le hN) (pos _),
    sum_le (MainBatches.onLattices p F Y d C C' E X N P _ _ _ _ _ _ (bits 256) y J M.chains.1 M.chains.2 hQ calls).1 T.1 T.2 er (factors_le hN) (pos _)⟩

end RobustTables.Batch.Witness
