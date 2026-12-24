import RobustTables.MainChain
import RobustTables.Witness.Chain.Met
import RobustTables.Witness.Batches.Numbers

/-! # The joined bound on batches and the run, in numbers on one instance -/
noncomputable section
namespace RobustTables.Chain.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Witness

/-- Three small terms and a factor give the bound in numbers. -/
theorem sum_le {a y l t fl f R : ℝ} (B : a ≤ y + f * (t + fl + R)) (l0 : 0 ≤ l) (T₁ : l + f * t < bits 125) (T₂ : f * fl < bits 93) (er : y ≤ bits 121) (hf : f ≤ 1.002)
    (R0 : 0 ≤ R) : a ≤ bits 92 + 1.002 * R := by
  have z := mul_le_mul_of_nonneg_right hf R0
  have w : bits 125 + bits 121 + bits 93 ≤ bits 92 := by rw [Numbers.b 125, Numbers.b 121, Numbers.b 93, Numbers.b 92]; norm_num
  rw [mul_add, mul_add] at B
  linarith
set_option exponentiation.threshold 1100 in
/-- **One instance meets all premises and has the bound in numbers,** among 4 holders beside 1 and among 25 beside 8, for each number `κ` of slots for nonces and each pair of sets. Take up to
`2^65` attempts, `2^128` for each of `h`, `h'` and `h''`, `2^120` for `m` and `a`, and `2^113` for `b`. Then the terms beside the last one sum to at most `2^-92`, both toward key-only forgery and
toward the lattice problems. -/
theorem onChain_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ κ, 1 ≤ κ → κ ≤ x.2.1 + 1 →
    ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ ChainMet p d F Y R κ ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 →
        ∃ (E : Extra (F.setting C C')) (X : Batch.Rules F C C'), Takes κ E X ∧ Tied E R X (bits 256) ∧
        ∀ code (N : ℕ) (P : KeyShown → Player E R (Bytes × Sig)) (y : ℝ), N ≤ 2 ^ 65 → (∀ w, (P w).Calls (2 ^ 128) (2 ^ 128) (2 ^ 128) (2 ^ 120) (2 ^ 113) (2 ^ 120)) →
          let n := 2 * 2 ^ 120 + 3 * F.most * 2 ^ 113
          let A := Firm.reduce C C'.1 N (drawn 17 d) (roundings 17) fun w => unshown C' (translate X code (P w))
          onMessages X N code (drawn 17 d) P ≤ bits 92 + 1.002 * (2 ^ (0.19 + y / 256) * max (endTerm C C'.1 N A (2 ^ 128 + 1088 * n) (66 * n)) (bits y)) ∧
          onMessages X N code (drawn 17 d) P ≤
            bits 92 + 1.002 * (2 ^ (0.19 + y / 256) * max (latticeTerm (MoulinTables.forger C C'.1 N A) (2 ^ 128 + 1088 * n) (66 * n)) (bits y)) := by
  intro x hx κ low top
  obtain ⟨p, d, F, Y, R, i₁, i₂, e, M⟩ := chain_met x hx κ low top
  refine ⟨p, d, F, Y, R, i₁, i₂, e, M, fun C C' h => ?_⟩
  obtain ⟨_, j⟩ := M.tied
  obtain ⟨E, X, -, s, T⟩ := j C C' h
  have hN : p.N ≤ 25 := by
    have : p.N = x.1 := congrArg Prod.fst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only at this <;> omega
  refine ⟨E, X, s, T, fun code N P y hQ calls => ?_⟩
  have hb : F.most * 2 ^ 113 ≤ 2 ^ 120 := by rw [M.sized.most]; norm_num
  have c := MainChain.chainNumbers p F Y C C' E R X code N _ T (2 ^ 128) (2 ^ 128) (2 ^ 120) (2 ^ 113) (2 ^ 120) hN M.sized.hash.1 s.sizes.1.ge s.sizes.2.1.ge s.sizes.2.2.ge
    (fun c => s.sizes.2.2.ge.trans (T.joined.fields.2 c)) M.least.1.ge M.digests.ge le_rfl le_rfl le_rfl le_rfl hb
  have t := terms_numbers (F := F) hN (N := N) (h := 2 ^ 128) (h' := 2 ^ 128) (m := 2 ^ 120) (b' := 2 ^ 113) (a := 2 ^ 120) hQ le_rfl le_rfl le_rfl le_rfl hb
  have B := MainChain.onChain p F Y C C' E R X code N _ T d P _ _ _ _ _ _ y M.chains.1 M.chains.2 hQ calls
  have pos (z : ℝ) : 0 ≤ (2 : ℝ) ^ (0.19 + y / 256) * max z (bits y) :=
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le ((Real.rpow_pos_of_pos two_pos _).le.trans (le_max_right _ _))
  have l0 : (0 : ℝ) ≤ ((2 ^ 128 : ℕ) : ℝ) * bits 256 := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos two_pos _).le
  exact ⟨sum_le B.1 l0 t.1 t.2 c (factors_le hN) (pos _), sum_le B.2.1 l0 t.1 t.2 c (factors_le hN) (pos _)⟩
/-- **The request names its counts.** On the same rows, each set of `2f + κ` or more preparers has an accepted request for all counts up to 128 with a nonce or a kit. At `κ = f + 1` this holds
a batch with 36 attempts beside 128 kits among all holders and the nonce `y` in the slot `y mod (f + 1)`. -/
theorem counts_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ κ, 1 ≤ κ → κ ≤ x.2.1 + 1 →
    ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ ChainMet p d F Y R κ ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 →
        ∃ (E : Extra (F.setting C C')) (X : Batch.Rules F C C'), Tied E R X (bits 256) ∧ ∀ S : Finset p.Party, 2 * p.f + κ ≤ #S → ∀ n k c, n ≤ 128 → k ≤ 128 → c ≤ 128 →
          0 < n ∨ 0 < k → ∃ s o, X.request s = some o ∧ o.crew = S ∧ (o.nonces, o.kits, o.coins) = (n, k, c) := by
  intro x hx κ low top
  obtain ⟨p, d, F, Y, R, i₁, i₂, e, M⟩ := chain_met x hx κ low top
  refine ⟨p, d, F, Y, R, i₁, i₂, e, M, fun C C' h => ?_⟩
  obtain ⟨_, j⟩ := M.tied
  obtain ⟨E, X, -, s, T⟩ := j C C' h
  refine ⟨E, X, T, fun S many n k c hn hk hc pos => ?_⟩
  obtain ⟨t, ht⟩ := (s.requests ⟨⟨n, k, c, fun _ => Classical.arbitrary _⟩, S⟩).2
    ⟨⟨⟨hn.trans M.sized.most.ge, hk.trans M.sized.most.ge, hc.trans M.sized.most.ge⟩, M.ok.holders.2.1.trans_le (show _ ≤ #S by omega), pos⟩, .inr many⟩
  exact ⟨t, _, ht, rfl, rfl⟩

end RobustTables.Chain.Witness
