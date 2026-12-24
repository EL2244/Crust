import RobustTables.MainWhole
import RobustTables.Witness.Chain.Numbers

/-! # The bound with accounts, signatures and pair keys, in numbers on one instance -/
noncomputable section
namespace RobustTables.Whole.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra Checks Accounting Claim Quad Affine)
open Adaptive.Records (Scheme)
open Firm Batch
open Chain.Witness
set_option exponentiation.threshold 1100

/-- Two small terms and a factor give the bound in numbers. -/
theorem sum_le {a s t₁ t₂ t₃ t₄ e r u fl f R : ℝ} (B : a ≤ s + t₁ + t₂ + t₃ + t₄ + e + r + f * (u + fl + R)) (T₁ : t₁ + t₂ + t₃ + t₄ + e + r + f * u < bits 116) (T₂ : f * fl < bits 93)
    (hf : f ≤ 1.002) (R0 : 0 ≤ R) : a ≤ s + bits 92 + 1.002 * R := by
  have z := mul_le_mul_of_nonneg_right hf R0
  have w : bits 116 + bits 93 ≤ bits 92 := by rw [Batch.Numbers.b 116, Batch.Numbers.b 93, Batch.Numbers.b 92]; norm_num
  rw [mul_add, mul_add] at B
  linarith
/-- **One instance meets all premises, and the bound is the terms for signatures, `2^-92` and the last term,** among 4 holders beside 1 and among 25 beside 8, for each number `κ` of slots for
nonces, each pair of sets and each scheme for claims. The counts are the largest of `whole_numbers`. The terms for signatures get no figure. -/
theorem onWhole_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ κ, 1 ≤ κ → κ ≤ x.2.1 + 1 →
    ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁),
    (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ ChainMet p d F Y R κ ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∀ Γ : Scheme,
      ∃ (E : Extra (F.setting C C')) (X : Batch.Rules F C C') (J : Y.firm.Joint), Takes κ E X ∧ LedgerFits J R C Γ 64 ∧ Chain.Tied E J.R X (bits 256) ∧
        ∀ code (N : ℕ) (A : KeyShown → Whole.Player E J (Bytes × Sig)) (y : ℝ), N ≤ 2 ^ 65 →
          (∀ w, (A w).Calls (2 ^ 128) (2 ^ 128) (2 ^ 128) (2 ^ 120) (2 ^ 113) (2 ^ 120) (2 ^ 120)) →
          let n := 2 * ((J.Y.most + 2) * 2 ^ 120 + 33 * 2 ^ 120) + 3 * F.most * (2 ^ 113 + 33 * 2 ^ 120)
          let B := Firm.reduce C C'.1 N (drawn 17 d) (roundings 17) fun w => Course.unshown C' (Chain.translate X code (unsworn X 33 (A w)))
          chance X N 33 code (drawn 17 d) A ≤ ∑ j, (J.Y.Γ.scheme Oracle.Val).euf (oracles E J (drawn 17 d)) (Scheme.forger (whole X N 33 code A) j) +
            bits 92 + 1.002 * (2 ^ (0.19 + y / 256) * max (latticeTerm (MoulinTables.forger C C'.1 N B) (2 ^ 128 + 1088 * n) (66 * n)) (bits y)) := by
  intro x hx κ low top
  obtain ⟨p, d, F, Y, R, i, k, e, m, all⟩ := whole_met x hx κ low top
  have hN : p.N ≤ 25 := by
    subst e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  refine ⟨p, d, F, Y, R, i, k, e, m, fun C C' sub Γ => ?_⟩
  obtain ⟨E, X, J, t, fits, tied, ok⟩ := all C C' sub Γ 64
  refine ⟨E, X, J, t, fits, tied, fun code N A y hQ calls => ?_⟩
  have T := whole_numbers (X := X) J hN m.sized.most.le fits.most.le m.sized.hash.1.ge t.sizes.1.ge t.sizes.2.1.ge t.sizes.2.2.ge
    (fun c => t.sizes.2.2.ge.trans (tied.joined.fields.2 c)) (fits.run ▸ m.least.1.ge) (fits.run ▸ m.digests.ge) fits.digests.1.ge fits.digests.2.ge
    (N := N) (h := 2 ^ 128) (h' := 2 ^ 128) (h'' := 2 ^ 128) (m := 2 ^ 120) (b' := 2 ^ 113) (a := 2 ^ 120) (g := 2 ^ 120) hQ le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (by rw [m.sized.most]; norm_num)
  have pos (z : ℝ) : 0 ≤ (2 : ℝ) ^ (0.19 + y / 256) * max z (bits y) :=
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le ((Real.rpow_pos_of_pos two_pos _).le.trans (le_max_right _ _))
  have B := (MainWhole.onWhole p F Y C C' E J X code N 33 _ tied ok d A _ _ _ _ _ _ _ y m.chains.1 m.chains.2 hQ calls).2.1
  exact sum_le B T.1 T.2.1 (Batch.Witness.factors_le hN) (pos _)

end RobustTables.Whole.Witness
