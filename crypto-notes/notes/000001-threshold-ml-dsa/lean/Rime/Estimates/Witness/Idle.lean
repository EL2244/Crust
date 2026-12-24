import Rime.Estimates.Proof.StatementTop
import Rime.Estimates.Repair.Witness.Forgery.Idle
/-! # Suites 7 and 11: the right side of the bound with numbers can be small

The bound with numbers of Rime/Estimates/Statement.lean says something only if its right side can lie below 1. This
module reads that side at an adversary that makes no call and no move, in a world with toy primitives. The values are those
of the hash terms alone and no security level: a guess of the challenge with 2^128 calls wins at about 2^-98
(computed), which the term End holds. -/
noncomputable section
namespace Rime.Estimates.Witness
open Classical Finset Function Common
open Repair.Model (Counts setting counting)

/-- With T - 1 corrupt parties, g counted runs, r runs in all and each count of repair at m, the premises hold at δ = 0 and
γ = 2^-256, with a KEM that never fails. At Q_h = 2^128 and Q_m = 2^92 the terms of each party are at most 2^-x, for all three wins. The sum over the
honest parties has N - T + 1 such terms. -/
def IdleAt (ρ : Row) (g r m x : ℕ) : Prop := ∃ (W : World ρ.n) (U : _) (i : _) (w : _) (k : Counts),
  (#W.C + 1 = ρ.t ∧ W.qG = g ∧ W.qRun = r ∧ k.devices = m ∧ k.keys = m ∧ k.messages = m ∧ k.perKey = m ∧ k.restores = m) ∧
  Premises (W := W) U i w k ∧ Capped W k ∧ GivesUp W 0 ∧ Repair.Slip.Spread W.kem (1 / 2 ^ 256) ∧
  ∃ A : Adversary w, Calls A (2 ^ 128) ∧ Moves A (2 ^ 92) ∧ ∀ d c, let ε := unit ρ (2 ^ 128) (2 ^ 92)
    (∀ h, partyTerms (W := counting W h) k c U i (1 / 2 ^ 256) (Repair.Model.inner h A) ε
      (identityTerms (W := counting W h) k 0 d (Repair.Model.inner h A) ε (2 ^ 92)) ≤ 1 / 2 ^ x) ∧
    partyTerms k c U i (1 / 2 ^ 256) (own A) ε (identityTerms k 0 d (own A) ε (2 ^ 92)) ≤ 1 / 2 ^ x
/-- At one counted run, N runs in all and 16 repairs, the terms of a party are at most 2^-117 for N ≤ 5, and 2^-115, 2^-109
and 2^-106 for N = 7, 9 and 10. With all these counts at 2^24 they are at most 2^-76, 2^-74, 2^-68 and 2^-65. -/
def IdleBound : Prop := ∀ ρ ∈ rows, IdleAt ρ 1 ρ.n 16 (Repair.Closed.printed ρ).1 ∧
  IdleAt ρ (2 ^ 24) (2 ^ 24) (2 ^ 24) (Repair.Closed.printed ρ).2

theorem terms_idle {ρ : Row} {W : World ρ.n} (k : Counts) (c : Win) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (B : Inner ρ W)
    {ε : ℝ} (e : 0 < ε) (d : W.identity.Sig) (z : Repair.Slip.fails W.kem = 0) (qM : ℕ)
    (H : letI := k.caps; Repair.Identity.Covers d U i c B ε Repair.Closed.nothing) : letI := k.caps
    partyTerms k c U i (1 / 2 ^ 256) B ε (identityTerms k 0 d B ε qM) ≤
      Repair.Closed.side ρ W c ε Repair.Closed.nothing + Repair.Identity.added ρ W (2 * qM) 0 ε +
        k.keys * k.perKey * (ρ.n * k.restores + k.perKey) / 2 ^ 256 := by
  letI := k.caps
  rw [← side_added]
  have p : 0 < Rime.Model.Closed.expo := by rw [power_eq]; unfold power; norm_num
  have a : hedgedSum k B d ≤ 0 := sum_add_distrib.le.trans H.identity
  have b : repairTerms k c (1 / 2 ^ 256) B ≤ k.keys * k.perKey * (ρ.n * k.restores + k.perKey) / 2 ^ 256 := by
    have := H.repair
    have s : ∑ l ∈ range k.keys, ∑ j ∈ range k.perKey, ccaAdv W.kem (repairDistinguisher c l j B) ≤ 0 :=
      (sum_le_sum fun l _ => sum_le_sum fun j _ => (cca_eq _ _).ge.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)).trans this
    unfold repairTerms
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, z]
    push_cast
    linarith
  have f : 0 ≤ Repair.Closed.mlweFactor ρ ∧ 0 ≤ Repair.Closed.endFactor ρ c := by
    unfold Repair.Closed.endFactor Repair.Closed.mlweFactor; constructor <;> split_ifs <;> norm_num
  unfold Repair.Closed.side
  have r : ∀ r ∈ range W.qG, _ ≤ _ := fun r _ => by
    have m : pieceAdv ρ (mlweDistinguisher 512 c U i r B) = 0 := le_antisymm ((piece_eq _ _).ge.trans (H.mlwe r))
      (by unfold pieceAdv; cases ρ.dist <;> exact abs_nonneg _)
    have l : endTerm k U i r B ε ≤ 0 := by
      rcases H.last r with l | l
      · rw [power_eq, selfTarget_eq] at l; exact (min_le_left _ _).trans l
      · exact absurd l (not_le.2 (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (forge_nonneg _ _) _) e))
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl ((1001 / 1000 * Repair.Closed.hiddenSeeds ρ W * W.qRun + 16) * ε))
      ((sum_le_sum fun _ _ => sum_le_sum fun _ _ => (cca_eq _ _).ge).trans (H.kem r)))
      ((sum_le_sum fun _ _ => (prf_eq _ _).ge).trans (H.prf r)))
      (congrArg (Repair.Closed.mlweFactor ρ * · ^ Rime.Model.Closed.expo) m).le) (mul_le_mul_of_nonneg_left l f.2))
      (show (if c = .strong then msisAdv (msisSolver U i r B) else 0) ≤ if c = .strong then 0 else 0 by
        split_ifs
        exacts [(msis_eq _).ge.trans (H.msis r), le_rfl])
  have := sum_le_sum r
  simp only [advantages, Repair.Closed.nothing, Pi.zero_apply] at this ⊢
  linarith
theorem at_of {ρ : Row} {g r m x : ℕ} (H : Repair.Model.Idle.At ρ g r m x) : IdleAt ρ g r m x := by
  obtain ⟨W, U, i, w, f, ⟨a, b, c⟩, fit, cap, u, wi, gu, ⟨z, s⟩, calls, moves, H⟩ := H
  have e : 0 < unit ρ (2 ^ 128) (2 ^ 92) := by unfold unit; positivity
  exact ⟨W, U, i, w, _, ⟨a, b, c, rfl, rfl, rfl, rfl, rfl⟩, ⟨fit.1, fit.2, fit.3, fit.5, wi, u, fit.4⟩,
    ⟨cap.1.2.2.2, cap.1.2.2.1, cap.1.2.1, cap.1.1, cap.2.1, cap.2.2.1, cap.2.2.2⟩, gu, s, _, calls, moves, fun d c =>
    ⟨fun h => (terms_idle (W := counting W h) _ c U i _ e d z _ ((H d c).1 h)).trans (H d c).2.2,
      (terms_idle _ c U i _ e d z _ (H d c).2.1).trans (H d c).2.2⟩⟩
theorem idleBound : IdleBound := fun ρ hρ =>
  ⟨at_of (Repair.Model.Idle.claims ρ hρ).1, at_of (Repair.Model.Idle.claims ρ hρ).2⟩
end Rime.Estimates.Witness
