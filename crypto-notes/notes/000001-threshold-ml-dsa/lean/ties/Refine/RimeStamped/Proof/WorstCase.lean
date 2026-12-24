import Refine.RimeStamped.Abs
/-! # keycheck.rs: the key check of the one-round forms, and the numbers of the rows -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Arith Kern StampedTie.Key

theorem rows_tame' : ∀ ρ ∈ served, (ρ.nb ≤ 9 ∧ 0 < ρ.nom ∧ 5888 * 4 ^ ρ.nb * (2 ^ 88 / ρ.nom) ≤ 2 ^ 90 ∧ ρ.off ≤ 2 ^ 21) ∧
    2 ^ 30 ≤ ρ.Z ∧ ρ.Z < 2 ^ 60 ∧ ρ.L ≤ 12 ∧ ρ.lnMZ < 2 ^ 40 := by decide +kernel
theorem rows_fit' : ∀ ρ ∈ served, Refine.Gauss.Fits (32 * ρ.V, 1) (ρ.V, 1) 7 8 ∧
    Refine.Gauss.Fits (pieceWidths ρ.dist).1 (pieceWidths ρ.dist).2 7 8 ∧
    Refine.Gauss.Fits (ρ.vx1, 1) (ρ.vx2, 1) 7 8 ∧ Refine.Gauss.Fits (ρ.vc1, 1) (ρ.vc2, 1) 7 8 := by decide +kernel
/-- A share that passes the key check is short. -/
theorem keyCheckOne_small {nb nom XE filt : ℕ} {N : Pair} (h : keyCheckOne nb nom XE filt N = true) : Both (2 ^ nb) N := by
  simp only [keyCheckOne, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : ∀ x : ℤ, -2 ^ nb ≤ x ∧ x < 2 ^ nb → x.natAbs ≤ 2 ^ nb := fun x hx => by
    zify; exact abs_le.2 ⟨hx.1, hx.2.le⟩
  exact ⟨fun i => e _ (h.1.1.1 i), fun i => e _ (h.1.1.2 i)⟩
variable [rime.Ext]
theorem worst_case_row {ρ : Row} (hρ : ρ ∈ served) (level : params.Level) (hlv : Is87 level) (nb : U32) (nom : U64) (off filter : I64)
    (h1 : nb.val = ρ.nb) (h2 : nom.val = ρ.nom) (h3 : off.val = ρ.off) (h4 : filter.val = ρ.filt) (N : arith.Pair) (hN : Sized N) :
    keycheck.worst_case_check level nb nom off filter N ⦃ r => r = keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (pair N) ⦄ := by
  obtain ⟨⟨t1, t2, t4, t5⟩, -⟩ := rows_tame' ρ hρ
  have hf : ρ.filt = 2800 := (sizes ρ hρ).2.2.2.2.2.2.2.2.2.2.1
  rw [← h1, ← h2] at *
  unfold keycheck.worst_case_check
  refine spec_bind (autocorrelation_spec nb nom t1 t2 t4 N hN) ?_
  rintro ⟨out, g3⟩ ⟨hin, hg3, hun⟩
  dsimp only at hin hg3 hun ⊢
  simp only [bind_tc_ok, Std.lift]
  have htau : (UScalar.hcast .I64 level.tau).val = 60 := by
    rw [UScalar.hcast_val_eq, hlv.tau]; rfl
  generalize UScalar.hcast .I64 level.tau = tau at htau ⊢
  refine spec_bind (IScalar.ShiftLeft_IScalar_spec _ _ (by simp) (by simp)) fun top ⟨ht, _⟩ => ?_
  have ht : top.val = 2 ^ 10 * ρ.off := by
    rw [ht, h3, show (10#i32 : I32).toNat = 10 from rfl, Int.shiftLeft_eq]
    exact (Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)).trans (by ring)
  refine spec_bind (index128 g3 _ (by simp)) fun a ha => ?_
  have ha : a.val = val128 g3 0 := ha
  have b0 := hg3 0 (by omega)
  refine spec_bind (mul64 (by rw [htau]; omega)) fun b hb => spec_bind (shr_val b _ 10 rfl (by decide)) fun c hc => ?_
  have hb : b.val = 60 * a.val := by rw [hb, htau]
  refine spec_bind (add64 (by show (c.val + 1).natAbs < _; omega)) fun mean hmean => ?_
  have hmean : mean.val = 60 * val128 g3 0 / 2 ^ 10 + 1 := by rw [hmean, hc, hb, ha]; rfl
  refine spec_bind (sub64 (by omega)) fun room hroom => spec_bind (rest_spec g3 0#i64 0 rfl (by omega) hg3) ?_
  rintro ⟨sp, g4⟩ ⟨s1, s2, s3, -⟩
  dsimp only at s1 s2 s3 ⊢
  refine spec_bind (zeroize_array _ 0#i64 rfl g4) fun _ _ => ?_
  refine spec_bind (mul128 (by rw [cast_64_128, h4, hf]; decide)) fun i7 h7 => ?_
  have h7 : i7.val = 11200 := by rw [h7, cast_64_128, h4, hf]; rfl
  refine spec_bind (mul128 (by rw [h7]; omega)) fun i8 h8 => spec_bind (shr_val i8 _ 20 rfl (by decide)) fun i9 h9 => ?_
  have hr : (room.val * room.val).natAbs ≤ 2 ^ 39 * 2 ^ 39 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (mul128 (by rw [cast_64_128]; omega)) fun i12 h12 => (spec_ok _).2 ?_
  rw [cast_64_128] at h12
  unfold keyCheckOne
  dsimp only
  rw [← decide_eq_decide.2 hin]
  show (decide (0 ≤ out.val) && decide (0 < room.val) && decide (i9.val < i12.val)) = _
  by_cases hp : 0 ≤ out.val
  swap
  · simp [hp]
  have hsum : ∑ m ∈ (univ : Finset (Fin 128)).erase 0, (vec128 g3)[m] ^ 2 = sp.val := by
    rw [sum_erase_eq_sub (mem_univ _), s1, ← Fin.sum_univ_eq_sum_range fun m => val128 g3 m ^ 2]
    simp [vec128, val128]
  have h00 : (vec128 g3)[0] = val128 g3 0 := by simp [vec128, val128]
  rw [hun hp, hsum, h00, h9, h8, h7, h12, hroom, ht, hmean, hf]
  rfl
end Rime.Mldsa87.StampedTie
