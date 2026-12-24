import MoulinMajority.Witness.OnBytes.Spec
import MoulinMajority.Witness.Runs.Easy
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness

def plainKem : Kem where
  gen x := (List.ofFn x ++ List.replicate 1504 0, List.ofFn x)
  enc _ m := (List.ofFn m ++ List.replicate 1536 0, m)
  dec _ ct i := ct.getD i 0
  key y := y.length = 1568
  ct y := y.length = 1568

def plainKit : Kit (small 1) := ⟨plainKem, id, 4⟩

theorem plain_dec (y y' : Bytes) (m : Coins) : plainKem.dec y (plainKem.enc y' m).1 = m := by
  funext i
  have hi : i.val < (List.ofFn m).length := by simp
  simp only [plainKem, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_ofFn]
  simp

theorem plain_fail : plainKem.fail = 0 := by
  unfold Kem.fail
  have h : {x : Dig × Coins | plainKem.dec (plainKem.gen x.1).2 (plainKem.enc (plainKem.gen x.1).1 x.2).1 ≠
      (plainKem.enc (plainKem.gen x.1).1 x.2).2} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, plain_dec, Set.mem_empty_iff_false, iff_false, not_not]
    rfl
  rw [h]
  simp

def sameCoins : {x : Dig × Coins × Coins // x.2.1 = x.2.2} ≃ Dig × Coins where
  toFun x := (x.1.1, x.1.2.1)
  invFun y := ⟨(y.1, y.2, y.2), rfl⟩
  left_inv x := by rcases x with ⟨⟨a, b, c⟩, h⟩; simp only at h; subst h; rfl
  right_inv y := rfl

theorem plain_clash : plainKem.clash ≤ 1 / 2 ^ 256 := by
  unfold Kem.clash
  have hs : {x : Dig × Coins × Coins | (plainKem.enc (plainKem.gen x.1).1 x.2.1).1 = (plainKem.enc (plainKem.gen x.1).1 x.2.2).1} =
      {x | x.2.1 = x.2.2} := by
    ext x
    simp only [plainKem, Set.mem_ofPred_eq, List.append_cancel_right_eq, List.ofFn_inj]
  rw [hs, PMF.toOuterMeasure_uniformOfFintype_apply]
  have hc : Fintype.card {x : Dig × Coins × Coins | x.2.1 = x.2.2} = Fintype.card Dig * Fintype.card Coins :=
    (Fintype.card_congr sameCoins).trans (Fintype.card_prod _ _)
  rw [hc, Fintype.card_prod, Fintype.card_prod]
  have hd : (0 : ℝ) < Fintype.card Dig := by exact_mod_cast Fintype.card_pos
  have hk : (Fintype.card Coins : ℝ) = 2 ^ 256 := by simp [Coins, Fintype.card_fin]; norm_num
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  push_cast
  rw [hk]
  apply le_of_eq
  field_simp

theorem plain_ok : plainKit.Ok := by
  refine ⟨small_ok le_rfl (by norm_num), fun j => ?_, fun j => rfl, fun y m => ?_⟩
  · show (small 1).point j ≤ #((small 1).members ((small 1).committee j))
    rw [show (small 1).committee j = 0 from rfl, small_on_zero, small_card_univ]
    have := j.2
    simp only [small] at this ⊢
    omega
  · show (List.ofFn m ++ List.replicate 1536 0).length = 1568
    simp only [List.length_append, List.length_ofFn, List.length_replicate]

theorem kits : Kits :=
  ⟨small 1, plainKit, plain_ok, plain_fail, plain_clash, show 0 < 4 by norm_num, rfl, small_on_zero 1, rfl,
    by rw [small_card 1]; simp [small, Setup.f]⟩
end MoulinMajority.ByteMove.Wit
