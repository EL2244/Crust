import Graupel.Proof.GLawGVUTabDefs
import Graupel.Proof.Rejection.NumTabKron

open Finset
namespace Mldsa.LawG.VU
open Mldsa.LawG.Tab (low packT mapD chk F2 D2 F1 H nq H_mul nrmz mulP small smallF mT bconv Bd mulP_eq smallF_sound small_sound chk_sound0 lt_of_ble packT_eq mapD_eq mG_eq)

def mA : ℕ → ℕ := mT 33 rowsA
def mB : ℕ → ℕ := mT 33 rowsB
def mC : ℕ → ℕ := bconv mA mB
def m4 : ℕ → ℕ := bconv mC mC
def mS (i : ℕ) : ℕ := m4 i * 769 ^ i

lemma nrmz_mS (J : ℕ) : (fun i => nrmz J m4 i * 769 ^ i) = nrmz J mS := by
  funext i; unfold nrmz mS; split_ifs <;> ring

lemma herm_of_cut {J j x y : ℕ} {ub : List (ℕ × ℕ)} (hJ : J < 1024) (h : hermCut J ub j x y = true) : hermOK J ub j x y = true := by
  unfold hermCut at h
  unfold hermOK
  split_ifs at h ⊢ with c
  · rw [Nat.ble_eq] at h ⊢
    refine Nat.le_of_mul_le_mul_right (c := 2048) (le_of_eq_of_le ?_ ((Nat.mul_le_mul_right (64 ^ j) h).trans_eq ?_)) (by decide)
    · rw [pow_mul, show 96 ^ 2 = 9 * 16 * 64 from rfl, mul_pow, mul_pow, pow_add, pow_add, pow_mul, show 2 ^ 4 = 16 from rfl]
      ring
    · rw [show V = 3132755 * 4 from rfl, mul_pow _ 4, pow_mul 4, show 64 = 4 ^ 2 * 4 from rfl, mul_pow _ 4]
      have := H_mul (c.2.trans_lt hJ)
      generalize (4 ^ 2) ^ j = a, 3132755 ^ (2 * j) = b, 97 ^ (2 * j) = d, 769 ^ 8 = e at *
      calc _ = (ub.getD j (0, 0)).1 * d * e * (b * a) * (H j * 4 ^ j) * nq J j ^ 2 := by ring
        _ = _ := by rw [this]; ring
  · rfl

theorem hermChk_sound {W d hb J : ℕ} (hW : 2 * hb + d ≤ W) (hJ : J < 2 ^ d) (hJ' : J < 1024) {ub : List (ℕ × ℕ)}
    (h : hermChk W d hb J ub = true) (j : ℕ) (hj : j ≤ J) :
    hermOK J ub j (nrmz J (bconv mS gE) j) (nrmz J (bconv mS gO) j) = true := by
  rw [hermChk, mG_eq 33 (rows := rowsA) (by decide), mG_eq 33 (rows := rowsB) (by decide)] at h
  simp only [Bool.and_eq_true, packT_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have bA := smallF_sound h1
  have bB := smallF_sound h2
  have bE := smallF_sound h3
  have bO := smallF_sound h4
  obtain ⟨eC, wC⟩ := mulP_eq hJ' hW bA bB
  rw [eC] at h5 h6 h7
  have bC := (small_sound wC wC h5).1
  obtain ⟨e2, w2⟩ := mulP_eq hJ' hW bC bC
  rw [e2] at h6 h7
  have bM : Bd d hb (nrmz J mS) := by
    intro k hk
    rw [← nrmz_mS]
    exact lt_of_ble (chk_sound0 w2 w2 h6 k hk)
  rw [mapD_eq W _ _ d 0 (fun k hk => by rw [zero_add]; exact w2 k hk)] at h7
  have e4 : (fun i => nrmz J (bconv (bconv (mT 33 rowsA) (mT 33 rowsB))
      (bconv (mT 33 rowsA) (mT 33 rowsB))) i * 769 ^ i) = nrmz J mS := nrmz_mS J
  rw [e4] at h7
  obtain ⟨eE, wE⟩ := mulP_eq hJ' hW bM bE
  obtain ⟨eO, wO⟩ := mulP_eq hJ' hW bM bO
  rw [eE, eO] at h7
  exact herm_of_cut hJ' (chk_sound0 wE wO h7 j (by omega))

theorem expChk_sound {W d hb J : ℕ} (hW : 2 * hb + d ≤ W) (hJ : J < 2 ^ d) (hJ' : J < 1024) {u4 : List (ℕ × ℕ)}
    (h : expChk W d hb J u4 = true) (j : ℕ) (hj : j ≤ J) :
    expOK J 4 u4 j (nrmz J m4 j) = true := by
  unfold expChk at h
  simp only [Bool.and_eq_true, packT_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h5⟩, h7⟩ := h
  have bA := smallF_sound h1
  have bB := smallF_sound h2
  obtain ⟨eC, wC⟩ := mulP_eq hJ' hW bA bB
  rw [eC] at h5 h7
  have bC := (small_sound wC wC h5).1
  obtain ⟨e2, w2⟩ := mulP_eq hJ' hW bC bC
  rw [e2] at h7
  exact chk_sound0 w2 w2 h7 j (by omega)

end Mldsa.LawG.VU
