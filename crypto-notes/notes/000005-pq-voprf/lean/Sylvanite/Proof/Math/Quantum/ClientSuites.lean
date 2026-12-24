import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.ClientSim
import Sylvanite.Proof.Math.Quantum.ClientGeo
import Sylvanite.Proof.Math.Quantum.ClaimSuites
import Sylvanite.Proof.Math.Quantum.ViaZero
import Sylvanite.Proof.Math.Quantum.ZkSuites
import Sylvanite.Proof.Math.Quantum.QNum
import Sylvanite.Proof.Math.Quantum.FitNum
import Sylvanite.Proof.Math.Quantum.FitClaim
import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Proof.Math.Final.LawsKey
/-! `SimCore` in the quantum random-oracle model, in closed form for the suites. -/
open ENNReal
namespace Sylvanite
namespace Final
open Suite Seeding Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- The hash calls of all parties. -/
def qsimU (qH qL qS qF : ℕ) : ℕ := qH + 2 ^ 9 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF + 2 ^ 10

noncomputable def qsimErr (b qH qL qS qF : ℕ) : ℝ≥0∞ :=
  qS / 2 ^ b + 34 * (qsimU qH qL qS qF : ℝ≥0∞) ^ 2 / 2 ^ num(level) + (qsimU qH qL qS qF : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits / 2 + 29)
    + (qsimU qH qL qS qF : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 14)

/-- The calls that count for key soundness; sessions make none. -/
def qsimH (qH qL : ℕ) : ℕ := qH + 2 ^ 9 * qL + 2 ^ 10

noncomputable def qsimMid (b qH qL qS qF : ℕ) : ℝ≥0∞ :=
  qS / 2 ^ b + 34 * (qsimH qH qL : ℝ≥0∞) ^ 2 / 2 ^ num(level) + qS * qsimU qH qL qS qF / 2 ^ num(digestBits / 2 - 10)
    + (qsimU qH qL qS qF : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 14)

theorem qsimMid_le (b qH qL qS qF : ℕ) : qsimMid b qH qL qS qF ≤ qsimErr b qH qL qS qF := by
  have h : qsimH qH qL ≤ qsimU qH qL qS qF := by unfold qsimH qsimU; omega
  have s : qS * 2 ^ 39 ≤ qsimU qH qL qS qF := by unfold qsimU; omega
  rw [qsimMid, qsimErr]
  generalize qsimU qH qL qS qF = U at *
  gcongr ?_ + ?_ + ?_ + _
  · exact le_rfl
  · gcongr
  · rw [show (2 : ℝ≥0∞) ^ num(digestBits / 2 + 29) = 2 ^ num(digestBits / 2 - 10) * 2 ^ 39 by rw [← pow_add],
      ← ENNReal.mul_div_mul_right _ _ (c := 2 ^ 39) (by simp) (by simp), mul_right_comm, sq]
    gcongr; exact_mod_cast s

noncomputable def qsimTight (b qH qL qS qF : ℕ) : ℝ≥0∞ :=
  qsimFit b qH qS (qsimU qH qL qS qF) +
    (34 * (qsimH qH qL : ℝ≥0∞) ^ 2 / 2 ^ num(level) + (qsimH qH qL : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 13))

theorem Scheme.SimCore.weaken {Q R Leak} {S : Scheme Q R Leak} {X M ε ε'} (h : S.SimCore X M ε)
    (e : ∀ a b c d, ε a b c d ≤ ε' a b c d) : S.SimCore X M ε' :=
  fun A _ _ _ _ a b => (h A _ _ _ _ a b).mono (e ..)

theorem epsQzk_le {T U : ℕ} (h : T + 1 ≤ 4 * U) (hU : 2 ^ 40 ≤ U) :
    Nizk.epsQzk T ≤ U / 2 ^ num(digestBits / 2) := by
  have r : rt (T + 1 : ℕ) ≤ U * (2 ^ 19)⁻¹ := by
    refine (rt_mono ?_).trans (rt_of_sq _).le
    rw [mul_pow, ← ENNReal.inv_pow, ← pow_mul, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    have : (T + 1) * 2 ^ (19 * 2) ≤ U ^ 2 :=
      calc _ ≤ 4 * U * 2 ^ (19 * 2) := by gcongr
        _ = U * 2 ^ 40 := by ring
        _ ≤ U * U := by gcongr
        _ = _ := by ring
    exact_mod_cast this
  have t : (T : ℝ≥0∞) ≤ U * 4 := by exact_mod_cast (by omega : T ≤ U * 4)
  have e : ((2 : ℝ≥0∞) ^ 19)⁻¹ * (2 ^ num(digestBits / 2 - 16))⁻¹ = (2 ^ num(digestBits / 2 + 3))⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp), ← pow_add]
  have a : (4 : ℝ≥0∞) * (2 ^ 1198)⁻¹ ≤ (2 ^ num(digestBits / 2 + 3))⁻¹ := two_pow_inv_le _ num(1195 - digestBits / 2)
    ((by norm_num : (4 : ℝ≥0∞) = 2 ^ 2).trans_le (by gcongr <;> norm_num)) rfl
  have b : (6 : ℝ≥0∞) * (2 ^ num(digestBits / 2 + 3))⁻¹ ≤ (2 ^ num(digestBits / 2))⁻¹ := two_pow_inv_le _ 3 (by norm_num) rfl
  rw [Nizk.epsQzk]
  simp only [div_eq_mul_inv]
  generalize (U : ℝ≥0∞) = U at *
  calc _ ≤ U * 4 * (2 ^ 1198)⁻¹ + 5 * (U * (2 ^ 19)⁻¹) * (2 ^ num(digestBits / 2 - 16))⁻¹ := by gcongr
    _ = U * (4 * (2 ^ 1198)⁻¹ + 5 * ((2 ^ 19)⁻¹ * (2 ^ num(digestBits / 2 - 16))⁻¹)) := by ring
    _ ≤ U * ((2 ^ num(digestBits / 2 + 3))⁻¹ + 5 * (2 ^ num(digestBits / 2 + 3))⁻¹) := by rw [e]; gcongr
    _ = U * (6 * (2 ^ num(digestBits / 2 + 3))⁻¹) := by ring
    _ ≤ _ := by gcongr

/-- A session bound `2^-b + 65·epsQzk`, and the bounds on claims. -/
structure Setting.QSimHyp (T : Setting C N) (b c cv : ℕ) (ε : ℕ → ℝ≥0∞) : Prop where
  coins : T.ε = Suites.epsCoins
  session : QSession (S := C.suite N) T.Good c ε
  le : ∀ B, ε B ≤ (2 ^ b)⁻¹ + 65 * Nizk.epsQzk (2 * B + c)
  claim : ClaimCore₂ C N T.Good
    fun h T => Claim.keyErr cv h + 9 * (T + 6 + P.nMain : ℕ) ^ 3 / 2 ^ num(digestBits)
  prime : 2 ^ num(fpBits) ≤ P.p
  nums : P.blindTries = 32 ∧ c ≤ 2 ^ 38 ∧ T.cvk + 4 ≤ 2 ^ 9 ∧ cv + 7 ≤ 2 ^ 10 ∧ P.nMain ≤ 40

namespace Setting.QSimHyp
variable {T : Setting C N} {b c cv : ℕ} {ε : ℕ → ℝ≥0∞} (h : T.QSimHyp b c cv ε) (M : Reg Bytes)
include h

theorem validate (pk) : ((C.seeding N).wValidate T.W pk).QBound (2 ^ 9) :=
  ((Weigh.validate_cost (a := 1) (b := 1) T.W T.costPk pk).mono_weight (by
    rintro (((_ | _ | _ | _ | _ | _) | _) | _) <;> exact le_rfl)).mono (by have := h.nums; omega)

theorem calls (qH qL qS qF) : qsimT P.nMain c (2 ^ 9) qH qL qS qF ≤
    qH + 2 ^ 9 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF := by
  obtain ⟨-, h2, -, -, h5⟩ := h.nums
  unfold qsimT; nlinarith

theorem raw : T.sch.SimCore T.sim (T.qmodel M) fun qH qL qS qF => blindLoss C N T.ε qH qS +
    (qS * ε (qH + 2 ^ 9 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF + 3 + 3 * P.nMain) +
      (Claim.keyErr cv (qH + 2 ^ 9 * qL) +
        9 * (qH + 2 ^ 9 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF + 6 + P.nMain : ℕ) ^ 3 / 2 ^ num(digestBits))) :=
  simCore_apart T.W T.Good T.β T.faithful fun _ _ _ _ _ hA h0 =>
    q_sim₂ T.Good (fun _ => rfl) h.session h.claim T.det_checkKey h.validate hA h0 (h.calls ..)

theorem sum_le (qH qL qS qF : ℕ) : blindLoss C N T.ε qH qS +
    (qS * ε (qH + 2 ^ 9 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF + 3 + 3 * P.nMain) +
      9 * (qH + 2 ^ 9 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF + 6 + P.nMain : ℕ) ^ 3 / 2 ^ num(digestBits)) ≤
    qsimFit b qH qS (qsimU qH qL qS qF) := by
  obtain ⟨h1, h2, -, -, h5⟩ := h.nums
  have c : 32 * qS * T.ε ≤ qS / 2 ^ 113 := by
    rw [h.coins, Suites.epsCoins]
    calc _ = ((32 * qS * 65536 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
          rw [div_eq_mul_inv]; push_cast; ring
      _ ≤ _ := nat_div_le (by omega)
  grw [blindLoss_le h1 _ le_rfl, h.le, mul_add, ← add_assoc]
  exact qsimFit_ge (zk_split (a := 2) (.inr rfl) (fun _ => by unfold qsimU; omega)
    (by unfold qsimU; omega)) c (by unfold qsimU; omega)

theorem tight : T.sch.SimCore T.sim (T.qmodel M) (qsimTight b) :=
  Scheme.SimCore.weaken (h.raw M) fun qH qL qS qF => by
    have := h.nums
    grw [qsimTight, ← h.sum_le, Claim.keyErr,
      Nizk.dl192_sq_le (U := qsimH qH qL) (by unfold qsimH; omega)]
    exact le_of_eq (by ring)

theorem fit : T.sch.FitCore T.sim (T.qmodel M) (badKey T.W T.Good)
    fun qH qL qS qF => qsimFit b qH qS (qsimU qH qL qS qF) := fun A qH qL qS qF hA h0 hf => by
  refine (close_apart T.W T.Good T.β T.faithful hA (q_simOf T.Good (fun _ => rfl) h.session
    T.det_checkKey h.validate (bound_apart T.β hA) (viaAdv_calls _ _ h0) (h.calls ..)
    (claimFit_closed T.W T.Good T.costPk.det h.prime _ _ (toClaim T.W) _ (fun r c e => ?_)
      (cost_midClaimant T.Good h.session h.validate (bound_apart T.β hA) (h.calls ..))
      (fits_apart T.W T.Good T.β hf (Scheme.Free.track (S := bodied T.W T.Good (midBody T.Good)) ⟨(free_typed T.W T.Good _).validate,
        (free_typed T.W T.Good _).stored, fun k t xs => ?_, (free_typed T.W T.Good _).finalize⟩ fun k t xs => ?_))))).mono
    (h.sum_le ..)
  · unfold toClaim at e
    split at e
    · cases e; assumption
    · cases e
  · refine .sample _ _ _ fun _ => ?_
    split
    exacts [(free_liftR _).map _, .pure _ _]
  · unfold testStart; split
    exacts [free_liftR _, .pure _ _]

theorem one : T.sch.SimCore T.sim (T.qmodel M) (qsimErr b) := by
  refine Scheme.SimCore.weaken (h.raw M) fun qH qL qS qF => le_trans ?_ (qsimMid_le ..)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.nums
  have he := h.le
  rw [qsimMid, Claim.keyErr, h.coins]
  have hU : qH + 2 ^ 9 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF + 2 ^ 10 = qsimU qH qL qS qF := rfl
  have s1 : qH + 65 * qS + 64 ≤ qsimU qH qL qS qF := by omega
  have s2 : 2 ^ 40 * qS + 2 ^ 10 ≤ qsimU qH qL qS qF := by omega
  have s3 : qH + 2 ^ 9 * qL + (7 + cv) * 1 ≤ qsimH qH qL := by unfold qsimH; omega
  have s4 : qsimH qH qL ≤ qsimU qH qL qS qF := by unfold qsimH; omega
  have d := Nizk.dl192_sq_le s3
  generalize qsimH qH qL = h at *
  generalize qsimU qH qL qS qF = U at *
  generalize qH + 2 ^ 9 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF = n at *
  have one : (1 : ℝ≥0∞) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have a : qS * ε (n + 3 + 3 * P.nMain) ≤ qS * (2 ^ b)⁻¹ + qS * (65 * (U / 2 ^ num(digestBits / 2))) := by
    rcases Nat.eq_zero_or_pos qS with rfl | p
    · simp
    rw [← mul_add]; gcongr
    exact (he _).trans (by gcongr; exact epsQzk_le (by omega) (by omega))
  have c3 : ((n + 6 + P.nMain : ℕ) : ℝ≥0∞) ≤ U := by exact_mod_cast (by omega : n + 6 + P.nMain ≤ U)
  have c4 : (h : ℝ≥0∞) ^ 3 ≤ U ^ 3 := by gcongr
  have k1 : (65 : ℝ≥0∞) * (2 ^ num(digestBits / 2))⁻¹ ≤ (2 ^ num(digestBits / 2 - 8))⁻¹ := two_pow_inv_le _ 8 (by norm_num) rfl
  have k2 : (2097152 : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ (2 ^ num(digestBits / 2 - 8))⁻¹ := two_pow_inv_le _ num(264 - digestBits / 2) (by norm_num) rfl
  have k0 : ((2 : ℝ≥0∞) ^ num(digestBits / 2 - 9))⁻¹ = 2 * (2 ^ num(digestBits / 2 - 8))⁻¹ := by
    rw [pow_succ' _ num(digestBits / 2 - 9), ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have k3 : (4 : ℝ≥0∞) * (2 ^ num(digestBits / 2 - 8))⁻¹ ≤ (2 ^ num(digestBits / 2 - 10))⁻¹ := two_pow_inv_le _ 2 (by norm_num) rfl
  have k4 : (9 : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹ ≤ (2 ^ num(digestBits - 13))⁻¹ := two_pow_inv_le _ 13 (by norm_num) rfl
  have k5 : (2 : ℝ≥0∞) * (2 ^ num(digestBits - 13))⁻¹ ≤ (2 ^ num(digestBits - 14))⁻¹ := two_pow_inv_le _ 1 (by norm_num) rfl
  grw [blindLoss_le h1 _ s1, a, d, c3, c4]
  simp only [div_eq_mul_inv, Suites.epsCoins, k0]
  clear a c3 c4 d
  generalize (U : ℝ≥0∞) = U at *
  generalize (qS : ℝ≥0∞) = qS at *
  calc _ = qS * (2 ^ b)⁻¹ + 34 * h ^ 2 * (2 ^ num(level))⁻¹ + (qS * U * (2 * (2 ^ num(digestBits / 2 - 8))⁻¹) +
        qS * 1 * (2097152 * (2 ^ 256)⁻¹) + qS * U * (65 * (2 ^ num(digestBits / 2))⁻¹)) +
        U ^ 3 * ((2 ^ num(digestBits - 13))⁻¹ + 9 * (2 ^ num(digestBits))⁻¹) := by ring
    _ ≤ qS * (2 ^ b)⁻¹ + 34 * h ^ 2 * (2 ^ num(level))⁻¹ + (qS * U * (2 * (2 ^ num(digestBits / 2 - 8))⁻¹) +
        qS * U * (2 ^ num(digestBits / 2 - 8))⁻¹ + qS * U * (2 ^ num(digestBits / 2 - 8))⁻¹) + U ^ 3 * ((2 ^ num(digestBits - 13))⁻¹ + (2 ^ num(digestBits - 13))⁻¹) := by gcongr
    _ = qS * (2 ^ b)⁻¹ + 34 * h ^ 2 * (2 ^ num(level))⁻¹ + qS * U * (4 * (2 ^ num(digestBits / 2 - 8))⁻¹) +
        U ^ 3 * (2 * (2 ^ num(digestBits - 13))⁻¹) := by ring
    _ ≤ _ := by gcongr

end Setting.QSimHyp

theorem tries_q {S : Suite} {zk u u₂ b : ℕ} {e : ℝ≥0∞} (hu : S.Tries u b) (hz : 116 ≤ zk)
    (hb : b ≤ 116) (h₂ : 2 * u₂ + 2 ≤ u) (ht : S.P.blindTries = 32) :
    geo (S.failMax 0 + (epsZkCl zk 0 + u₂ / 2 ^ 116) + ((2 ^ zk)⁻¹ + e + u₂ / 2 ^ 116))
      S.P.blindTries * (u / 2 ^ 116 + 2 * e) ≤ (2 ^ b)⁻¹ + 65 * e := by
  set κ := geo _ S.P.blindTries
  have hκ : κ ≤ 32 := (geo_le _ _).trans (by rw [ht]; simp)
  have fin : ∀ x, κ * (u / 2 ^ 116) ≤ x → κ * (u / 2 ^ 116 + 2 * e) ≤ x + 64 * e := fun x a => by
    rw [mul_add]; gcongr ?_ + ?_
    grw [hκ]; exact le_of_eq (by ring)
  have e65 : 64 * e ≤ 65 * e := by gcongr; norm_num
  rcases hu with hu | ⟨f, k, hf, h1, h2, h3, -⟩
  · refine (fin _ ?_).trans (add_le_add le_rfl e65)
    rw [← div_116 hb, ← mul_div_assoc]; gcongr
    rw [ht] at hu
    exact (mul_le_mul_left hκ _).trans (by exact_mod_cast hu)
  have hk : 1000 ≤ k := by nlinarith [Nat.zero_le (f * k)]
  have hu : u ≤ 2 ^ 100 := by
    have : 2 ^ (116 - b) ≤ 2 ^ 100 := Nat.pow_le_pow_right two_pos (by omega)
    nlinarith
  have small : ∀ n : ℕ, n * 2000 ≤ 2 ^ 116 → (n : ℝ≥0∞) / 2 ^ 116 ≤ 1 / 2000 := fun n hn => by
    rw [ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast hn
  by_cases he : e ≤ 1 / 2000
  swap
  · refine (fin e ?_).trans (le_add_left (le_of_eq (by ring)))
    refine le_trans ?_ ((small (32 * u) (by omega)).trans (le_of_not_ge he))
    rw [Nat.cast_mul, mul_div_assoc]; gcongr; exact_mod_cast hκ
  have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ 1 / 2 ^ 116 := by
    rw [one_div]; exact ENNReal.inv_le_inv.2 (by gcongr; norm_num)
  have z' : ((4 * 0 + 3 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits) ≤ 3 / 2 ^ 116 := by gcongr <;> norm_num
  have r : epsZkCl zk 0 + u₂ / 2 ^ 116 + ((2 ^ zk)⁻¹ + e + u₂ / 2 ^ 116) ≤ 1 / 1000 :=
    calc _ ≤ 1 / 2 ^ 116 + 3 / 2 ^ 116 + u₂ / 2 ^ 116 + (1 / 2 ^ 116 + e + u₂ / 2 ^ 116) := by
          unfold epsZkCl; gcongr
      _ = ((2 * u₂ + 5 : ℕ) : ℝ≥0∞) / 2 ^ 116 + e := by
          simp only [div_eq_mul_inv]; push_cast; ring
      _ ≤ 1 / 2000 + 1 / 2000 := add_le_add (small _ (by omega)) he
      _ = _ := by
          rw [← ENNReal.add_div, ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]
          norm_num
  have hκ' : κ ≤ k / 1000 := by
    refine (geo_mono ((add_assoc ..).trans_le (add_le_add (failMax_le hf (Nat.zero_le _)) r)) _).trans
      (geo_le_of ?_ _)
    rw [← ENNReal.add_div, ENNReal.le_div_iff_mul_le (by simp) (by simp), add_mul, one_mul,
      mul_assoc, ENNReal.div_mul_cancel (by simp) (by simp), ← ENNReal.mul_le_mul_iff_right
      (a := 1000) (by simp) (by simp), mul_add, ← mul_assoc,
      ENNReal.mul_div_cancel (by simp) (by simp)]
    exact_mod_cast (by omega : 1000 * 1000 + (f + 1) * k ≤ 1000 * k)
  refine (fin _ ?_).trans (add_le_add le_rfl e65)
  rw [← div_116 hb, ← mul_div_assoc]; gcongr
  refine (mul_le_mul_left hκ' _).trans ?_
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp) (by simp), mul_comm _ (1000 : ℝ≥0∞)]
  exact_mod_cast h2

theorem Setting.qsimHyp (T : Setting C N) {X : (C.suite N).cl.Sim} {code}
    {cp cvk cv zk u₁ u₂ b : ℕ} {εpk x y} (hε : T.ε = Suites.epsCoins)
    (h : (C.suite N).ClientHyp X T.Good cp cvk (epsZkCl zk) εpk (u₁ / 2 ^ 116) (u₂ / 2 ^ 116) x y)
    (hZ : X.QZK code (fun _ _ _ => True) cp fun n => (2 ^ zk)⁻¹ + Nizk.epsQzk n)
    (hst : X.Steady code) (hc : ClaimCore₂ C N T.Good
      fun h T => Claim.keyErr cv h + 9 * (T + 6 + P.nMain : ℕ) ^ 3 / 2 ^ num(digestBits))
    (hu : (C.suite N).Tries (u₁ + u₂ + 1 + u₂ + 1) b)
    (hn : 116 ≤ zk ∧ b ≤ 116 ∧ P.blindTries = 32 ∧
      32 * cp ≤ 2 ^ 38 ∧ T.cvk + 4 ≤ 2 ^ 9 ∧ cv + 7 ≤ 2 ^ 10 ∧ P.nMain ≤ 40) (hp : 2 ^ num(fpBits) ≤ P.p) :
    ∃ c ε, T.QSimHyp b c cv ε := by
  obtain ⟨hz, hb, h1, h2, hn⟩ := hn
  obtain ⟨_, hC⟩ := h.clCosts
  have h1' : (C.suite N).P.blindTries = 32 := h1
  refine ⟨_, _, hε, qSession_geo hZ h.zk hst h.view h.short hC, fun B => ?_, hc, hp,
    h1, h1' ▸ h2, hn⟩
  refine le_trans ?_ (tries_q hu hz hb (u₂ := u₂) (by omega) h1')
  gcongr _ * ?_
  have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ (2 ^ 116)⁻¹ := ENNReal.inv_le_inv.2 (by gcongr; norm_num)
  grw [z]
  simp only [div_eq_mul_inv]
  push_cast
  exact le_of_eq (by ring)

end Final

namespace Suites
open Final

/-- A session is simulated within `2^-bits`. -/
protected abbrev _root_.Sylvanite.SuiteId.qsimBits (s : SuiteId) : ℕ := s.simBits

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.qsimHyp (s : SuiteId) : ∃ c ε, s.setting.QSimHyp s.qsimBits c s.key.cv ε :=
  s.setting.qsimHyp rfl s.client (s.cl_qzk _) (Nizk.Hvzk.sysSim_steady _ _)
    (Quantum.Claim.claimCore₂_closed s.keyOk s.good (by cases s <;> decide +kernel)) s.simTries
    (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)

protected theorem _root_.Sylvanite.SuiteId.q_simTight (s : SuiteId) (M) :
    s.setting.sch.SimCore s.setting.sim (s.setting.qmodel M) (qsimTight s.qsimBits) :=
  by obtain ⟨_, _, h⟩ := s.qsimHyp; exact h.tight M

protected theorem _root_.Sylvanite.SuiteId.q_simFit (s : SuiteId) (M) : s.setting.sch.FitCore s.setting.sim (s.setting.qmodel M)
    (badKey s.setting.W s.setting.Good) fun qH qL qS qF => qsimFit s.qsimBits qH qS (qsimU qH qL qS qF) :=
  by obtain ⟨_, _, h⟩ := s.qsimHyp; exact h.fit M

protected theorem _root_.Sylvanite.SuiteId.q_simCore (s : SuiteId) (M) :
    s.setting.sch.SimCore s.setting.sim (s.setting.qmodel M) (qsimErr s.qsimBits) :=
  by obtain ⟨_, _, h⟩ := s.qsimHyp; exact h.one M

end Suites
end Sylvanite
