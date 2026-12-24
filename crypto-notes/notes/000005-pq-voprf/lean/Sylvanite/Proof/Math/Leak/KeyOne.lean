import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Leak.KeyQrom
import Sylvanite.Proof.Math.Quantum.OneSuites
import Sylvanite.Proof.Math.Leak.KeyApart
import Sylvanite.Proof.Math.Leak.KeyFail
import Sylvanite.Proof.Math.Final.OmuSuites
import Sylvanite.Proof.Math.Live.Rates
/-! The one-key core with leakage for each suite. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk Suite Consts Seeding Final Leak Quantum

theorem tenth_fails : (1 - 1 / 10 + epsCoins : ℝ≥0∞) ≤ 901 / 1000 := by
  have a : (1 - 1 / 10 : ℝ≥0∞) ≤ 900 / 1000 := by
    rw [tsub_le_iff_right, show (1 / 10 : ℝ≥0∞) = 100 / 1000 by
      rw [ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]; norm_num,
      ENNReal.div_add_div_same, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  have b : epsCoins ≤ 1 / 1000 :=
    (Live.mul_inv_pow_le (b := 10) (by norm_num)).trans (by rw [one_div]; exact ENNReal.inv_le_inv.2 (by norm_num))
  exact (add_le_add a b).trans_eq (by rw [ENNReal.div_add_div_same]; norm_num)

theorem half_fails {a : ℕ} (h : 501 ≤ a) : (1 - a / 1000 + epsCoins : ℝ≥0∞) ≤ 1 / 2 := by
  have c : (1 - a / 1000 : ℝ≥0∞) ≤ 499 / 1000 := by
    rw [tsub_le_iff_right, ENNReal.div_add_div_same, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast (by omega : 1 * 1000 ≤ 499 + a)
  have b : epsCoins ≤ 1 / 1000 :=
    (Live.mul_inv_pow_le (b := 10) (by norm_num)).trans (by rw [one_div]; exact ENNReal.inv_le_inv.2 (by norm_num))
  refine (add_le_add c b).trans_eq ?_
  rw [ENNReal.div_add_div_same, ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]
  norm_num

/-- The forger against the parties without leakage. -/
protected noncomputable abbrev _root_.Sylvanite.SuiteId.redKey (s : SuiteId)
    {M : Model (TQ s.C (proofs s.C.hashes s.cl s.key)) (TR s.C (proofs s.C.hashes s.cl s.key))}
    (A : Scheme.OneAdv M Shown) : Scheme.OneAdv M ℕ :=
  redKey (shows s.C.hashes s.cl s.key) s.setting.W (keptShown s.C s.cl s.key) A

protected theorem _root_.Sylvanite.SuiteId.redKey_bounded (s : SuiteId)
    {M : Model (TQ s.C (proofs s.C.hashes s.cl s.key)) (TR s.C (proofs s.C.hashes s.cl s.key))}
    {A : Scheme.OneAdv M Shown} {qH qE qV : ℕ} (h : A.Bounded qH qE qV) :
    (s.redKey A).Bounded (qH + qV + (2 ^ 41 - 5)) qE qV := fun k => by
  have b := redKey_bounded (W := s.setting.W) s.keyShows (qb_attempt s.setting) h k
  have c : s.P.keyTries * (s.setting.cpk + 2 + 2) + 11 ≤ 2 ^ 41 - 5 :=
    show s.P.keyTries * (s.key.cp + 2 + 2) + 11 ≤ _ by cases s <;> decide +kernel
  exact ⟨b.1.mono (by omega), b.2⟩

protected theorem _root_.Sylvanite.SuiteId.failBase (s : SuiteId) : (1 - 1 / 10 + s.setting.ε) ^ 4096 ≤ (901 / 1000) ^ 4096 :=
  pow_le_pow_left' (show 1 - 1 / 10 + epsCoins ≤ _ from tenth_fails) 4096

protected theorem _root_.Sylvanite.SuiteId.farEnough (s : SuiteId) : 4096 * (s.setting.cpk + 1) ≤ 2 ^ 45 :=
  show 4096 * (s.key.cp + 1) ≤ _ by cases s <;> decide +kernel

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.typed_one (s : SuiteId) {A : Scheme.OneAdv s.setting.model ℕ} {qH qE qV T : ℕ} (h : A.Bounded qH qE qV)
    (hT : qH + 2 ^ 10 * qE + qV + 5 ≤ T) (t) :
    s.setting.model.run (typedOmu (cache s.setting.W t A)) true
      ≤ s.nums.loss * (s.oneRed t A).hard 1
        + s.nums.loss * T / 2 ^ num(level) + T ^ 2 / 2 ^ num(digestBits - 4) + 1 / 2 ^ 200 := by
  have cv : s.setting.cv + 1 ≤ 2 ^ 9 := show s.cl.cv + 1 ≤ 2 ^ 9 by cases s <;> decide +kernel
  have := Nat.mul_le_mul_right qE cv
  exact ((typed_le s.setting t h).trans (add_le_add (s.omu _ (s.setting.one_le t h).2) le_rfl)).trans
      (omu_tight s.seeded (s.oneRed t A) s.nums KeyCfg.card_digest KeyCfg.card_digest (by omega))

protected theorem _root_.Sylvanite.SuiteId.leak_one (s : SuiteId) (hr : s.suite.KeyRate (2 ^ 45) (1 / 10))
    {A : Scheme.OneAdv s.setting.model Shown} {qH qE qV U : ℕ} (h : A.Bounded qH qE qV)
    (hU : qH + 2 ^ 10 * qE + 2 * qV + 2 ^ 41 ≤ U) (t) :
    (typed s.setting.W (parties (shows s.C.hashes s.cl s.key) s.setting.W) s.setting.Good).fresh.omuAdv (Scheme.one A)
      ≤ (s.nums.loss + 1 : ℕ) * (s.oneRed t (s.redKey A)).hard 1
        + (s.nums.loss + 1 : ℕ) * U / 2 ^ num(level) + U ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 ∧
    (s.oneRed t (s.redKey A)).redPrf.QBound ((s.points + s.P.nMain) * qE + qV + 1) := by
  have hb := s.redKey_bounded h
  have hT : qH + qV + (2 ^ 41 - 5) + 2 ^ 10 * qE + qV + 5 ≤ U := by omega
  have a := one_le_rom s.setting s.keyShows s.keyTries256
    ((s.setting.allFail_le hr s.farEnough).trans s.failBase) t h (q := U) (by omega)
  have b := closed_leak (show s.nums.loss ≤ 2 ^ 13 by cases s <;> decide) (by omega) (s.typed_one hb hT t)
  refine ⟨le_trans (le_trans (le_of_eq ?_) (a.trans (le_of_eq ?_))) b, (s.one hb hT t).2⟩
  all_goals with_reducible rfl

protected theorem _root_.Sylvanite.SuiteId.tenth (s : SuiteId) : s.suite.KeyRate (2 ^ 45) (1 / 10) := fun L h => le_trans (by
  rw [show (1 / 10 : ℝ≥0∞) = (100 : ℕ) / 1000 by
    rw [ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]; norm_num]
  gcongr; cases s <;> decide) (s.keyRateFar L h)

protected theorem _root_.Sylvanite.SuiteId.halfFails (s : SuiteId) : (1 - (s.keyRate : ℕ) / 1000 + s.setting.ε) ^ s.P.keyTries ≤ (1 / 2) ^ 256 :=
  s.keyTries256 ▸ pow_le_pow_left' (show 1 - (s.keyRate : ℕ) / 1000 + epsCoins ≤ _ from half_fails (by cases s <;> decide)) 256

protected theorem _root_.Sylvanite.SuiteId.nearEnough (s : SuiteId) : s.P.keyTries * (s.setting.cpk + 1) ≤ 2 ^ 45 :=
  show s.P.keyTries * (s.key.cp + 1) ≤ _ by cases s <;> decide +kernel

end Sylvanite.Suites
