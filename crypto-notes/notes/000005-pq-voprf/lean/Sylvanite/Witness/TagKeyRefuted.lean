import Sylvanite.Spec.Suite
import Meta.Num
import Sylvanite.Witness.TagKeyAvoid
import Sylvanite.Witness.TagKeySuites
import Sylvanite.Witness.ServerRefuted
import Sylvanite.Proof.Math.Final.FinalSuites
/-! One named forger beats the tagged suites without the tag key, and not the real ones. -/
open ENNReal
namespace Sylvanite.Witness.TagKey
open Final Final.Model Suites Bridge Suite
set_option maxRecDepth 8000
set_option exponentiation.threshold 800

theorem terms_le {S : Suite} [Nonempty (Fin S.P.m)] {t} (C : S.Setup) {cp cv cp' cv' ε δ φ T₀}
    (h : OmuHyp C cp cv cp' cv' ε δ φ (1 + (S.P.p : ℝ≥0∞) / 2 ^ 768) (Consts.wideMax S.P)
      (64 * Consts.wideMax S.P)) (hA : C.A.Bounded (2 ^ 84) 1 0) (ht : Avoids t C.A)
    (hL : ∀ L ∈ C.DL.support, S.Leftover T₀ L) (hO : (Fintype.card S.H.Out : ℝ≥0∞) = 2 ^ num(digestBits))
    (n : S.P.e = 1 ∧ T₀ ≤ 2 ^ 41 ∧ 2 ^ num(fpBits) ≤ S.P.p ∧ S.P.p ≤ 2 ^ num(fpBits + 6) ∧ 2 ^ 190 ≤ S.P.l ∧
      S.P.g * 2 ^ 190 ≤ S.P.p ∧ S.P.nMain = 1 ∧ S.P.nChk ≤ 64 ∧ S.P.m ≤ 5) : C.hard 1 ≤ 1 / 2 ^ 80 := by
  obtain ⟨e, n0, p1, p2, l1, g1, m1, c1, m⟩ := n
  have k : ∀ {a b : ℝ≥0∞}, a ≠ ⊤ → b ≠ ⊤ → a.toReal ≤ b.toReal → a ≤ b := fun ha hb =>
    (toReal_le_toReal ha hb).1
  have ip : (S.P.p : ℝ≥0∞)⁻¹ ≤ (2 ^ num(fpBits))⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast p1)
  have il : (S.P.l : ℝ≥0∞)⁻¹ ≤ (2 ^ 190)⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast l1)
  have w : Consts.wideMax S.P ≤ (2 ^ num(fpBits))⁻¹ + (2 ^ 768)⁻¹ := add_le_add ip le_rfl
  have gp : (S.P.g : ℝ≥0∞) * (S.P.p : ℝ≥0∞)⁻¹ ≤ (2 ^ 190)⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.div_le_iff (by simp; omega) (by simp), mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast g1
  have g2 : (S.P.g : ℝ≥0∞) ≤ 2 ^ num(fpBits - 184) := by exact_mod_cast (by omega : S.P.g ≤ 2 ^ num(fpBits - 184))
  have ch : (S.P.p : ℝ≥0∞)⁻¹ + chance S (64 * Consts.wideMax S.P) (T₀ + 2 + (2 ^ 84 + 2 * 1)) ≤ 1 / 2 ^ 96 := by
    have : ((T₀ + 2 + (2 ^ 84 + 2 * 1) : ℕ) : ℝ≥0∞) ≤ 2 ^ 85 := by exact_mod_cast (by omega)
    rw [chance, hO, Consts.wideMax, mul_assoc, mul_left_comm (S.P.g : ℝ≥0∞), mul_add (S.P.g : ℝ≥0∞)]
    grw [gp, g2, ip, this]
    refine k (by finiteness) (by finiteness) ?_
    simp (disch := finiteness) only [toReal_add, toReal_mul]
    simp; norm_num
  have p3 : (S.P.p : ℝ≥0∞) ≤ 2 ^ num(fpBits + 6) := by exact_mod_cast p2
  refine (hard_le h.spread C hA ht hL (by omega) h.key h.fold (ε := 1 / 2 ^ 90) ?_
    (ch.trans (by gcongr <;> norm_num)) ?_).trans ?_
  · grw [ch, p3, e]
    refine k (by finiteness) (by finiteness) ?_
    simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_pow]
    simp; norm_num
  · have : (S.symQueries 1 0 : ℝ≥0∞) ≤ 2 ^ 7 := by
      exact_mod_cast (by simp only [symQueries]; omega : S.symQueries 1 0 ≤ 2 ^ 7)
    rw [idealBound, hO, m1, div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp)]
    grw [il, w, ip, this]
    refine k (by finiteness) (by finiteness) ?_
    simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_pow]
    simp; norm_num
  · have : ((S.P.m + (S.P.e + 1) * S.P.m + 1 : ℕ) : ℝ≥0∞) ≤ 16 := by exact_mod_cast (by rw [e]; omega)
    grw [this]
    exact k (by finiteness) (by finiteness) (by simp; norm_num)

theorem small_sum : (35 * (1 / 2 ^ 80) + 1 / 2 ^ 100 : ℝ≥0∞) ≤ 0 + 1 / 2 ^ 70 := by
  rw [zero_add, ← toReal_le_toReal (by finiteness) (by finiteness),
    toReal_add (by finiteness) (by finiteness)]
  simp; norm_num

/-- The reductions of the claims gain at most `2^-80` from the forger. -/
protected theorem _root_.Sylvanite.SuiteId.forger_terms (s : SuiteId) (ht : s.tagged) {t₀ t₁} (ht' : t₁ ≠ t₀) (xs) : assumed (against (setup₀ s.D)
    ((red₀ s.D).omu 1 (forger s.setting t₀ t₁ xs))) ≤ 1 / 2 ^ 80 := by
  have hb := ((s.secure id).omu _ oneRequest (2 ^ 84) (forger_within _ t₀ t₁ s.clientCores
    s.small_clientsuites.card xs) Nat.one_pos rfl rfl rfl (by decide)).2.1
  have ha := avoids s.setting (s.setup ·) (tag_inj _) ht' (forger0 _ (tag_inj _) ht' xs)
    (always_of_all (client_tag _ _ _ _ _))
  change ((red₀ s.D).omu 1 (forger s.setting t₀ t₁ xs)).Bounded (2 ^ 84) 1 0 at hb
  change Avoids t₁ ((red₀ s.D).omu 1 (forger s.setting t₀ t₁ xs)) at ha
  generalize (red₀ s.D).omu 1 (forger s.setting t₀ t₁ xs) = F at *
  rw [assumed_eq s.serverCores.eta]
  exact terms_le (s.setup F) (s.omuHyp _ _) hb ha
    (leftover_startLogs (s.omuHyp F s.start).pkCosts _ 0 _ ⟨nofun, le_rfl, rfl, le_rfl⟩)
    Nizk.KeyCfg.card_digest (by cases s <;> first | exact absurd ht (by decide) | decide +kernel)

/-- TagLift hashes `t₀` for every tag. One request under `t₀` wins under `t₁`. -/
protected theorem _root_.Sylvanite.SuiteId.sep_fixedKey (s : SuiteId) (ht : s.tagged) {t₀ t₁} (ht' : t₁ ≠ t₀) : let A := forger s.setting t₀ t₁ [[]]
    Counts.Separates A ([·]) (fun _ => []) oneRequest 0 ((fixedKey s.setting t₀).omuAdv A)
      (assumed (against (setup₀ s.D) ((red₀ s.D).omu 1 A)))
      ((Live.spec s.setting).omuAdv A) := by
  obtain ⟨a, w⟩ := s.fixedKey_won ht (xs := [[]]) ht' ⟨t₀.1.2, nofun, rfl, by simp⟩
  have r := s.ready
  exact ⟨a, (zero_add _).trans_le ((Counts.half_le (by decide)).trans w), s.forger_terms ht ht' _,
    ((s.bounds.1 _ _ (2 ^ 84) a Nat.one_pos rfl rfl rfl (by decide)).trans
      ((r.server_le _).trans (add_le_add (mul_le_mul' r.loss (s.forger_terms ht ht' _)) le_rfl))).trans
      small_sum⟩

end Sylvanite.Witness.TagKey
