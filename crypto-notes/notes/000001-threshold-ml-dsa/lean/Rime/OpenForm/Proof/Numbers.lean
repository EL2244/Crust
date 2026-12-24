import Rime.OpenForm.Proof.NumbersBox
import Rime.OpenForm.Proof.Top
import Rime.Proof.Bound.NumTop
import Rime.Proof.Bound.Wit
import Rime.Proof.Bridges.Lattice
import Rime.Proof.Bridges.Prf
import Rime.Proof.Costs.AskStream
import Rime.Proof.LateKeys.Base
/-! # The bound with numbers in the open form -/
open Common.Hop
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Tie.OpenTie.Outer
namespace Num
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Model.Closed (Size Lin eps ch lin_counted run_le terms_le heading_le cnt rate_le sub)
open Rime.Open (setting signer)
variable {ℓ : Line} {W : World ℓ.n} (c : Win) (U : PieceSet (setting ℓ W)) (i : Fin ℓ.n) (B : Inner ℓ W)
def size (ℓ : Line) (q N : ℕ) : ℕ := (ℓ.t + 1) * q + 2 ^ 35 * (N + 1) + 2 ^ 86
theorem msis_eq (D : Mat → P (Vec 5 Fq × Vec 6 Fq)) : Strong.msis D = msisAdv D :=
  (Ladder.rom_matrix fun A => D A >>= fun y => pure ((y.1, y.2) ≠ 0 ∧ A.app y.1 + y.2 = 0 ∧
    Common.size (centred y.1) ≤ 1048182 ∧ Common.size (centred y.2) ≤ 1047554)).symm
/-- The terms of a run that the sessions and the ideal box leave. -/
def boxTerms (r : ℕ) (ε : ℝ) : ℝ := 3 * ε + streamsAdv W.prf (streamsDistinguisher c U i r B)
  + (if c = .weak then 0 else ∑ j : Sess.Signers W, namedRndAdv W.identity (sessionForger U i r B j))
  + (if c = .strong then msisAdv (msisSolver U i r B) else 0)
  + (148 / 100 * mlweAdv ℓ.dist.exact (mlweDistinguisher c U i r B) ^ power + endFactor c * endTerm U i r B ε + ε) / Core.passRate (setting ℓ W)
theorem rate_nonneg (G : Setting) : 0 ≤ Core.passRate G := by
  unfold Core.passRate; split_ifs; exacts [zero_le_one, ENNReal.toReal_nonneg]
theorem endTerm_nonneg (r) {ε : ℝ} (h : 0 ≤ ε) : 0 ≤ endTerm U i r B ε :=
  le_min (rpow_nonneg ENNReal.toReal_nonneg _) (add_nonneg (add_nonneg (rpow_nonneg (nmaAdv_nonneg _) _) (rpow_nonneg (abs_nonneg _) _)) h)
theorem boxTerms_nonneg (r) {ε : ℝ} (h : 0 ≤ ε) : 0 ≤ boxTerms c U i B r ε := by
  have a : 0 ≤ endFactor c := by unfold endFactor; split_ifs <;> norm_num
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (by linarith only [h]) (abs_nonneg _)) ?_) ?_) (div_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (rpow_nonneg (abs_nonneg _) _)) (mul_nonneg a (endTerm_nonneg U i B r h))) h) (rate_nonneg _))
  · split_ifs; exacts [le_rfl, sum_nonneg fun _ _ => ENNReal.toReal_nonneg]
  · split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
def keyTerms (r : ℕ) : ℝ := ∑ j ∈ range (ℓ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisher c U i r B j l)
  + ∑ κ : HiddenKey (setting ℓ W), prfAdv W.prf (prfDistinguisher c U i r B κ)
theorem keyTerms_nonneg (r) : 0 ≤ keyTerms c U i B r :=
  add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
theorem runTerms_eq (r ε) : runTerms c U i r B ε = boxTerms c U i B r ε + keyTerms c U i B r + (1001 / 1000 * W.qRun + 8) * ε := by
  unfold runTerms boxTerms keyTerms; ring
theorem runTerms_nonneg (r) {ε : ℝ} (h : 0 ≤ ε) : 0 ≤ runTerms c U i r B ε := by
  rw [runTerms_eq]; exact add_nonneg (add_nonneg (boxTerms_nonneg c U i B r h) (keyTerms_nonneg c U i B r)) (by positivity)
theorem identityTerms_nonneg : 0 ≤ identityTerms B := sum_nonneg fun _ _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
theorem end_cases (r ε) : selfTarget (selfTargetSolver U i r B) ^ power ≤ endTerm U i r B ε ∨
    forge (fun _ => unif _) (keyOnlyForger U i r B) ^ power + ε ≤ endTerm U i r B ε := by
  rw [selfTarget_eq]
  rcases min_choice (stmsisAdv (selfTargetSolver U i r B) ^ power)
    (nmaAdv (keyOnlyForger U i r B) ^ power + stockMlweAdv (keyOnlyForger U i r B) ^ power + ε) with e | e
  · exact .inl e.ge
  · refine .inr (le_trans (add_le_add ?_ le_rfl) e.ge)
    exact (rpow_le_rpow (forge_nonneg _ _) (forge_le _) power_mem.1).trans (sub (nmaAdv_nonneg _) (abs_nonneg _) power_mem.1 power_mem.2.1)

theorem both_le {q N : ℕ} (S : Size (size ℓ q N)) (z : Sizes ℓ) (cap : Capped W) (hP : 1 ≤ 1 / Core.passRate (setting ℓ W)) {Λ flip}
    (u : Nums Λ flip) (H : Plain ℓ W Λ flip) (few : #W.C < ℓ.t) :
    let n := calls (setting ℓ W) (Sess.work ℓ) (2 * N)
    zero W (Gains.counted q) N + Wide.hidden (Gains.counted q) (30 * n) (Wide.whole _ (Sess.work ℓ) U i (opened U ch) c B (Gains.counted q) (2 * N) +
      Whole.heading ((Wide.toMat _).run B) ((Gains.counted q).under (· + 1) 0) (2 * n)) ≤ partyTerms c U i B (eps (size ℓ q N)) := by
  intro n
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps (size ℓ q N) := by linarith only [ε0]
  have w : Sess.work ℓ ≤ 8330 := by have := z.n; have := z.K; unfold Sess.work; omega
  have wd : (setting ℓ W).width + 1 ≤ 16 := by
    have a := (Costs.parts_length (setting ℓ W)).trans z.P; have b := z.n; unfold Setting.width; change ℓ.n + _ + 1 ≤ 16; omega
  have uu : work (setting ℓ W) (Sess.work ℓ) ≤ 92850 := by have := Nat.pow_le_pow_left wd 2; unfold work; omega
  have κ : width (setting ℓ W) ≤ ℓ.t := max_le z.t.1 few
  have κ2 : 2 ≤ width (setting ℓ W) := le_max_left _ _
  have M : n ≤ 92850 * (2 * N + 2) := Nat.mul_le_mul_right _ uu
  have M₀ : calls (setting ℓ W) (Sess.work ℓ) N ≤ 92850 * (N + 2) := Nat.mul_le_mul_right _ uu
  have M₂ : calls (setting ℓ W) (Sess.work ℓ) n ≤ 92850 * (n + 2) := Nat.mul_le_mul_right _ uu
  have κM : width (setting ℓ W) * n ≤ 5 * n := Nat.mul_le_mul_right _ (κ.trans z.t.2)
  have κq : width (setting ℓ W) * q ≤ ℓ.t * q := Nat.mul_le_mul_right _ κ
  have tq : 2 * q ≤ ℓ.t * q := Nat.mul_le_mul_right _ z.t.1
  have n₃ : Sess.work ℓ * (2 * N + 2 + 2) ≤ 8330 * (2 * N + 2 + 2) := Nat.mul_le_mul_right _ w
  have a₃ : (Sess.work ℓ + 1) * (2 * N + 2) ≤ 8331 * (2 * N + 2) := Nat.mul_le_mul_right _ (by omega)
  have sz : size ℓ q N = ℓ.t * q + q + 2 ^ 35 * (N + 1) + 2 ^ 86 := by unfold size; ring
  have c₁ : 2 ^ 17 * n ≤ size ℓ q N := by omega
  have c₂ : (1 + 1) * q + (n + 1 * 0) ≤ size ℓ q N := by omega
  have c₃ : (1 + 1) * q + (calls (setting ℓ W) (Sess.work ℓ) n + 1 * n + 1 * 0) ≤ size ℓ q N := by omega
  have c₄ : (width (setting ℓ W) + 1) * q + (calls (setting ℓ W) (Sess.work ℓ) n + width (setting ℓ W) * n + width (setting ℓ W) * 0) ≤ size ℓ q N := by
    rw [add_mul]; omega
  have c₅ : (1 + 1) * q + (2 * n + 1 * 0) ≤ size ℓ q N := by omega
  have L := lin_counted q
  have L₁ := L.under (· + 1) 0
  have L₃ := L.under (max · (width (setting ℓ W))) ((Sess.work ℓ + 1) * (2 * N + 2))
  have hf : ∀ j ≤ 2, ∀ m ≤ 2 ^ 86 + 2 * (Sess.work ℓ * (2 * N + 2 + 2)),
      max j (width (setting ℓ W)) * q + (m + j * ((Sess.work ℓ + 1) * (2 * N + 2))) ≤ size ℓ q N := fun j hj m hm => by
    rw [max_eq_right (hj.trans κ2), sz]
    have := Nat.mul_le_mul_right ((Sess.work ℓ + 1) * (2 * N + 2)) hj; omega
  have na : W.qS * ℓ.K ≤ 125 * 2 ^ 64 := (Nat.mul_le_mul cap.sessions z.K).trans (by norm_num)
  have g0 : 0 ≤ (if decide (c = .weak) then 1 else (flip : ℝ) / 1000) := by split_ifs <;> positivity
  have hl : 148 / 100 * (if decide (c = .weak) then 1 else (flip : ℝ) / 1000) ≤ endFactor c := by
    have : (flip : ℝ) ≤ 3484 := by exact_mod_cast u.hi
    unfold endFactor; simp only [decide_eq_true_eq]; split_ifs <;> linarith only [this]
  have box (r : ℕ) : opened U ch (c = .weak) (dealtStage U i r B) ((Gains.counted q).under (max · (width (setting ℓ W)))
      ((Sess.work ℓ + 1) * (2 * N + 2))) (2 * N + 2) + (if c = .strong then Strong.msis (msisSolver U i r B) else 0) ≤
      boxTerms c U i B r (eps (size ℓ q N)) := by
    have m := opened_le S L₃ z cap hP u H U (c = .weak) (dealtStage U i r B) (2 * N + 2) hf
    have hq := hf 2 le_rfl (2 + 2 * (16 * ((480 + 1) * (W.qS * ℓ.K)) + 16) + 2 * (Sess.work ℓ * (2 * N + 2 + 2))) (by omega)
    have e := end_pow (F := frame ℓ W) S (L₃.under (max · 2) (Sess.work ℓ * (2 * N + 2 + 2))) hq (end_cases U i B r _)
    have e0 := rpow_nonneg (Model.Closed.end_nonneg (F := frame ℓ W) (D := boxStage U i r B) S
      (L₃.under (max · 2) (Sess.work ℓ * (2 * N + 2 + 2))) hq) power
    have y := mul_le_mul hl e e0 ((mul_nonneg (by norm_num) g0).trans hl)
    rw [msis_eq]
    refine (add_le_add m le_rfl).trans ?_
    rw [← (Costs.streamsCut ℓ W _).1, mlweAt_eq, one_div_mul_eq_div, mul_add, ← mul_assoc]
    have d := div_le_div_of_nonneg_right (add_le_add (add_le_add (le_refl (148 / 100 * mlweAdv ℓ.dist.exact (mlweDistinguisher c U i r B) ^ power)) y)
      (le_refl (eps (size ℓ q N)))) (rate_nonneg (setting ℓ W))
    unfold boxTerms
    rw [add_right_comm]
    refine add_le_add (le_of_eq ?_) d
    simp only [decide_eq_true_eq]; rfl
  have t := terms_le (T := signer ℓ W) (c := c) (C' := U) (ld := i) (A := keyStage B) (w := Sess.work ℓ) (N := 2 * N) S L₁ z.n cap.runs c₁ c₂ c₃
    (x := fun r => opened U ch (c = .weak) (dealtStage U i r B) ((Gains.counted q).under (max · (width (setting ℓ W)))
      ((Sess.work ℓ + 1) * (2 * N + 2))) (2 * N + 2) + (if c = .strong then Strong.msis (msisSolver U i r B) else 0))
    (Y := fun r => runTerms c U i r B (eps (size ℓ q N))) (fun r => runTerms_nonneg c U i B r ε)
    fun r => (run_le S (L₁.under id n) z.n (show #W.C + 1 ≤ 5 by have := z.t.2; omega) cap.runs c₁ c₃ c₄ (box r)
      (boxTerms_nonneg c U i B r ε)).trans (le_of_eq (by
        rw [runTerms_eq, add_assoc (boxTerms ..)]
        refine congrArg₂ _ (congrArg₂ _ rfl (congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_) (sum_congr rfl fun _ _ => prf_eq _ _))) rfl
        exact (Tool.Hyb.cca_late _ _ _ _ _).symm.trans (cca_eq _ _)))
  have hd := heading_le (A := keyStage B) S L₁ z.n (n := 2 * n) c₅
  have z₀ : zero W (Gains.counted q) N ≤ eps (size ℓ q N) := by
    unfold zero; rw [L.search]
    exact max_le ε ((cnt (a := 1) (show 1 * q + _ ≤ size ℓ q N by rw [sz]; omega) 0 zero_le_one).2.trans (by norm_num))
  have hh : ((1 * q + 30 * n : ℕ) : ℝ) * (1 / 2 ^ 1400) ≤ 1 / 2 ^ 1144 * eps (size ℓ q N) :=
    (cnt (a := 1) (show 1 * q + 30 * n ≤ size ℓ q N by rw [sz]; omega) 1144 zero_le_one).2
  have id₁ : ∑ j, euf W.identity (identityForger B j) + ∑ j, euf W.identity (identityForgerHeads B j) = identityTerms B := sum_add_distrib.symm
  have i0 : 0 ≤ (W.qRun : ℝ) * eps (size ℓ q N) := mul_nonneg (Nat.cast_nonneg _) ε
  have s0 : 0 ≤ ∑ r ∈ range W.qG, runTerms c U i r B (eps (size ℓ q N)) := sum_nonneg fun r _ => runTerms_nonneg c U i B r ε
  unfold identityForger identityForgerHeads at id₁
  unfold Wide.hidden Wide.whole partyTerms
  simp only [L.hideX, L.hideE]
  refine (add_le_add z₀ (Model.Closed.flat (y := (84 + W.qRun / 2 ^ 15) * eps (size ℓ q N) + identityTerms B + _) ?_ (add_nonneg (add_nonneg
    (by linarith only [ε, i0]) (identityTerms_nonneg B)) s0))).trans (le_of_eq (by ring))
  unfold keyStage at t hd id₁
  unfold dealtStage msisSolver dealtStage at t
  linarith only [t, hd, hh, id₁, ε]
theorem entry : ∀ ℓ ∈ lines, Sizes ℓ ∧ ∃ x, (ℓ, x) ∈ lines.zip Rime.Num.tableOpen ∧ Nums x.high x.flip := by
  have e : lines.length = Rime.Num.tableOpen.length := by decide +kernel
  have d : ∀ p ∈ lines.zip Rime.Num.tableOpen, ((2 ≤ p.1.t ∧ p.1.t ≤ 5) ∧ p.1.n ≤ 5 ∧ p.1.K ≤ 125 ∧ p.1.n.choose (p.1.t - 1) ≤ 10) ∧
      p.2.high ≤ 1587 ∧ 1000 ≤ p.2.flip ∧ p.2.flip ≤ 3484 := by decide +kernel
  intro ℓ hℓ
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hℓ
  have hz : j < (lines.zip Rime.Num.tableOpen).length := by rw [List.length_zip, ← e, min_self]; exact hj
  have m := List.getElem_mem hz
  rw [List.getElem_zip] at m
  obtain ⟨⟨a, b, c, f⟩, g⟩ := d _ m
  exact ⟨⟨a, b, c, f⟩, _, m, g.1, g.2.1, g.2.2⟩
theorem line_le (hℓ : ℓ ∈ lines) (cap : Capped W) (few : #W.C < ℓ.t) {q N : ℕ} (hQ : size ℓ q N ≤ 2 ^ 256) {w} (A : Adversary (W := W) w) :
    atParty U i ch c A (Gains.counted q) N ≤ partyTerms c U i (direct A) (eps (size ℓ q N)) := by
  obtain ⟨z, x, hx, u⟩ := entry ℓ hℓ
  have H : Plain ℓ W x.high x.flip := by
    have e : ((Rime.Num.order true : ℕ) : ℝ) = 4096 := by norm_num [Rime.Num.order]
    unfold Plain; rw [← e]
    exact Rime.Num.claims.2.1.2 (ℓ, x) hx W true cap.sessions
  exact both_le c U i _ ⟨Nat.le_add_left _ _, hQ⟩ z cap (one_le_one_div (Bound.passes.1 ℓ hℓ W) (rate_le _)) u H few
theorem unit_le {ε : ℝ} (h : 0 ≤ ε) : ε ≤ partyTerms c U i B ε := by
  have i0 : 0 ≤ (W.qRun : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h
  have s0 : 0 ≤ ∑ r ∈ range W.qG, runTerms c U i r B ε := sum_nonneg fun r _ => runTerms_nonneg c U i B r h
  unfold partyTerms; linarith only [identityTerms_nonneg B, i0, s0, h]
end Num
open Num Classical Finset Common Rime.Bound
open Rime.Model.Closed (eps ch)
theorem numbers : Numbers := by
  intro ℓ hℓ W U i w k p cap c A q N hq hN
  have fit : Fit U i := ⟨p.honest, p.covers, p.deals, cap.runs.trans (by norm_num), p.sound⟩
  have wired : Whole.Wired w "rime/open-65/" :=
    ⟨⟨p.encodes.1.1, p.encodes.1.2.1, p.encodes.1.2.2, p.encodes.2.1, p.encodes.2.2.1⟩, p.encodes.2.2.2, p.form⟩
  have ok : ch.Ok := ⟨by norm_num [ch], by norm_num [ch], by norm_num [ch], by norm_num [ch]⟩
  have few : #W.C < ℓ.t := (card_le_card fit.sub).trans_lt (by
    have e : #U.1 = ℓ.t - 1 := U.2; have := (entry ℓ hℓ).1.t.1; change #U.1 < ℓ.t; omega)
  change _ ≤ fewestTerms c U i A (eps (size ℓ q N)) ∧ _ ≤ partyTerms c U i (direct A) (eps (size ℓ q N))
  have ε0 : 0 ≤ eps (size ℓ q N) := by unfold eps; positivity
  by_cases hQ : size ℓ q N ≤ 2 ^ 256
  · obtain ⟨b₁, b₂⟩ := claims.2.1 ℓ hℓ W U i ch fit ok k c (Gains.counted q) N p.counts w wired A ⟨q, rfl, hq⟩ hN
    exact ⟨b₂.trans (sum_le_sum fun h _ => line_le (W := counting W h) c U i hℓ ⟨cap.1, cap.2, cap.3, cap.4⟩ few hQ _),
      b₁.trans (line_le c U i hℓ cap few hQ A)⟩
  · have ε1 : 1 ≤ eps (size ℓ q N) := by
      have : (2 : ℝ) ^ 256 ≤ size ℓ q N := by exact_mod_cast (not_le.1 hQ).le
      unfold eps; linarith only [this]
    refine ⟨(Hop.chance_le_one _ _).trans (ε1.trans ?_), (Hop.chance_le_one _ _).trans (ε1.trans (unit_le c U i _ ε0))⟩
    have m : W.h ∈ univ \ W.C := mem_sdiff.2 ⟨mem_univ _, fit.honest⟩
    exact (unit_le (W := counting W W.h) c U i _ ε0).trans (single_le_sum (f := fun h => partyTerms (W := counting W h) c U i (direct (moved h A)) _)
      (fun h _ => ε0.trans (unit_le (W := counting W h) c U i _ ε0)) m)
theorem figures : Figures := ⟨⟨power_mem.2.2, power_mem.2.1⟩, fun ℓ W => ⟨fun h => if_pos (.inl h), fun _ _ _ _ _ => (Costs.streamsCut ℓ W _).2 _ _⟩⟩
end Rime.Tie.OpenTie.Outer
