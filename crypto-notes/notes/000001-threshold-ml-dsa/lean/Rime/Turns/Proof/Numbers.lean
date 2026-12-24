import Common.Ladder.Proof.Older
import Rime.Proof.Closed.Base
import Rime.Proof.Top
import Rime.Turns.Proof.Bound
/-! # Rime in turns: the bound with numbers -/
open Common.Hop Rime.Num
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Turns
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Model.Closed
open Rime.Masked (setting)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {form : Form} {quorum : Bool}
theorem msis_eq (D : Mat → P (Vec 5 Fq × Vec 6 Fq)) : Strong.msis D = msisAdv D :=
  (Ladder.rom_matrix fun A => D A >>= fun y => pure ((y.1, y.2) ≠ 0 ∧ A.app y.1 + y.2 = 0 ∧
    Common.size (centred y.1) ≤ 1048182 ∧ Common.size (centred y.2) ≤ 1047554)).symm
theorem flip_eq : ∀ x ∈ entriesMasked, x.2.flip = flip x.1 :=
  entries_of (P := fun x => x.2.flip = flip x.1) fun x hx _ _ _ =>
    (by decide +kernel : ∀ p ∈ rows.zip tableMasked, p.2.flip = (if p.1.dist = .uniform then ([[2683, 2448, 2276, 2158], [2341, 2016, 1790],
      [2127, 1746], [1977]].getD (p.1.t - 2) []).getD (p.1.n - p.1.t) 4000 else ([[3473, 3155, 2939, 2742], [3022, 2520, 2171], [2742, 2119],
      [2512]].getD (p.1.t - 2) []).getD (p.1.n - p.1.t) 4000)) x hx |>.trans (by unfold flip; split_ifs <;> rfl)
theorem figures : Figures := by
  have mem (j : Fin 30) : (rows[j], tableMasked[j]) ∈ entriesMasked := List.mem_flatMap.2 ⟨(rows[j], tableMasked[j]),
    List.getElem_zip (l := rows) (l' := tableMasked) (i := j) (h := j.2) ▸ List.getElem_mem _, List.mem_map.2 ⟨_, Row.self_fewer (List.getElem_mem _), rfl⟩⟩
  refine ⟨fun ρ h => ?_, flip_eq (rows[13], tableMasked[13]) (mem 13) ▸ rfl, flip_eq (rows[16], tableMasked[16]) (mem 16) ▸ rfl,
    flip_eq (rows[3], tableMasked[3]) (mem 3) ▸ rfl⟩
  obtain ⟨z, x, hx, -, -, f⟩ := entry ρ h
  have e : x.flip = flip ρ := flip_eq _ hx
  let W : World ρ.n := { Live.toyWorld ρ.n ∅ ⟨0, by have := (allowed_sizes ρ h).1; omega⟩ (fun _ _ _ _ => 0) with qS := 0 }
  obtain ⟨len, pl⟩ := Num.claims.2.2.1.2 (ρ, x) hx
  have c : #W.C < x.lam.length := len ▸ (by have := z.t.1; show #(∅ : Finset _) < ρ.t; rw [card_empty]; omega)
  exact ⟨e ▸ (pl W true (Nat.zero_le _) _ (List.getElem?_eq_getElem c)).2.2.1, e ▸ f.trans (by split_ifs <;> norm_num)⟩
theorem end_le {U : PieceSet (setting ρ W)} {i r} (A : Adversary ρ W T form quorum) (ε : ℝ) :
    selfTarget (selfTargetSolver U i r A) ^ expo ≤ endTerm U i r A ε ∨ forge (fun _ => unif _) (keyOnlyForger U i r A) ^ expo + ε ≤ endTerm U i r A ε := by
  rw [power_eq, selfTarget_eq]
  rcases min_choice (stmsisAdv (selfTargetSolver U i r A) ^ power)
    (nmaAdv (keyOnlyForger U i r A) ^ power + stockMlweAdv (keyOnlyForger U i r A) ^ power + ε) with e | e
  · exact .inl e.ge
  · refine .inr (le_trans (add_le_add ?_ le_rfl) e.ge)
    exact (Real.rpow_le_rpow (forge_nonneg _ _) (forge_le _) power_mem.1).trans
      (Real.rpow_add_le_add_rpow (nmaAdv_nonneg _) (abs_nonneg _) power_mem.1 power_mem.2)
theorem parts_nonneg {U : PieceSet (setting ρ W)} {i r strong} (A : Adversary ρ W T form quorum) {ε : ℝ} (h : 0 ≤ ε) :
    0 ≤ ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisher U i r strong A j l) ∧
    0 ≤ ∑ κ, prfAdv W.prf (prfDistinguisher U i r strong A κ) ∧ 0 ≤ 151 / 100 * (mlweAdv ρ.dist.exact (mlweDistinguisher U i r A) ^ power +
      (if weakEnd form quorum then 1 else (flip ρ : ℝ) / 1000) * endTerm U i r A ε) ∧
    0 ≤ if strong then msisAdv (msisSolver U i r A) else 0 := by
  have e : 0 ≤ endTerm U i r A ε := (end_le A ε).elim (rpow_nonneg ENNReal.toReal_nonneg _).trans
    (add_nonneg (rpow_nonneg ENNReal.toReal_nonneg _) h).trans
  refine ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _, sum_nonneg fun _ _ => abs_nonneg _, mul_nonneg (by norm_num)
    (add_nonneg (rpow_nonneg (abs_nonneg _) _) (mul_nonneg (by split_ifs <;> positivity) e)), ?_⟩
  split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
theorem run_nonneg {U : PieceSet (setting ρ W)} {i r strong} (A : Adversary ρ W T form quorum) {ε : ℝ} (h : 0 ≤ ε) :
    0 ≤ runTerms U i r strong A ε := by
  obtain ⟨a, b, c, d⟩ := parts_nonneg (U := U) (i := i) (r := r) (strong := strong) A h
  have : 0 ≤ (1001 / 1000 * W.qRun + 13 : ℝ) * ε := by positivity
  unfold runTerms; linarith
theorem exact_numbers {q N : ℕ} (S : Size (Model.Closed.size ρ q N)) (z : Sizes ρ) (c : Caps ρ W) (rate : Core.passRate (setting ρ W) = 1) {k Λ}
    (u : Nums k Λ (flip ρ)) (H : Model.Closed.Plain ρ W k Λ (flip ρ)) (few : #W.C < ρ.t) (U : PieceSet (setting ρ W)) (i) (strong)
    (A : Adversary ρ W T form quorum) : let ε := eps (Model.Closed.size ρ q N)
    exactBound U i ch strong A (Gains.counted q) N ≤ (6 + W.qRun / 2 ^ 15) * ε + ∑ l, namedRndAdv W.identity (identityForger A l) +
      ∑ r ∈ range W.qG, runTerms U i r strong A ε := by
  intro ε
  obtain ⟨ε0, ε1⟩ := S.eps
  have e0 : 0 ≤ ε := by linarith only [ε0]
  obtain ⟨n, hn⟩ : ∃ n, n = calls (setting ρ W) (work ρ) N := ⟨_, rfl⟩
  have w : Share.work ρ ≤ 8330 := (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by have := z.n; omega) (show ρ.K + 1 ≤ 245 by have := z.K; omega)).trans (by norm_num)
  have w' : work ρ ≤ 8337 := by have := z.n; unfold work; omega
  have wd : (setting ρ W).width + 1 ≤ 16 := by
    have a := (Costs.parts_length (setting ρ W)).trans z.P; have b := z.n; unfold Setting.width; change ρ.n + _ + 1 ≤ 16; omega
  have uu : Keygen.work (setting ρ W) (work ρ) ≤ 92885 := by have := Nat.pow_le_pow_left wd 2; unfold Keygen.work; omega
  have κ : width (setting ρ W) ≤ ρ.t := max_le z.t.1 few
  have κ2 : 2 ≤ width (setting ρ W) := le_max_left _ _
  have M : n ≤ 92885 * (N + 2) := hn ▸ Nat.mul_le_mul_right _ uu
  have M₂ : calls (setting ρ W) (work ρ) n ≤ 92885 * (n + 2) := Nat.mul_le_mul_right _ uu
  have κM : width (setting ρ W) * n ≤ 5 * n := Nat.mul_le_mul_right _ (κ.trans z.t.2)
  have κq : width (setting ρ W) * q ≤ ρ.t * q := Nat.mul_le_mul_right _ κ
  have n₃ : Share.mine ρ (N + 2) ≤ 8330 * (N + 2 + 2) := Nat.mul_le_mul_right _ w
  have a₃ : (work ρ + 1) * (N + 2) ≤ 8338 * (N + 2) := Nat.mul_le_mul_right _ (by omega)
  have a₄ : (Share.work ρ + 9) * (N + 2 + 2) ≤ 8339 * (N + 2 + 2) := Nat.mul_le_mul_right _ (by omega)
  have sz : Model.Closed.size ρ q N = ρ.t * q + q + 2 ^ 35 * (N + 1) + 2 ^ 86 := by unfold Model.Closed.size; ring
  have L := lin_counted q
  have L₃ := L.under (max · (width (setting ρ W))) ((work ρ + 1) * (N + 2))
  have L₄ := L₃.under (max · 2) (3 * (N + 2 + 2))
  have hf : ∀ j ≤ 2, ∀ m ≤ 2 ^ 86 + 2 * Share.mine ρ (N + 2), max (max j 2) (width (setting ρ W)) * q +
      (m + j * (3 * (N + 2 + 2)) + max j 2 * ((work ρ + 1) * (N + 2))) ≤ Model.Closed.size ρ q N := fun j hj m hm => by
    rw [max_eq_right hj, max_eq_right κ2, sz]
    have := Nat.mul_le_mul_right (3 * (N + 2 + 2)) hj; omega
  have na : W.qS * ρ.K ≤ 244 * 2 ^ 64 := (Nat.mul_le_mul c.Qs c.K).trans (by norm_num)
  obtain ⟨p0, p1, p2⟩ := expo_mem
  have i0 : 0 ≤ (W.qRun : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) e0
  have t := terms_le (T := signer ρ W T form quorum) (c := win strong) (C' := U) (ld := i) (A := A) (w := work ρ) (N := N) S L z.n c.Ni
    (by rw [sz, ← hn]; omega) (by rw [sz, ← hn]; omega) (by rw [sz, ← hn]; omega) (Y := fun r => runTerms U i r strong A ε) (fun r => run_nonneg A e0)
    (x := fun r => added ρ quorum ((Gains.counted q).under (max · (width (setting ρ W))) ((work ρ + 1) * (N + 2))) (N + 2)
      (masked U ch (weakEnd form quorum) ((down form U quorum).run (dealtStage U i r A))
        (((Gains.counted q).under (max · (width (setting ρ W))) ((work ρ + 1) * (N + 2))).under (max · 2) (3 * (N + 2 + 2))) (N + 2)) +
      if win strong = .strong then Strong.msis (msisSolver U i r A) else 0) fun r => by
    obtain ⟨k0, f0, l0, s0⟩ := parts_nonneg (U := U) (i := i) (r := r) (strong := strong) A e0
    have m := Model.Closed.masked_le S L₄ c u H U (weakEnd form quorum) ((down form U quorum).run (dealtStage U i r A)) (N + 2) hf
    have hq := hf 2 le_rfl (2 + 2 * (16 * ((480 + 1) * (W.qS * ρ.K)) + 16) + 2 * Share.mine ρ (N + 2)) (by omega)
    have e := end_pow (F := Core.Many.frame ρ W 480) S (L₄.under (max · 2) (Share.mine ρ (N + 2))) hq (end_le (U := U) (i := i) (r := r) A ε)
    have g0 : 0 ≤ (if weakEnd form quorum then 1 else (flip ρ : ℝ) / 1000) := by split_ifs <;> positivity
    have y := mul_le_mul_of_nonneg_left e g0
    dsimp only at m
    rw [rate, div_one, one_mul, Rime.mlweAt_eq, power_eq] at m
    rw [power_eq] at y
    set X := 151 / 100 * (mlweAdv ρ.dist.exact (mlweDistinguisher U i r A) ^ power +
      (if weakEnd form quorum then 1 else (flip ρ : ℝ) / 1000) * endTerm U i r A ε) with hX
    have m' := m.trans (show _ ≤ 3 * ε + X by unfold mlweDistinguisher boxStage at hX; unfold boxStage at y; linarith only [hX, y])
    have ad := added_mono (ρ := ρ) (quorum := quorum) (pos_under (pos_counted q) (max · (width (setting ρ W))) ((work ρ + 1) * (N + 2))) (N + 2) m'
    have ad' : added ρ quorum ((Gains.counted q).under (max · (width (setting ρ W))) ((work ρ + 1) * (N + 2))) (N + 2) (3 * ε + X) ≤
        9 / 2 * ε + X := by
      unfold added; split_ifs
      · rw [L₃.hideX, L₃.hideE, L₃.collide]
        have a := (pair S (m := max 2 (width (setting ρ W)) * q + ((Share.work ρ + 9) * (N + 2 + 2) + 2 * ((work ρ + 1) * (N + 2))))
          (by rw [max_eq_right κ2, sz]; omega)).2
        have b := (cnt (Q := Model.Closed.size ρ q N) (m := max 1 (width (setting ρ W)) * q + (N + 2 + 2 + 1 * ((work ρ + 1) * (N + 2)))) (a := 1)
          (by rw [max_eq_right (one_le_two.trans κ2), sz]; omega) 0 zero_le_one).2
        refine Model.Closed.flat ?_ (by linarith only [e0, l0])
        rw [mul_one_div]
        generalize max 1 (width (setting ρ W)) * q + _ = m at b ⊢
        rw [add_zero, pow_zero, div_one, one_mul] at b
        linarith only [a, b]
      · linarith only [e0]
    have ms : (if win strong = .strong then Strong.msis (msisSolver U i r A) else 0) = if strong then msisAdv (msisSolver U i r A) else 0 := by
      cases strong <;> simp [win, msis_eq]
    refine (Model.Closed.run_le S (L.under id _) z.n (show #W.C + 1 ≤ 5 by have := z.t.2; omega) c.Ni (by rw [sz, ← hn]; omega) (by simp only [id]; rw [sz, ← hn]; omega)
      (by simp only [id]; rw [sz, ← hn]; omega) (add_le_add (ad.trans ad') ms.le) (by linarith only [e0, l0, s0])).trans ?_
    have a₁ : ∑ j ∈ range (ρ.n ^ 2), ∑ l, cca W.kem ((toPair W.kem (ρ.n ^ 2) j l).run ((toKem _ (win strong) U i).run (runStage U i r A))) =
        ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisher U i r strong A j l) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (Tool.Hyb.cca_late _ _ _ _ _).symm.trans (cca_eq _ _)
    have a₂ : ∑ κ, prf W.prf (prfDistinguisher U i r strong A κ) = ∑ κ, prfAdv W.prf (prfDistinguisher U i r strong A κ) :=
      sum_congr rfl fun _ _ => prf_eq _ _
    unfold runStage at a₁; unfold prfDistinguisher runStage at a₂
    unfold runTerms prfDistinguisher runStage
    dsimp only at *
    linarith only [a₁, a₂, hX, e0]
  refine t.trans ?_
  have : ∑ l, namedRndAdv W.identity (identityForger A l) =
    ∑ l, euf W.identity ((toSigner W.identity l).run ((Shell.toEuf (signer ρ W T form quorum)).run A)) := rfl
  rw [this]; linarith only [e0]
theorem numbers_of (H : ClassicalBound) : Numbers := by
  intro ρ hρ stock W T form quorum U i fit cap strong A q N hq hN ε
  have ok : ch.Ok := ⟨by norm_num [ch], by norm_num [ch], by norm_num [ch], by norm_num [ch]⟩
  have c := (few hρ fit).2
  have ε0 : 0 ≤ ε := by unfold ε unit; positivity
  by_cases hQ : Model.Closed.size ρ q N ≤ 2 ^ 256
  · obtain ⟨z, x, hx, l, f0, f1⟩ := entry ρ hρ
    obtain ⟨len, pl⟩ := Num.claims.2.2.2.2 (ρ, x) hx
    have c' : #W.C < x.lam.length := len ▸ c
    have e : x.flip = flip ρ := flip_eq _ hx
    have P : Model.Closed.Plain ρ W (Core.Many.most ρ W * ρ.K + 1) (x.lam[#W.C]).2 x.flip := by
      have e : ((Num.order true : ℕ) : ℝ) = 4096 := by norm_num [Num.order]
      unfold Model.Closed.Plain; rw [← e]
      exact pl W true cap.sessions _ (List.getElem?_eq_getElem c')
    have most : Core.Many.most ρ W * ρ.K ≤ 5 * 244 := Nat.mul_le_mul ((min_le_left _ _).trans z.t.2) z.K
    have rate := Model.Closed.figures.2 ρ W stock
    exact (H ρ hρ W T form quorum U i fit ch ok strong A q N hq hN).trans (exact_numbers ⟨Nat.le_add_left _ _, hQ⟩ z
      ⟨z.n, z.K, cap.runs, cap.offers, cap.commits, cap.sessions, by rw [rate]; norm_num⟩ rate
      ⟨by omega, l _ (List.getElem_mem c'), e ▸ f0, e ▸ f1.trans (by split_ifs <;> norm_num)⟩ (e ▸ P) c U i strong A)
  · have ε1 : 1 ≤ ε := by
      have : (2 : ℝ) ^ 256 ≤ Model.Closed.size ρ q N := by exact_mod_cast (not_le.1 hQ).le
      show 1 ≤ eps (Model.Closed.size ρ q N); unfold eps; linarith only [this]
    have a : 0 ≤ ∑ l, namedRndAdv W.identity (identityForger A l) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have b : 0 ≤ ∑ r ∈ range W.qG, runTerms U i r strong A ε := sum_nonneg fun _ _ => run_nonneg A ε0
    have d : 0 ≤ (W.qRun : ℝ) / 2 ^ 15 * ε := by positivity
    refine (Hop.chance_le_one _ _).trans ?_
    linarith only [a, b, d, ε1]
theorem exchange_inv : Involutive exchange := fun ⟨p, c⟩ => by
  by_cases a : p = 4 ∧ 4 < c
  · obtain ⟨rfl, a⟩ := a
    simp only [exchange, a, and_self, if_true, show ¬ (15 = 4) by decide, false_and, if_false, show 0 < c - 4 by omega, Nat.sub_add_cancel a.le]
  by_cases b : p = 15 ∧ 0 < c
  · obtain ⟨rfl, b⟩ := b
    simp only [exchange, b, and_self, if_true, show ¬ (15 = 4) by decide, false_and, if_false, show 4 < c + 4 by omega, Nat.add_sub_cancel]
  simp only [exchange, a, b, if_false]
theorem purposes : Purposes := fun F => by
  refine ⟨fun K p lab h => ?_, fun K u h => ?_, fun D => ?_⟩
  · funext j
    have : j.val < 80 := by omega
    simp only [B.take, B.slice, zero_add, dif_pos this, Prf.use, renamed, exchange, Block.cut]
    simp only [show ¬ 4 + p = 2 by omega, show ¬ 4 + p = 3 by omega, show 4 < 4 + p by omega, and_self, if_true, if_false, Nat.add_sub_cancel_left, zero_add]
  · cases u <;> first | exact (h _ _ rfl).elim | simp [Prf.use, renamed, exchange]
  · unfold prfAdv Common.prf
    refine congrArg abs (congrArg₂ (· - ·) ?_ ?_)
    · refine congrArg (fun f => Env.closed.Pr (sample (unif Key) >>= f)) (funext fun K => ?_)
      rw [Common.via_via]; congr 1; funext x; rcases x with e | x; exacts [e.elim, rfl]
    · simp only [Env.Pr, Env.closed, Env.law_fixed, Hop.fixed_aside]
      refine congrArg (fun p : PMF Prop => (p True).toReal) ?_
      refine (Hop.tables.1 _ _ _ (fun _ => Block) (fun _ => Block) (fun _ => unif Block) (fun _ => unif Block)
        (fun x : ℕ × ℕ × Dig => ((exchange (x.1, x.2.1)).1, (exchange (x.1, x.2.1)).2, x.2.2)) (fun _ v => v) _ (fun a b e => ?_)
        fun _ => PMF.map_id _).symm.trans (congrArg (lazy _ · _) ?_)
      · simp only [Prod.mk.injEq] at e
        have := exchange_inv.injective (Prod.ext e.1 e.2.1)
        simp only [Prod.mk.injEq] at this
        exact Prod.ext this.1 (Prod.ext this.2 e.2.2)
      · simp only [raise, Common.via_via]; congr 1; funext x; rcases x with e | x; exacts [e.elim, rfl]
end Rime.Turns
