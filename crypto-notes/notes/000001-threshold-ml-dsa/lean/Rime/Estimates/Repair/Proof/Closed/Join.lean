import Common.Hops.Proof.On
import Rime.Estimates.Proof.Bound.SmallKey
import Rime.Estimates.Repair.Proof.Closed.Layers
import Rime.Estimates.Repair.Proof.CoverTop
import Rime.Estimates.Repair.Statement.Numbers
open Common.Hop Rime.Estimates.Num Rime.Estimates.Repair.Reductions Rime.Estimates.Repair.Wide
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Estimates.Repair.Closed
open Classical Real Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Reductions
open Rime.Model.Closed (Lin lin_counted expo expo_mem eps Size cnt)
open Rime.Estimates.Keygen (width)
open Rime.Estimates.Bound (Fit)
variable [M : Caps] {ρ : Row} {W : World ρ.n}
def load (ρ : Row) : ℕ :=
  200 * (ρ.n + ρ.n.choose (ρ.t - 1) + 1) ^ 2 + (2 * (ρ.n * (ρ.n + 1)) + 8) * (ρ.n * (ρ.n + 1) + Rest.Share.work ρ)
structure Sizes (ρ : Row) : Prop where
  (t : 2 ≤ ρ.t ∧ ρ.t ≤ 7 ∧ ρ.t < ρ.n) (n : ρ.n ≤ 10) (K : ρ.K ≤ 480)
  (two : 2 * (load ρ * load ρ) + 14 * load ρ + 700 ≤ 2 ^ honestCalls ρ) (one : 2 ^ 18 * load ρ ≤ 2 ^ honestCalls ρ) (low : 2 ^ 37 ≤ 2 ^ honestCalls ρ)
omit M in
theorem cover_le (z : Sizes ρ) {C' : PieceSet (setting ρ W)} (sub : W.C ⊆ C'.1) :
    #(cover C') ≤ hiddenSeeds ρ W ∧ 1 ≤ hiddenSeeds ρ W ∧ hiddenSeeds ρ W ≤ 56 := by
  obtain ⟨-, -, a, b⟩ := covered (setting ρ W) C' z.t.2.2 sub
  have := Nat.mul_le_mul z.n (show ρ.n + 1 ≤ 11 by have := z.n; omega)
  unfold hiddenSeeds; split_ifs with h
  · rw [b (show #W.C = ρ.t - 1 by omega)]; simp
  · exact ⟨a, by omega, by omega⟩
omit M in
theorem near_nonneg : 0 ≤ mlweFactor ρ := by unfold mlweFactor; split_ifs <;> norm_num
omit M in
theorem lead_nonneg (c) : 0 ≤ endFactor ρ c := by unfold endFactor; split_ifs; exacts [near_nonneg, by norm_num, by norm_num]
variable {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {c : Win} {B : Reductions.Inner ρ W} {a : Advantages}
theorem Covers.pos {ε : ℝ} (K : Covers C' ld c B ε a) (h : 0 ≤ ε) : 0 ≤ a.identity ∧ 0 ≤ a.repair ∧ ∀ r, 0 ≤ a.kem r ∧ 0 ≤ a.prf r ∧
    0 ≤ mlweFactor ρ * a.mlwe r ^ expo ∧ 0 ≤ endFactor ρ c * a.last r ∧ 0 ≤ if c = .strong then a.msis r else 0 := by
  refine ⟨(add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans K.identity,
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg).trans K.repair, fun r =>
    ⟨(sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans (K.kem r), (sum_nonneg fun _ _ => abs_nonneg _).trans (K.prf r),
      mul_nonneg near_nonneg (rpow_nonneg ((problem_nonneg ..).trans (K.mlwe r)) _), mul_nonneg (lead_nonneg c)
        ((K.last r).elim (rpow_nonneg ENNReal.toReal_nonneg _).trans (add_nonneg (rpow_nonneg ENNReal.toReal_nonneg _) h).trans), ?_⟩⟩
  split_ifs
  exacts [le_trans ENNReal.toReal_nonneg (K.msis r), le_rfl]
def exactSide (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (c : Win) (B : Reductions.Inner ρ W) (q N : ℕ) : ℝ :=
  let w := Rest.Share.work ρ; let n := Keygen.calls (setting ρ W) w N; let v := Gains.counted q
  Wide.hidden v (30 * n) (Wide.whole Wide.tested _ w C' ld (restFlags C' orders) c B v N +
    Whole.heading ((Wide.toMat _).run B) (v.under (· + 1) 0) (2 * n)) + Plain.zero W v N
theorem both_le {q N : ℕ} (S : Size (size ρ q N)) (z : Sizes ρ) (cap : Capped W) {k Λ flip} (u : Nums ρ k Λ flip (mlweFactor ρ))
    (H : Boxed ρ W k Λ flip) (hl : mlweFactor ρ * (if decide (c = .weak) then 1 else (flip : ℝ) / 1000) ≤ endFactor ρ c) (sub : W.C ⊆ C'.1)
    (K : Covers C' ld c B (eps (size ρ q N)) a) : exactSide C' ld c B q N ≤ side ρ W c (eps (size ρ q N)) a := by
  obtain ⟨⟨hi, hO, hT, hS⟩, hN, hG, hR⟩ := cap
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps (size ρ q N) := by linarith only [ε0]
  obtain ⟨t2, t7, tn⟩ := z.t
  have n10 := z.n
  have few : #W.C < ρ.t := (card_le_card sub).trans_lt (by have e : #C'.1 = ρ.t - 1 := C'.2; change #C'.1 < ρ.t; omega)
  obtain ⟨cv, κ1, κ2⟩ := cover_le z sub
  have w : Rest.Share.work ρ ≤ 21164 :=
    (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 44 by omega) (show ρ.K + 1 ≤ 481 by have := z.K; omega)).trans (by norm_num)
  have wd : (setting ρ W).width + 1 ≤ ρ.n + ρ.n.choose (ρ.t - 1) + 1 :=
    Nat.succ_le_succ (Nat.add_le_add_left (Bound.parts_length (setting ρ W)) _)
  have uu : Still.Keygen.work (setting ρ W) (Rest.Share.work ρ) ≤ load ρ :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wd 2)) _
  have uz : 100 * ((setting ρ W).width + 1) ^ 2 + Rest.Share.work ρ ≤ load ρ := by
    have := Nat.mul_le_mul (show 1 ≤ 2 * (ρ.n * (ρ.n + 1)) + 8 by omega)
      (show Rest.Share.work ρ ≤ ρ.n * (ρ.n + 1) + Rest.Share.work ρ by omega)
    have := Nat.pow_le_pow_left wd 2
    unfold load; omega
  have κ : width (setting ρ W) ≤ ρ.t := max_le t2 few
  have κ' : 2 ≤ width (setting ρ W) := le_max_left _ _
  have h₂ : 2 * (load ρ * load ρ * (N + 4)) + 14 * (load ρ * (N + 4)) + 700 * (N + 4) ≤ 2 ^ honestCalls ρ * (N + 4) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (N + 4) z.two)
  have h₁ : 2 ^ 18 * (load ρ * (N + 4)) ≤ 2 ^ honestCalls ρ * (N + 4) := le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (N + 4) z.one)
  have h₀ : 2 ^ 37 * (N + 4) ≤ 2 ^ honestCalls ρ * (N + 4) := Nat.mul_le_mul_right (N + 4) z.low
  have sz : size ρ q N = ρ.t * q + q + 2 ^ honestCalls ρ * (N + 4) + 2 ^ 87 := by unfold size; ring
  generalize 2 ^ honestCalls ρ * (N + 4) = E at h₂ h₁ h₀ sz
  have M₁' : Still.Keygen.calls (setting ρ W) (Rest.Share.work ρ) (2 * (N + 2)) ≤ load ρ * (2 * (N + 2) + 2) := Nat.mul_le_mul_right _ uu
  have M₁ : Still.Keygen.calls (setting ρ W) (Rest.Share.work ρ) (2 * (N + 2)) ≤ 2 * (load ρ * (N + 4)) :=
    M₁'.trans ((Nat.mul_le_mul_left _ (show _ ≤ 2 * (N + 4) by omega)).trans (le_of_eq (by ring)))
  have M₂ : Still.Keygen.calls (setting ρ W) (Rest.Share.work ρ) (Still.Keygen.calls (setting ρ W) (Rest.Share.work ρ) (2 * (N + 2))) ≤
      2 * (load ρ * load ρ * (N + 4)) := by
    refine (Nat.mul_le_mul uu (Nat.add_le_add_right M₁' 2)).trans ?_
    have := Nat.le_mul_self (load ρ)
    have e₁ : load ρ * (load ρ * (2 * (N + 2) + 2) + 2) = 2 * (load ρ * load ρ * (N + 3)) + 2 * load ρ := by ring
    have e₂ : load ρ * load ρ * (N + 4) = load ρ * load ρ * (N + 3) + load ρ * load ρ := by ring
    omega
  have M₃ : Keygen.calls (setting ρ W) (Rest.Share.work ρ) N ≤ 3 * (load ρ * (N + 4)) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 uu) (show N + 2 ≤ N + 4 by omega)).trans (le_of_eq (by ring))
  have M₄ : (100 * ((setting ρ W).width + 1) ^ 2 + Rest.Share.work ρ) * (N + 2) ≤ load ρ * (N + 4) := Nat.mul_le_mul uz (by omega)
  have n₀ : (8 * ρ.n + 16) * (N + 2) ≤ 96 * (N + 4) := Nat.mul_le_mul (by omega) (by omega)
  have κM := Nat.mul_le_mul_right (Still.Keygen.calls (setting ρ W) (Rest.Share.work ρ) (2 * (N + 2))) (κ.trans t7)
  have κn := Nat.mul_le_mul_right ((8 * ρ.n + 16) * (N + 2)) (κ.trans t7)
  have κq : width (setting ρ W) * q ≤ ρ.t * q := Nat.mul_le_mul_right _ κ
  have tq : 2 * q ≤ ρ.t * q := Nat.mul_le_mul_right _ t2
  have n₃ : Rest.Share.mine ρ (N + 2) ≤ 21164 * (N + 2 + 2) := Nat.mul_le_mul_right _ w
  have a₃ : (Rest.Share.work ρ + 1) * (N + 2) ≤ 21165 * (N + 2) := Nat.mul_le_mul_right _ (by omega)
  generalize load ρ * load ρ * (N + 4) = b at h₂ M₂
  generalize load ρ * (N + 4) = b' at h₂ h₁ M₁ M₃ M₄
  have L := lin_counted q
  have L₁ := L.under (· + 1) 0
  have L₂ := L₁.under id ((8 * ρ.n + 16) * (N + 2))
  have L₄ := (L.under (max · (width (setting ρ W))) ((Rest.Share.work ρ + 1) * (N + 2))).under (max · 1) (8 * (N + 2 + 2))
  have hf : ∀ j ≤ 2, ∀ m ≤ 2 ^ 87 + 2 * Rest.Share.mine ρ (N + 2), max (max j 1) (width (setting ρ W)) * q +
      (m + j * (8 * (N + 2 + 2)) + max j 1 * ((Rest.Share.work ρ + 1) * (N + 2))) ≤ size ρ q N := fun j hj m hm => by
    have j1 : max j 1 ≤ 2 := max_le hj (by norm_num)
    rw [max_eq_right (j1.trans κ'), sz]
    have := Nat.mul_le_mul_right ((Rest.Share.work ρ + 1) * (N + 2)) j1
    have := Nat.mul_le_mul_right (8 * (N + 2 + 2)) hj
    omega
  have na : W.qS * ρ.K ≤ 480 * 2 ^ 64 := (Nat.mul_le_mul hS z.K).trans (by norm_num)
  obtain ⟨p0, p1, p2⟩ := expo_mem
  obtain ⟨id0, rp0, pos⟩ := K.pos ε
  have g0 : 0 ≤ (if decide (c = .weak) then 1 else (flip : ℝ) / 1000) := by split_ifs <;> positivity
  have box (r : ℕ) : restFlags C' orders (c = .weak) (signStage C' ld r B) ((Gains.counted q).under (max · (width (setting ρ W)))
      ((Rest.Share.work ρ + 1) * (N + 2))) (N + 2) ≤ 2 * eps (size ρ q N) + mlweFactor ρ * a.mlwe r ^ expo + endFactor ρ c * a.last r := by
    have m := masked_le S L₄ z.K hO hT hS u H C' (c = .weak) ((Shown.toShown C').run (signStage C' ld r B)) (N + 2) hf
    have hq := hf 2 le_rfl (2 + 2 * (16 * ((512 + 1) * (W.qS * ρ.K)) + 16) + 2 * Rest.Share.mine ρ (N + 2)) (by omega)
    have e := end_pow (F := Rest.Core.Many.frame ρ W 512) S (L₄.under (max · 2) (Rest.Share.mine ρ (N + 2))) hq (K.last r)
    have e0 := rpow_nonneg (end_nonneg (F := Rest.Core.Many.frame ρ W 512) (D := Reductions.boxStage C' ld r B) S
      (L₄.under (max · 2) (Rest.Share.mine ρ (N + 2))) hq) expo
    have x := rpow_le_rpow (problem_nonneg ..) (K.mlwe r) p0
    have y := mul_le_mul hl e e0 (lead_nonneg c)
    refine m.trans ?_
    rw [mul_add, ← mul_assoc]
    exact (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left x near_nonneg) y)).trans (le_of_eq (add_assoc ..).symm)
  have ms (r : ℕ) : (if c = .strong then Strong.msis ((Sess.toMsis (signer ρ W) C').run (signStage C' ld r B)) else 0) ≤
      if c = .strong then a.msis r else 0 := by
    split_ifs
    exacts [K.msis r, le_rfl]
  have i0 : 0 ≤ (W.qRun : ℝ) * eps (size ρ q N) := mul_nonneg (Nat.cast_nonneg _) ε
  have j0 : 0 ≤ (1001 / 1000 * hiddenSeeds ρ W * W.qRun + 16) * eps (size ρ q N) := by positivity
  have s0 : 0 ≤ ∑ r ∈ range W.qG, ((1001 / 1000 * hiddenSeeds ρ W * W.qRun + 16) * eps (size ρ q N) + a.kem r + a.prf r +
      mlweFactor ρ * a.mlwe r ^ expo + endFactor ρ c * a.last r + if c = .strong then a.msis r else 0) :=
    sum_nonneg fun r _ => by obtain ⟨k, p, m, l, s⟩ := pos r; linarith only [j0, k, p, m, l, s]
  have low := terms_le (T := signer ρ W) (c := c) (C' := C') (ld := ld) (A := (Moves.toStill (signer ρ W)).run (Reductions.keyStage B))
    (w := Rest.Share.work ρ) (N := 2 * (N + 2)) S L₂ hi (by omega) (by dsimp only [id]; omega) (by dsimp only [id]; omega)
    (x := fun r => restFlags C' orders (c = .weak) (signStage C' ld r B) ((Gains.counted q).under (max · (width (setting ρ W)))
      ((Rest.Share.work ρ + 1) * (N + 2))) (N + 2) +
        if c = .strong then Strong.msis ((Sess.toMsis (signer ρ W) C').run (signStage C' ld r B)) else 0)
    (Y := fun r => (1001 / 1000 * hiddenSeeds ρ W * W.qRun + 16) * eps (size ρ q N) + a.kem r + a.prf r +
      mlweFactor ρ * a.mlwe r ^ expo + endFactor ρ c * a.last r + if c = .strong then a.msis r else 0)
    fun r => (run_le S (L₂.under id _) n10 (show #W.C + 1 ≤ 7 by omega) hi cv κ1 κ2 (by omega) (by dsimp only [id]; omega)
      (by dsimp only [id]; rw [add_mul]; omega) (add_le_add (box r) (ms r))
      (by obtain ⟨k, p, m, l, s⟩ := pos r; linarith only [ε, m, l, s])).trans (by
        have a₁ := K.kem r; have a₂ := K.prf r
        simp only [Reductions.kemDistinguisher, Reductions.prfDistinguisher, Reductions.runStage, Keygen.upper, composes _ _ _ _ _ _ _ _ _ _ _ _ (Moves.toStill _),
          Tool.Hyb.cca_late] at a₁ a₂
        dsimp only at *; linarith only [a₁, a₂])
  have u0 : 0 ≤ ∑ i, euf (setting ρ W).W.identity ((toSigner (setting ρ W).W.identity i).run ((Still.Keygen.Shell.toEuf (signer ρ W)).run
      ((Moves.toStill (signer ρ W)).run (Reductions.keyStage B)))) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have c₁ : 2 ^ 17 * (N + 1) ≤ size ρ q N :=
    ((Nat.mul_le_mul (by norm_num) (by omega)).trans h₀).trans (by rw [sz]; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have c₂ : (1 + 1) * q + (Keygen.calls (setting ρ W) (Rest.Share.work ρ) N + 1 * 0) ≤ size ρ q N := by omega
  have c₃ : (1 + 1) * q + (2 * Keygen.calls (setting ρ W) (Rest.Share.work ρ) N + 1 * 0) ≤ size ρ q N := by omega
  have t : Wide.whole Wide.tested _ (Rest.Share.work ρ) C' ld (restFlags C' orders) c B (Gains.counted q) N ≤ _ :=
    over_le (A := Reductions.keyStage B) S L₁ n10 hN hG hR c₁ c₂
      (add_nonneg (add_nonneg u0 s0) (by linarith only [ε, i0])) low
  have hd := heading_le (A := Reductions.keyStage B) S L₁ n10 hN (n := 2 * Keygen.calls (setting ρ W) (Rest.Share.work ρ) N) c₃
  have z₀ : Plain.zero W (Gains.counted q) N ≤ eps (size ρ q N) := by
    unfold Plain.zero; rw [L.search]
    exact max_le ε ((cnt (a := 1) (show 1 * q + (100 * ((setting ρ W).width + 1) ^ 2 + Rest.Share.work ρ) * (N + 2) ≤ size ρ q N by omega) 0 zero_le_one).2.trans (by norm_num))
  have hh : ((1 * q + 30 * Keygen.calls (setting ρ W) (Rest.Share.work ρ) N : ℕ) : ℝ) * (1 / 2 ^ 1400) ≤ 1 / 2 ^ 1144 * eps (size ρ q N) :=
    (cnt (a := 1) (show 1 * q + 30 * _ ≤ size ρ q N by omega) 1144 zero_le_one).2
  have id₁ := K.identity
  have rp := K.repair
  simp only [Reductions.identityForger, Reductions.identityForgerHeads, Keygen.Shell.toEuf, composes _ _ _ _ _ _ _ _ _ _ _ _ (Moves.toStill _)] at id₁
  unfold repairDistinguisher repairLister at rp
  have g₀ : 0 ≤ (M.messages : ℝ) * eps (size ρ q N) := mul_nonneg (Nat.cast_nonneg _) ε
  have n₁ : 0 ≤ (M.devices : ℝ) * eps (size ρ q N) := mul_nonneg (Nat.cast_nonneg _) ε
  unfold exactSide side Wide.hidden
  simp only [L.hideX, L.hideE]
  refine (add_le_add (Model.Closed.flat (y := (58 + W.qRun / 2 ^ 15 + 2001 / 1000 * M.devices + 1001 / 1000 * M.messages) * eps (size ρ q N) +
    a.identity + a.repair + _) ?_ (add_nonneg (by linarith only [ε, i0, g₀, n₁, id0, rp0]) s0)) z₀).trans (le_of_eq (by ring))
  unfold Reductions.keyStage at t hd id₁ rp
  linarith only [t, hd, hh, id₁, rp, ε]
omit M in
theorem entry : ∀ ρ ∈ rows, Sizes ρ ∧ ∃ x, (ρ, x) ∈ rows.zip tableFlags ∧ 1000 ≤ x.flip ∧
    x.flip ≤ (if ρ.dist = .uniform then 2450 else 2550) ∧ ∀ y ∈ x.lam,
      160000 * (ρ.K * ρ.n) + 2 ^ 20 * (ρ.t * ρ.K + 1) + 125 * 2 ^ 18 * y.2 ≤ 2 ^ 26 * if ρ.dist = .uniform then 352 else 795 := by
  have d : ∀ p ∈ rows.zip tableFlags, 1000 ≤ p.2.flip ∧ p.2.flip ≤ (if p.1.dist = .uniform then 2450 else 2550) ∧ ∀ y ∈ p.2.lam,
      160000 * (p.1.K * p.1.n) + 2 ^ 20 * (p.1.t * p.1.K + 1) + 125 * 2 ^ 18 * y.2 ≤ 2 ^ 26 * if p.1.dist = .uniform then 352 else 795 := by
    decide +kernel
  have s : ∀ ρ ∈ rows, (2 ≤ ρ.t ∧ ρ.t ≤ 7 ∧ ρ.t < ρ.n) ∧ ρ.n ≤ 10 ∧ ρ.K ≤ 480 ∧
      2 * (load ρ * load ρ) + 14 * load ρ + 700 ≤ 2 ^ honestCalls ρ ∧ 2 ^ 18 * load ρ ≤ 2 ^ honestCalls ρ ∧ 2 ^ 37 ≤ 2 ^ honestCalls ρ := by
    decide +kernel
  intro ρ hρ
  obtain ⟨a, b, c, e, f, g⟩ := s ρ hρ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
  have hj : i < tableFlags.length := hi.trans_eq (by decide)
  have m := List.getElem_mem (show i < (rows.zip tableFlags).length by rw [List.length_zip]; omega)
  rw [List.getElem_zip] at m
  exact ⟨⟨a, b, c, e, f, g⟩, _, m, d _ m⟩
theorem row_le (U : Num.Claims) (hρ : ρ ∈ rows) (cap : Capped W) (sub : W.C ⊆ C'.1) {q N : ℕ} (hQ : size ρ q N ≤ 2 ^ 256)
    (K : Covers C' ld c B (eps (size ρ q N)) a) : exactSide C' ld c B q N ≤ side ρ W c (eps (size ρ q N)) a := by
  obtain ⟨z, x, hx, f0, f1, l⟩ := entry ρ hρ
  obtain ⟨len, pl⟩ := U.2.2 (ρ, x) hx
  have few : #W.C < ρ.t := (card_le_card sub).trans_lt (by have e : #C'.1 = ρ.t - 1 := C'.2; have := z.t.1; change #C'.1 < ρ.t; omega)
  have k : #W.C < x.lam.length := len ▸ few
  have H : Boxed ρ W (Rest.Core.Many.most ρ W * ρ.K + 1) (x.lam[#W.C]).2 x.flip := by
    have e : ((Num.order true : ℕ) : ℝ) = 4096 := by norm_num [Num.order]
    unfold Boxed; rw [← e]
    exact pl W true cap.1.2.2.2 _ (List.getElem?_eq_getElem k)
  have most : Rest.Core.Many.most ρ W * ρ.K + 1 ≤ ρ.t * ρ.K + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ (min_le_left _ _))
  have s := l _ (List.getElem_mem k)
  have most' : ((Rest.Core.Many.most ρ W * ρ.K + 1 : ℕ) : ℝ) ≤ (ρ.t * ρ.K + 1 : ℕ) := Nat.cast_le.2 most
  refine both_le ⟨le_trans (by norm_num) (Nat.le_add_left _ _), hQ⟩ z cap ⟨f0, f1.trans (by split_ifs <;> norm_num), ?_⟩ H ?_ sub K
  · unfold mlweFactor
    generalize ρ.K * ρ.n = m at s ⊢
    generalize ρ.t * ρ.K + 1 = m' at s most'
    generalize (x.lam[#W.C]).2 = Λ at s ⊢
    split_ifs at s ⊢
    · have s' : (160000 * m + 2 ^ 20 * m' + 125 * 2 ^ 18 * Λ : ℝ) ≤ 2 ^ 26 * 352 := by exact_mod_cast s
      exact ⟨176 / 1000, 1195 / 1000, by linarith only [s', most'], fun _ => exp_stock, by norm_num, by norm_num⟩
    · have s' : (160000 * m + 2 ^ 20 * m' + 125 * 2 ^ 18 * Λ : ℝ) ≤ 2 ^ 26 * 795 := by exact_mod_cast s
      exact ⟨3975 / 10000, 14895 / 10000, by linarith only [s', most'], fun _ => exp_grid, by norm_num, by norm_num⟩
  · unfold endFactor mlweFactor
    by_cases e : c = .weak
    · simp [e]
    · simp only [e, decide_false, Bool.false_eq_true, if_false]
      split_ifs at f1 ⊢ <;> (have : (x.flip : ℝ) ≤ _ := Nat.cast_le.2 f1; push_cast at this; linarith only [this])
theorem Covers.down {ε ε' : ℝ} (K : Covers C' ld c B ε' a) (h : ε ≤ ε') : Covers C' ld c B ε a :=
  ⟨K.identity, K.repair, K.kem, K.prf, K.mlwe, fun r => (K.last r).imp_right fun e => (add_le_add le_rfl h).trans e, K.msis⟩
theorem side_mono {ε ε' : ℝ} (h : ε ≤ ε') : side ρ W c ε a ≤ side ρ W c ε' a := by
  unfold side; gcongr
theorem le_side {ε : ℝ} (h : 0 ≤ ε) (K : Covers C' ld c B ε a) : ε ≤ side ρ W c ε a := by
  obtain ⟨id0, rp0, pos⟩ := K.pos h
  have j0 : 0 ≤ (1001 / 1000 * hiddenSeeds ρ W * W.qRun + 16) * ε := by positivity
  have s0 : 0 ≤ ∑ r ∈ range W.qG, ((1001 / 1000 * hiddenSeeds ρ W * W.qRun + 16) * ε + a.kem r + a.prf r +
      mlweFactor ρ * a.mlwe r ^ expo + endFactor ρ c * a.last r + if c = .strong then a.msis r else 0) :=
    sum_nonneg fun r _ => by obtain ⟨k, p, m, l, s⟩ := pos r; linarith only [j0, k, p, m, l, s]
  have i0 : 0 ≤ (W.qRun : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h
  have g₀ : 0 ≤ (M.messages : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h
  have n₁ : 0 ≤ (M.devices : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h
  unfold side; linarith only [id0, rp0, s0, i0, g₀, n₁, h]
omit M in
theorem ch_ok : orders.Ok := ⟨by norm_num [orders], by norm_num [orders], by norm_num [orders], by norm_num [orders]⟩
theorem under_side (U : Num.Claims) (hρ : ρ ∈ rows) (cap : Capped W) (sub : W.C ⊆ C'.1) {q N : ℕ} {ε x : ℝ} (h : eps (size ρ q N) ≤ ε)
    (K : Covers C' ld c B ε a) (x1 : x ≤ 1) (hx : x ≤ exactSide C' ld c B q N) : x ≤ side ρ W c ε a := by
  by_cases hQ : size ρ q N ≤ 2 ^ 256
  · exact hx.trans ((row_le U hρ cap sub hQ (K.down h)).trans (side_mono h))
  · have ε1 : 1 ≤ ε := by
      have : (2 : ℝ) ^ 256 ≤ size ρ q N := by exact_mod_cast (not_le.1 hQ).le
      unfold eps at h; linarith only [this, h]
    exact x1.trans (ε1.trans (le_side (zero_le_one.trans ε1) K))
theorem claim_of (H : Plain.Bytes.Counted Wide.tested) (U : Num.Claims) : Claim := fun ρ hρ W C' ld fit cap c q N w A _ _ hw hq hN h K =>
  under_side U hρ cap fit.sub h K (chance_le_one _ _) (H ρ hρ W C' ld orders fit ch_ok w A (Gains.counted q) N hw ⟨q, rfl, hq⟩ hN c)
/-- The advantages themselves cover, so the premise Covers can always be met. -/
theorem covers_self (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (c) (B : Reductions.Inner ρ W) (ε : ℝ) : ∃ a, Covers C' ld c B ε a :=
  ⟨⟨_, _, _, _, _, _, _⟩, le_rfl, le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => .inl le_rfl, fun _ => le_rfl⟩
omit M in
theorem figures : Figures := ⟨⟨expo_mem.2.2, expo_mem.2.1⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
end Rime.Estimates.Repair.Closed
