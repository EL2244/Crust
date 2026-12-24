import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.Closed.Base
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Witness.Live.KeyEval
open Rime.Costs
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Model.Closed.Roomy
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime
variable {ρ : Row} {W : World ρ.n}
def Room (ρ : Row) (q N Q : ℕ) : Prop := ρ.t * q + q + 34000000000 * (N + 1) + 2 ^ 86 ≤ Q
theorem both_le {q N Q : ℕ} (S : Size Q) (sz : Room ρ q N Q) (z : Sizes ρ) (c : Caps ρ W) {k Λ flip} (u : Nums k Λ flip) (H : Plain ρ W k Λ flip)
    {weak : Bool} (hl : 151 / 100 * (if weak then 1 else (flip : ℝ) / 1000) ≤ endFactor ρ weak) (few : #W.C < ρ.t)
    {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {B : Inner ρ W} {a : Advantages} (K : Covers C' ld weak B (eps Q) a) :
    let n := calls (setting ρ W) (Share.work ρ) (2 * N)
    zero W (Gains.counted q) N + Wide.hidden (Gains.counted q) (30 * n) (Wide.whole _ (Share.work ρ) C' ld (masked C' ch) (claim weak) B (Gains.counted q) (2 * N) +
      Whole.heading ((Wide.toMat _).run B) ((Gains.counted q).under (· + 1) 0) (2 * n)) ≤ side ρ W weak (eps Q) a := by
  intro n
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have w : Share.work ρ ≤ 8330 := (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by have := z.n; omega) (show ρ.K + 1 ≤ 245 by have := z.K; omega)).trans (by norm_num)
  have wd : (setting ρ W).width + 1 ≤ 16 := by
    have a := (parts_length (setting ρ W)).trans z.P; have b := z.n; unfold Setting.width; change ρ.n + _ + 1 ≤ 16; omega
  have uu : work (setting ρ W) (Share.work ρ) ≤ 92850 := by have := Nat.pow_le_pow_left wd 2; unfold work; omega
  have κ : width (setting ρ W) ≤ ρ.t := max_le z.t.1 few
  have κ2 : 2 ≤ width (setting ρ W) := le_max_left _ _
  have M : n ≤ 92850 * (2 * N + 2) := Nat.mul_le_mul_right _ uu
  have M₀ : calls (setting ρ W) (Share.work ρ) N ≤ 92850 * (N + 2) := Nat.mul_le_mul_right _ uu
  have M₂ : calls (setting ρ W) (Share.work ρ) n ≤ 92850 * (n + 2) := Nat.mul_le_mul_right _ uu
  have κM : width (setting ρ W) * n ≤ 5 * n := Nat.mul_le_mul_right _ (κ.trans z.t.2)
  have κq : width (setting ρ W) * q ≤ ρ.t * q := Nat.mul_le_mul_right _ κ
  have tq : 2 * q ≤ ρ.t * q := Nat.mul_le_mul_right _ z.t.1
  have n₃ : Share.mine ρ (2 * N + 2) ≤ 8330 * (2 * N + 2 + 2) := Nat.mul_le_mul_right _ w
  have a₃ : (Share.work ρ + 1) * (2 * N + 2) ≤ 8331 * (2 * N + 2) := Nat.mul_le_mul_right _ (by omega)
  unfold Room at sz
  have c₁ : 2 ^ 17 * n ≤ Q := by omega
  have c₂ : (1 + 1) * q + (n + 1 * 0) ≤ Q := by omega
  have c₃ : (1 + 1) * q + (calls (setting ρ W) (Share.work ρ) n + 1 * n + 1 * 0) ≤ Q := by omega
  have c₄ : (width (setting ρ W) + 1) * q + (calls (setting ρ W) (Share.work ρ) n + width (setting ρ W) * n + width (setting ρ W) * 0) ≤ Q := by
    rw [add_mul]; omega
  have c₅ : (1 + 1) * q + (2 * n + 1 * 0) ≤ Q := by omega
  have L := lin_counted q
  have L₁ := L.under (· + 1) 0
  have L₃ := L.under (max · (width (setting ρ W))) ((Share.work ρ + 1) * (2 * N + 2))
  have g0 : 0 ≤ (if weak then 1 else (flip : ℝ) / 1000) := by split_ifs <;> positivity
  have hf : ∀ j ≤ 2, ∀ m ≤ 2 ^ 86 + 2 * Share.mine ρ (2 * N + 2),
      max j (width (setting ρ W)) * q + (m + j * ((Share.work ρ + 1) * (2 * N + 2))) ≤ Q := fun j hj m hm => by
    rw [max_eq_right (hj.trans κ2)]
    have := Nat.mul_le_mul_right ((Share.work ρ + 1) * (2 * N + 2)) hj; omega
  have na : W.qS * ρ.K ≤ 244 * 2 ^ 64 := (Nat.mul_le_mul c.Qs c.K).trans (by norm_num)
  obtain ⟨p0, p1, p2⟩ := expo_mem
  have box (r : ℕ) : let X := 2 * eps Q + 1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + endFactor ρ weak * a.last r +
      eps Q)
      0 ≤ X ∧ masked C' ch weak ((Wide.planted (signer ρ W) C' ld r).run B) ((Gains.counted q).under (max · (width (setting ρ W)))
        ((Share.work ρ + 1) * (2 * N + 2))) (2 * N + 2) ≤ X := by
    have m := masked_le S L₃ c u H C' weak ((Wide.planted (signer ρ W) C' ld r).run B) (2 * N + 2) hf
    have hq := hf 2 le_rfl (2 + 2 * (16 * ((480 + 1) * (W.qS * ρ.K)) + 16) + 2 * Share.mine ρ (2 * N + 2)) (by omega)
    have e := end_pow (F := Core.Many.frame ρ W 480) S (L₃.under (max · 2) (Share.mine ρ (2 * N + 2))) hq (K.last r)
    have e0 := rpow_nonneg (end_nonneg (F := Core.Many.frame ρ W 480) (D := boxStage C' ld r B) S
      (L₃.under (max · 2) (Share.mine ρ (2 * N + 2))) hq) expo
    have x := rpow_le_rpow (abs_nonneg _) (K.mlwe r) p0
    have x0 := (rpow_nonneg (abs_nonneg _) expo).trans x
    have l0 := e0.trans e
    have y := mul_le_mul hl e e0 ((mul_nonneg (by norm_num) g0).trans hl)
    have y0 := mul_nonneg ((mul_nonneg (by norm_num) g0).trans hl) l0
    refine ⟨add_nonneg (by linarith only [ε]) (mul_nonneg (zero_le_one.trans c.P) (by linarith only [x0, y0, ε])), m.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (zero_le_one.trans c.P)))⟩
    rw [mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left x (by norm_num)) y
  have cw : decide (claim weak = .weak) = weak := by cases weak <;> simp [claim]
  have cs : claim weak ≠ .strong := by cases weak <;> simp [claim]
  have i0 : 0 ≤ (W.qRun : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have kp (r : ℕ) : 0 ≤ a.kem r ∧ 0 ≤ a.prf r := ⟨(sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans (K.kem r),
    (sum_nonneg fun _ _ => abs_nonneg _).trans (K.prf r)⟩
  have t := terms_le (T := signer ρ W) (c := claim weak) (C' := C') (ld := ld) (A := keyStage B) (w := Share.work ρ) (N := 2 * N) S L₁ z.n c.Ni
    c₁ c₂ c₃
    (x := fun r => masked C' ch weak ((Wide.planted (signer ρ W) C' ld r).run B) ((Gains.counted q).under (max · (width (setting ρ W)))
        ((Share.work ρ + 1) * (2 * N + 2))) (2 * N + 2) + 0)
    (Y := fun r => (1001 / 1000 * W.qRun + 10) * eps Q + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + endFactor ρ weak * a.last r + eps Q))
    (fun r => by have := (box r).1; have := kp r; dsimp only at *; linarith)
    fun r => (run_le S (L₁.under id n) z.n (show #W.C + 1 ≤ 5 by have := z.t.2; omega) c.Ni c₁ c₃ c₄
      ((add_zero _).trans_le (box r).2) (box r).1).trans (by
        have a₁ := K.kem r; have a₂ := K.prf r
        unfold kemDistinguisher runStage at a₁; unfold prfDistinguisher runStage at a₂
        dsimp only at *; linarith only [a₁, a₂])
  have hd := heading_le (A := keyStage B) S L₁ z.n (n := 2 * n) c₅
  have z₀ : zero W (Gains.counted q) N ≤ eps Q := by
    unfold zero; rw [L.search]
    exact max_le ε ((cnt (a := 1) (show 1 * q + _ ≤ Q by omega) 0 zero_le_one).2.trans (by norm_num))
  have hh : ((1 * q + 30 * n : ℕ) : ℝ) * (1 / 2 ^ 1400) ≤ 1 / 2 ^ 1144 * eps Q :=
    (cnt (a := 1) (show 1 * q + 30 * n ≤ Q by omega) 1144 zero_le_one).2
  have id₁ := K.identity
  have id0 : 0 ≤ a.identity := (add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans id₁
  have s0 : 0 ≤ ∑ r ∈ range W.qG, ((1001 / 1000 * W.qRun + 10) * eps Q + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + endFactor ρ weak * a.last r + eps Q)) :=
    sum_nonneg fun r _ => by have := (box r).1; have := kp r; dsimp only at *; linarith
  unfold identityForger identityForgerHeads at id₁
  unfold Wide.hidden Wide.whole side
  simp only [cw, if_neg cs, L.hideX, L.hideE]
  refine (add_le_add z₀ (flat (y := (84 + W.qRun / 2 ^ 15) * eps Q + a.identity + _) ?_ (add_nonneg (add_nonneg
    (by linarith only [ε, i0]) id0) s0))).trans (le_of_eq (by ring))
  unfold keyStage at t hd id₁
  linarith only [t, hd, hh, id₁, ε]
theorem row_le (U : Num.Claims) (P : Passes) (hρ : ρ ∈ allowed) (cap : Capped W) (few : #W.C < ρ.t) {q N Q : ℕ} (sz : Room ρ q N Q) (hQ : Q ≤ 2 ^ 256)
    {weak : Bool} {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {B : Inner ρ W} {a : Advantages} (K : Covers C' ld weak B (eps Q) a) :
    let n := calls (setting ρ W) (Share.work ρ) (2 * N)
    zero W (Gains.counted q) N + Wide.hidden (Gains.counted q) (30 * n) (Wide.whole _ (Share.work ρ) C' ld (masked C' ch) (claim weak) B (Gains.counted q) (2 * N) +
      Whole.heading ((Wide.toMat _).run B) ((Gains.counted q).under (· + 1) 0) (2 * n)) ≤ side ρ W weak (eps Q) a := by
  obtain ⟨z, x, hx, l, f0, f1⟩ := entry ρ hρ
  obtain ⟨len, pl⟩ := U.2.2.2.2 (ρ, x) hx
  have c : #W.C < x.lam.length := len ▸ few
  have H : Plain ρ W (Core.Many.most ρ W * ρ.K + 1) (x.lam[#W.C]).2 x.flip := by
    have e : ((Num.order true : ℕ) : ℝ) = 4096 := by norm_num [Num.order]
    unfold Plain; rw [← e]
    exact pl W true cap.2.2.2 _ (List.getElem?_eq_getElem c)
  have most : Core.Many.most ρ W * ρ.K ≤ 5 * 244 := Nat.mul_le_mul ((min_le_left _ _).trans z.t.2) z.K
  have p := P.2 ρ hρ W
  refine both_le ⟨(Nat.le_add_left _ _).trans sz, hQ⟩ sz z ⟨z.n, z.K, cap.1, cap.2.1, cap.2.2.1, cap.2.2.2, one_le_one_div p (rate_le _)⟩
    ⟨by omega, l _ (List.getElem_mem c), f0, f1.trans (by split_ifs <;> norm_num)⟩ H ?_ few K
  unfold endFactor; cases weak
  · simp only [Bool.false_eq_true, if_false]
    split_ifs at f1 ⊢ <;> (have : (x.flip : ℝ) ≤ _ := Nat.cast_le.2 f1; push_cast at this; linarith only [this])
  · simp
theorem room_size (hρ : ρ ∈ allowed) (q N : ℕ) : Room ρ (q + 30 * calls (setting ρ W) (Share.work ρ) N) N (size ρ q N) ∧
    (1 + 1) * (q + 30 * calls (setting ρ W) (Share.work ρ) N) + (calls (setting ρ W) (Share.work ρ) (2 * N) + 1 * 0) ≤ size ρ q N := by
  obtain ⟨z, -⟩ := entry ρ hρ
  have w : Share.work ρ ≤ 8330 := (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by have := z.n; omega)
    (show ρ.K + 1 ≤ 245 by have := z.K; omega)).trans (by norm_num)
  have wd : (setting ρ W).width + 1 ≤ 16 := by
    have a := (parts_length (setting ρ W)).trans z.P; have b := z.n; unfold Setting.width; change ρ.n + _ + 1 ≤ 16; omega
  have uu : work (setting ρ W) (Share.work ρ) ≤ 92850 := by have := Nat.pow_le_pow_left wd 2; unfold work; omega
  have M : calls (setting ρ W) (Share.work ρ) (2 * N) ≤ 92850 * (2 * N + 2) := Nat.mul_le_mul_right _ uu
  have M₀ : calls (setting ρ W) (Share.work ρ) N ≤ 92850 * (N + 2) := Nat.mul_le_mul_right _ uu
  have tq : 2 * q ≤ ρ.t * q := Nat.mul_le_mul_right _ z.t.1
  have tm : ρ.t * (30 * calls (setting ρ W) (Share.work ρ) N) ≤ 5 * (30 * calls (setting ρ W) (Share.work ρ) N) := Nat.mul_le_mul_right _ z.t.2
  have sz : size ρ q N = ρ.t * q + q + 2 ^ 35 * (N + 1) + 2 ^ 86 := by unfold Closed.size; ring
  unfold Room
  rw [Nat.mul_add ρ.t]
  omega
end Rime.Model.Closed.Roomy
