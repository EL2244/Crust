import Common.Hops.Proof.On
import Rime.Proof.Bound.Statement.Wit
import Rime.Proof.Closed.Layers
import Rime.Proof.Costs.Size
import Rime.Proof.FewerAttempts.Entries
open Common.Hop Rime.Num
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Model.Closed
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime
variable {ρ : Row} {W : World ρ.n} {Q : ℕ}
theorem end_pow (S : Size Q) {v f} (L : Lin v f) {F : Core.Frame} {D} (h : f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) ≤ Q)
    {e : ℝ} (he : selfTarget ((Core.toSis F).run D) ^ expo ≤ e ∨
      forge (fun _ => unif _) (Rime.rename ((Core.toMu F).run D)) ^ expo + eps Q ≤ e) : Core.endAdv F v D ^ expo ≤ e := by
  obtain ⟨p0, p1, p2⟩ := expo_mem
  have e0 := end_nonneg (D := D) S L h
  rcases he with he | he
  · exact (rpow_le_rpow e0 (min_le_left _ _) p0).trans he
  · refine (rpow_le_rpow e0 (min_le_right _ _) p0).trans (le_trans ?_ he)
    rw [(L.under _ _).factor]
    obtain ⟨ε0, ε1⟩ := S.eps
    have ε : 0 < eps Q := by linarith only [ε0]
    have a : (f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) : ℝ) ≤ Q := by exact_mod_cast h
    have z := (pair' S h).1
    refine (sub ENNReal.toReal_nonneg z p0 p1).trans (add_le_add le_rfl ?_)
    have b : (f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) : ℝ) * (f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) - 1) / 2 /
        ((2 ^ 512 : ℕ) : ℝ) ≤ eps Q ^ (2 : ℝ) := by
      generalize f 2 _ = m at *
      have : (m : ℝ) * (m - 1) ≤ Q * Q := (mul_le_mul_of_nonneg_left (by linarith only [a] : (m : ℝ) - 1 ≤ Q) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _))
      have q0 : (0 : ℝ) ≤ Q * Q := by positivity
      rw [Nat.cast_pow, Nat.cast_ofNat, rpow_two]; unfold eps; rw [div_pow, sq]; linarith only [this, q0]
    refine (rpow_le_rpow z b p0).trans ?_
    rw [← rpow_mul ε.le]
    exact (rpow_le_rpow_of_exponent_ge ε ε1 (by linarith only [p2] : 1 ≤ 2 * expo)).trans (le_of_eq (rpow_one _))
structure Sizes (ρ : Row) : Prop where (t : 2 ≤ ρ.t ∧ ρ.t ≤ 5) (n : ρ.n ≤ 5) (K : ρ.K ≤ 244) (P : ρ.n.choose (ρ.t - 1) ≤ 10)
theorem both_le {q N : ℕ} (S : Size (size ρ q N)) (z : Sizes ρ) (c : Caps ρ W) {k Λ flip} (u : Nums k Λ flip) (H : Plain ρ W k Λ flip)
    {weak : Bool} (hl : 151 / 100 * (if weak then 1 else (flip : ℝ) / 1000) ≤ endFactor ρ weak) (few : #W.C < ρ.t)
    {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {B : Inner ρ W} {a : Advantages} (K : Covers C' ld weak B (eps (size ρ q N)) a) :
    let n := calls (setting ρ W) (Share.work ρ) (2 * N)
    zero W (Gains.counted q) N + Wide.hidden (Gains.counted q) (30 * n) (Wide.whole _ (Share.work ρ) C' ld (masked C' ch) (claim weak) B (Gains.counted q) (2 * N) +
      Whole.heading ((Wide.toMat _).run B) ((Gains.counted q).under (· + 1) 0) (2 * n)) ≤ side ρ W weak (eps (size ρ q N)) a := by
  intro n
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps (size ρ q N) := by linarith only [ε0]
  have w : Share.work ρ ≤ 8330 := (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by have := z.n; omega) (show ρ.K + 1 ≤ 245 by have := z.K; omega)).trans (by norm_num)
  have wd : (setting ρ W).width + 1 ≤ 16 := by
    have a := (Costs.parts_length (setting ρ W)).trans z.P; have b := z.n; unfold Setting.width; change ρ.n + _ + 1 ≤ 16; omega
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
  have sz : size ρ q N = ρ.t * q + q + 2 ^ 35 * (N + 1) + 2 ^ 86 := by unfold size; ring
  have c₁ : 2 ^ 17 * n ≤ size ρ q N := by omega
  have c₂ : (1 + 1) * q + (n + 1 * 0) ≤ size ρ q N := by omega
  have c₃ : (1 + 1) * q + (calls (setting ρ W) (Share.work ρ) n + 1 * n + 1 * 0) ≤ size ρ q N := by omega
  have c₄ : (width (setting ρ W) + 1) * q + (calls (setting ρ W) (Share.work ρ) n + width (setting ρ W) * n + width (setting ρ W) * 0) ≤ size ρ q N := by
    rw [add_mul]; omega
  have c₅ : (1 + 1) * q + (2 * n + 1 * 0) ≤ size ρ q N := by omega
  have L := lin_counted q
  have L₁ := L.under (· + 1) 0
  have L₃ := L.under (max · (width (setting ρ W))) ((Share.work ρ + 1) * (2 * N + 2))
  have g0 : 0 ≤ (if weak then 1 else (flip : ℝ) / 1000) := by split_ifs <;> positivity
  have hf : ∀ j ≤ 2, ∀ m ≤ 2 ^ 86 + 2 * Share.mine ρ (2 * N + 2),
      max j (width (setting ρ W)) * q + (m + j * ((Share.work ρ + 1) * (2 * N + 2))) ≤ size ρ q N := fun j hj m hm => by
    rw [max_eq_right (hj.trans κ2), sz]
    have := Nat.mul_le_mul_right ((Share.work ρ + 1) * (2 * N + 2)) hj; omega
  have na : W.qS * ρ.K ≤ 244 * 2 ^ 64 := (Nat.mul_le_mul c.Qs c.K).trans (by norm_num)
  obtain ⟨p0, p1, p2⟩ := expo_mem
  have box (r : ℕ) : let X := 2 * eps (size ρ q N) + 1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + endFactor ρ weak * a.last r +
      eps (size ρ q N))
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
  have i0 : 0 ≤ (W.qRun : ℝ) * eps (size ρ q N) := mul_nonneg (Nat.cast_nonneg _) ε
  have kp (r : ℕ) : 0 ≤ a.kem r ∧ 0 ≤ a.prf r := ⟨(sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans (K.kem r),
    (sum_nonneg fun _ _ => abs_nonneg _).trans (K.prf r)⟩
  have t := terms_le (T := signer ρ W) (c := claim weak) (C' := C') (ld := ld) (A := keyStage B) (w := Share.work ρ) (N := 2 * N) S L₁ z.n c.Ni
    c₁ c₂ c₃
    (x := fun r => masked C' ch weak ((Wide.planted (signer ρ W) C' ld r).run B) ((Gains.counted q).under (max · (width (setting ρ W)))
        ((Share.work ρ + 1) * (2 * N + 2))) (2 * N + 2) + 0)
    (Y := fun r => (1001 / 1000 * W.qRun + 10) * eps (size ρ q N) + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + endFactor ρ weak * a.last r + eps (size ρ q N)))
    (fun r => by have := (box r).1; have := kp r; dsimp only at *; linarith)
    fun r => (run_le S (L₁.under id n) z.n (show #W.C + 1 ≤ 5 by have := z.t.2; omega) c.Ni c₁ c₃ c₄
      ((add_zero _).trans_le (box r).2) (box r).1).trans (by
        have a₁ := K.kem r; have a₂ := K.prf r
        unfold kemDistinguisher runStage at a₁; unfold prfDistinguisher runStage at a₂
        dsimp only at *; linarith only [a₁, a₂])
  have hd := heading_le (A := keyStage B) S L₁ z.n (n := 2 * n) c₅
  have z₀ : zero W (Gains.counted q) N ≤ eps (size ρ q N) := by
    unfold zero; rw [L.search]
    exact max_le ε ((cnt (a := 1) (show 1 * q + _ ≤ size ρ q N by rw [sz]; omega) 0 zero_le_one).2.trans (by norm_num))
  have hh : ((1 * q + 30 * n : ℕ) : ℝ) * (1 / 2 ^ 1400) ≤ 1 / 2 ^ 1144 * eps (size ρ q N) :=
    (cnt (a := 1) (show 1 * q + 30 * n ≤ size ρ q N by rw [sz]; omega) 1144 zero_le_one).2
  have id₁ := K.identity
  have id0 : 0 ≤ a.identity := (add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans id₁
  have s0 : 0 ≤ ∑ r ∈ range W.qG, ((1001 / 1000 * W.qRun + 10) * eps (size ρ q N) + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + endFactor ρ weak * a.last r + eps (size ρ q N))) :=
    sum_nonneg fun r _ => by have := (box r).1; have := kp r; dsimp only at *; linarith
  unfold identityForger identityForgerHeads at id₁
  unfold Wide.hidden Wide.whole side
  simp only [cw, if_neg cs, L.hideX, L.hideE]
  refine (add_le_add z₀ (flat (y := (84 + W.qRun / 2 ^ 15) * eps (size ρ q N) + a.identity + _) ?_ (add_nonneg (add_nonneg
    (by linarith only [ε, i0]) id0) s0))).trans (le_of_eq (by ring))
  unfold keyStage at t hd id₁
  linarith only [t, hd, hh, id₁, ε]
theorem entry : ∀ ρ ∈ allowed, Sizes ρ ∧ ∃ x, (ρ, x) ∈ entriesMasked ∧ (∀ y ∈ x.lam, y.2 ≤ 1632) ∧ 1000 ≤ x.flip ∧
    x.flip ≤ if ρ.dist = .uniform then 2683 else 3473 := by
  have d : ∀ p ∈ rows.zip tableMasked,
      (∀ y ∈ p.2.lam, y.2 ≤ 1632) ∧ 1000 ≤ p.2.flip ∧ p.2.flip ≤ if p.1.dist = .uniform then 2683 else 3473 := by decide +kernel
  intro ρ hρ
  obtain ⟨x, m⟩ := Num.entry_of ρ hρ
  obtain ⟨a, b, c, f⟩ := (by decide +kernel : ∀ ρ ∈ allowed, (2 ≤ ρ.t ∧ ρ.t ≤ 5) ∧ ρ.n ≤ 5 ∧ ρ.K ≤ 244 ∧ ρ.n.choose (ρ.t - 1) ≤ 10) ρ hρ
  exact ⟨⟨a, b, c, f⟩, x, m, Num.entries_of (P := fun p => (∀ y ∈ p.2.lam, y.2 ≤ 1632) ∧ 1000 ≤ p.2.flip ∧
    p.2.flip ≤ if p.1.dist = .uniform then 2683 else 3473) (fun p hp _ _ _ => d p hp) _ m⟩
theorem rate_le (G : Setting) : Core.passRate G ≤ 1 := by
  unfold Core.passRate; split_ifs
  · exact le_rfl
  · refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one]; unfold Constants.chance
    exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)))
theorem row_le (U : Num.Claims) (P : Bound.Passes) (hρ : ρ ∈ allowed) (cap : Capped W) (few : #W.C < ρ.t) {q N : ℕ} (hQ : size ρ q N ≤ 2 ^ 256)
    {weak : Bool} {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {B : Inner ρ W} {a : Advantages} (K : Covers C' ld weak B (eps (size ρ q N)) a) :
    let n := calls (setting ρ W) (Share.work ρ) (2 * N)
    zero W (Gains.counted q) N + Wide.hidden (Gains.counted q) (30 * n) (Wide.whole _ (Share.work ρ) C' ld (masked C' ch) (claim weak) B (Gains.counted q) (2 * N) +
      Whole.heading ((Wide.toMat _).run B) ((Gains.counted q).under (· + 1) 0) (2 * n)) ≤ side ρ W weak (eps (size ρ q N)) a := by
  obtain ⟨z, x, hx, l, f0, f1⟩ := entry ρ hρ
  obtain ⟨len, pl⟩ := U.2.2.2.2 (ρ, x) hx
  have c : #W.C < x.lam.length := len ▸ few
  have H : Plain ρ W (Core.Many.most ρ W * ρ.K + 1) (x.lam[#W.C]).2 x.flip := by
    have e : ((Num.order true : ℕ) : ℝ) = 4096 := by norm_num [Num.order]
    unfold Plain; rw [← e]
    exact pl W true cap.2.2.2 _ (List.getElem?_eq_getElem c)
  have most : Core.Many.most ρ W * ρ.K ≤ 5 * 244 := Nat.mul_le_mul ((min_le_left _ _).trans z.t.2) z.K
  have p := P.2 ρ hρ W
  refine both_le ⟨Nat.le_add_left _ _, hQ⟩ z ⟨z.n, z.K, cap.1, cap.2.1, cap.2.2.1, cap.2.2.2, one_le_one_div p (rate_le _)⟩
    ⟨by omega, l _ (List.getElem_mem c), f0, f1.trans (by split_ifs <;> norm_num)⟩ H ?_ few K
  unfold endFactor; cases weak
  · simp only [Bool.false_eq_true, if_false]
    split_ifs at f1 ⊢ <;> (have : (x.flip : ℝ) ≤ _ := Nat.cast_le.2 f1; push_cast at this; linarith only [this])
  · simp
theorem one_le_side {weak : Bool} {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {B : Inner ρ W} {a : Advantages} {ε : ℝ} (h : 0 ≤ ε)
    (K : Covers C' ld weak B ε a) : ε ≤ side ρ W weak ε a := by
  have id0 : 0 ≤ a.identity := (add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans K.identity
  have i0 : 0 ≤ (W.qRun : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h
  have P0 : 0 ≤ Core.passRate (setting ρ W) := by unfold Core.passRate; split_ifs; exacts [zero_le_one, ENNReal.toReal_nonneg]
  have l0 : 0 ≤ endFactor ρ weak := by unfold endFactor; split_ifs <;> norm_num
  have s0 : 0 ≤ ∑ r ∈ range W.qG, ((1001 / 1000 * W.qRun + 10) * ε + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + endFactor ρ weak * a.last r + ε)) := sum_nonneg fun r _ => by
    have k0 : 0 ≤ a.kem r := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans (K.kem r)
    have p0 : 0 ≤ a.prf r := (sum_nonneg fun _ _ => abs_nonneg _).trans (K.prf r)
    have m0 : 0 ≤ a.mlwe r := (abs_nonneg _).trans (K.mlwe r)
    have e0 : 0 ≤ a.last r := (K.last r).elim (rpow_nonneg ENNReal.toReal_nonneg _).trans
      (add_nonneg (rpow_nonneg ENNReal.toReal_nonneg _) h).trans
    positivity
  unfold side; linarith only [id0, i0, s0, h]
theorem claim_of (H : Counted) (U : Num.Claims) (P : Bound.Passes) : Claim := by
  intro ρ hρ W C' ld fit cap x k weak q N w A hx hk hw hq hN ε
  have ok : ch.Ok := ⟨by norm_num [ch], by norm_num [ch], by norm_num [ch], by norm_num [ch]⟩
  have few : #W.C < ρ.t := (card_le_card fit.sub).trans_lt (by
    have e : #C'.1 = ρ.t - 1 := C'.2; have := (entry ρ hρ).1.t.1; change #C'.1 < ρ.t; omega)
  have ε0 : 0 ≤ ε := by unfold ε eps; positivity
  by_cases hQ : size ρ q N ≤ 2 ^ 256
  · obtain ⟨b₁, b₂⟩ := ((H ρ hρ W C' ld ch fit ok x k weak (Gains.counted q) N hx hk).2 w hw).2 A ⟨q, rfl, hq⟩ hN
    exact ⟨fun a K => b₂.trans (sum_le_sum fun h hh => row_le (W := counting W h) U P hρ cap few hQ (K h (mem_sdiff.1 hh).2)),
      fun a K => b₁.trans (row_le U P hρ cap few hQ K)⟩
  · have ε1 : 1 ≤ ε := by
      have : (2 : ℝ) ^ 256 ≤ size ρ q N := by exact_mod_cast (not_le.1 hQ).le
      unfold ε eps; linarith only [this]
    refine ⟨fun a K => (chance_le_one _ _).trans (ε1.trans ?_), fun a K => (chance_le_one _ _).trans (ε1.trans (one_le_side ε0 K))⟩
    have s (h) (hh : h ∈ univ \ W.C) : ε ≤ side ρ W weak ε (a h) := one_le_side (W := counting W h) ε0 (K h (mem_sdiff.1 hh).2)
    have m : W.h ∈ univ \ W.C := mem_sdiff.2 ⟨mem_univ _, fit.honest⟩
    exact (s _ m).trans (single_le_sum (f := fun h => side ρ W weak ε (a h)) (fun h hh => ε0.trans (s h hh)) m)
theorem figures : Figures := ⟨⟨expo_mem.2.2, expo_mem.2.1⟩, fun ρ W h => if_pos (h.elim
  (fun e => .inr fun _ => by simp [Row.keeps, e]) .inl)⟩
end Rime.Model.Closed
