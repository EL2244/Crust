import Common.Hops.Proof.On
import Rime.Mldsa87.Masked.Proof.Costs.Size
import Rime.Mldsa87.Masked.Witness.Spec
import Rime.Mldsa87.Proof.Closed.Layers
import Rime.Mldsa87.Proof.FewerAttempts.Entries
import Rime.Proof.Lemmas.Hybrids.TNSound2
open Common.Hop Rime.Mldsa87.Encoding
noncomputable section
set_option exponentiation.threshold 2700
namespace Rime.Mldsa87.MaskedForm.Model.Closed
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
open Rime.Mldsa87.MaskedForm
open Rime.Lemmas.Hybrids.TN (expUp1 exp_le_expUp1)
variable {ρ : Row} {W : World ρ.n} {Q : ℕ}
theorem end_pow (S : Size Q) {v f} (L : Lin v f) {F : Core.Frame} {D} (h : f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) ≤ Q)
    {e : ℝ} (he : selfTarget ((Core.toSis F).run D) ^ expo ρ ≤ e ∨
      forge (fun _ => unif _) (Mldsa87.rename ((Core.toMu F).run D)) ^ expo ρ + eps Q ≤ e) : Core.endAdv F v D ^ expo ρ ≤ e := by
  obtain ⟨p0, p1, p2⟩ := (expo_mem ρ)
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
    exact (rpow_le_rpow_of_exponent_ge ε ε1 (by linarith only [p2] : 1 ≤ 2 * expo ρ)).trans (le_of_eq (rpow_one _))
structure Sizes (ρ : Row) : Prop where
  (t : 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n) (n : ρ.n ≤ 8) (K : ρ.K ≤ 240) (P : ρ.n.choose (ρ.t - 1) ≤ if ρ.n ≤ 5 then 10 else 70)
theorem room (z : Sizes ρ) (W : World ρ.n) (N : ℕ) : let n := calls (setting ρ W) (Share.work ρ) (2 * N)
    2 ^ 17 * n ≤ moves ρ * (N + 1) ∧ calls (setting ρ W) (Share.work ρ) n + 8 * n ≤ moves ρ * (N + 1) ∧
    calls (setting ρ W) (Share.work ρ) N ≤ moves ρ * (N + 1) ∧
    64 + 2 * Share.mine ρ (2 * N + 2) + 2 * ((Share.work ρ + 1) * (2 * N + 2)) ≤ moves ρ * (N + 1) := by
  intro n
  have a := (Costs.parts_length (setting ρ W)).trans z.P
  have k : ρ.K + 1 ≤ 241 := by have := z.K; omega
  have w : Share.work ρ ≤ 9640 := (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 40 by have := z.n; omega) k).trans (by norm_num)
  have n₃ : Share.mine ρ (2 * N + 2) ≤ 9640 * (2 * N + 2 + 2) := Nat.mul_le_mul_right _ w
  have a₃ : (Share.work ρ + 1) * (2 * N + 2) ≤ 9641 * (2 * N + 2) := Nat.mul_le_mul_right _ (by omega)
  have by_work (u : ℕ) (uu : work (setting ρ W) (Share.work ρ) ≤ u) : n ≤ u * (2 * N + 2) ∧
      calls (setting ρ W) (Share.work ρ) N ≤ u * (N + 2) ∧ calls (setting ρ W) (Share.work ρ) n ≤ u * (n + 2) :=
    ⟨Nat.mul_le_mul_right _ uu, Nat.mul_le_mul_right _ uu, Nat.mul_le_mul_right _ uu⟩
  have b := z.n
  unfold moves; split_ifs at a ⊢ with h
  · have w' : Share.work ρ ≤ 8194 := (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by omega) k).trans (by norm_num)
    have wd : (setting ρ W).width + 1 ≤ 16 := by unfold Setting.width; change ρ.n + _ + 1 ≤ 16; omega
    obtain ⟨M, M₀, M₂⟩ := by_work 92850 (by have := Nat.pow_le_pow_left wd 2; unfold work; omega)
    omega
  · have wd : (setting ρ W).width + 1 ≤ 79 := by unfold Setting.width; change ρ.n + _ + 1 ≤ 79; omega
    obtain ⟨M, M₀, M₂⟩ := by_work 1296400 (by have := Nat.pow_le_pow_left wd 2; unfold work; omega)
    omega
theorem overhead_ge (W : World ρ.n) : 2 ^ 22 * W.qRun ≤ overhead W ∧ 2 ^ 22 * W.qS ≤ overhead W ∧ 2 ^ 22 * (W.qOff / 2 ^ 30) ≤ overhead W :=
  ⟨Nat.mul_le_mul_left _ (le_max_left _ _), Nat.mul_le_mul_left _ ((le_max_left _ _).trans (le_max_right _ _)),
    Nat.mul_le_mul_left _ ((le_max_right _ _).trans (le_max_right _ _))⟩
theorem overhead_le (cap : Capped W) : overhead W ≤ 2 ^ 86 := by
  obtain ⟨a, b, -, c⟩ := cap
  unfold overhead; omega
theorem size_ge (W : World ρ.n) (whole : Bool) (q N : ℕ) : 2 ^ 35 ≤ size ρ W whole q N := by
  unfold size moves; split_ifs <;> omega
theorem runs_le (W : World ρ.n) (whole : Bool) (q N : ℕ) : 2 ^ 22 * W.qRun ≤ size ρ W whole q N :=
  (overhead_ge W).1.trans (Nat.le_add_left _ _)
theorem weight_le {whole : Bool} {j k : ℕ} (h : j ≤ k) (q : ℕ) : Wide.weight whole j * q ≤ Wide.weight whole k * q :=
  Nat.mul_le_mul_right _ (by unfold Wide.weight; split_ifs <;> omega)
theorem le_weight (whole : Bool) (k q : ℕ) : q ≤ Wide.weight whole (k + 1) * q :=
  Nat.le_mul_of_pos_left _ (by unfold Wide.weight; split_ifs <;> omega)
theorem lin_typed (whole : Bool) (q : ℕ) : Lin (Wide.typedGains whole (Gains.counted q)) fun k n => Wide.weight whole (k + 1) * q + n :=
  (((lin_counted q).under (Wide.weight whole) 0).under (· + 1) 0).congr fun _ _ => by simp
theorem lin_dealt (whole : Bool) (G : Setting) (w q N : ℕ) : Lin (Wide.dealtGains whole G w (Gains.counted q) N)
    fun k n => Wide.weight whole (max k (width G)) * q + (n + k * ((w + 1) * (N + 2))) :=
  (((lin_counted q).under (Wide.weight whole) 0).under (max · (width G)) ((w + 1) * (N + 2))).congr fun _ _ => by simp
theorem both_le {q N : ℕ} {whole : Bool} (S : Size (size ρ W whole q N)) (z : Sizes ρ) (c : Caps ρ W) {k Λ flip E}
    (u : Nums ρ k Λ flip E) (H : Plain ρ W k Λ flip) {weak : Bool} (hm : E * (1 + 1 / 2 ^ 17) ≤ mlweFactor ρ)
    (hl : E * (1 + 1 / 2 ^ 17) * (if weak then 1 else (flip : ℝ) / 1000) ≤ endFactor ρ weak) (few : #W.C < ρ.t)
    {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {w : Wire (setting ρ W)} {A : Wide.Both (Joined.code w)} {a : Advantages}
    (K : Covers C' ld weak ((Wide.toWide (Joined.code w) whole).run A) (eps (size ρ W whole q N)) a) :
    zero W (Gains.counted q) N + Joined.terms w whole C' ld (ch ρ) (claim weak) A (Gains.counted q) (2 * N) 0 ≤
      side ρ W weak (eps (size ρ W whole q N)) a := by
  unfold Joined.terms Wide.terms
  dsimp only
  generalize (Wide.toWide (Joined.code w) whole).run A = B at K ⊢
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps (size ρ W whole q N) := by linarith only [ε0]
  obtain ⟨r₁, r₂, r₃, r₄⟩ := room z W N
  set n := calls (setting ρ W) (Share.work ρ) (2 * N) with hn
  have κ : width (setting ρ W) ≤ ρ.t := max_le z.t.1 few
  have κ2 : 2 ≤ width (setting ρ W) := le_max_left _ _
  have κM : width (setting ρ W) * n ≤ 8 * n := Nat.mul_le_mul_right _ (κ.trans (z.t.2.trans z.n))
  have κq := weight_le (whole := whole) (Nat.succ_le_succ κ) q
  have κq' := weight_le (whole := whole) (κ.trans (Nat.le_succ _)) q
  have tq := weight_le (whole := whole) (show 1 + 1 ≤ ρ.t + 1 by have := z.t.1; omega) q
  have oq := le_weight whole ρ.t q
  simp only [Nat.succ_eq_add_one] at κq κq'
  have sz : size ρ W whole q N = Wide.weight whole (ρ.t + 1) * q + moves ρ * (N + 1) + overhead W := rfl
  obtain ⟨k₁, k₂, k₃⟩ := overhead_ge W
  have c₀ : 2 ^ 22 * W.qRun ≤ size ρ W whole q N := by omega
  have c₁ : 2 ^ 17 * n ≤ size ρ W whole q N := by omega
  have c₂ : Wide.weight whole (1 + 1) * q + n ≤ size ρ W whole q N := by omega
  have c₃ : Wide.weight whole (1 + 1) * q + (calls (setting ρ W) (Share.work ρ) n + 1 * n) ≤ size ρ W whole q N := by omega
  have c₄ : Wide.weight whole (width (setting ρ W) + 1) * q + (calls (setting ρ W) (Share.work ρ) n + width (setting ρ W) * n) ≤
      size ρ W whole q N := by omega
  have c₅ : Wide.weight whole (1 + 1) * q + 2 * n ≤ size ρ W whole q N := by omega
  have L := lin_counted q
  have L₁ := lin_typed whole q
  have L₃ := lin_dealt whole (setting ρ W) (Share.work ρ) q (2 * N)
  have g0 : 0 ≤ (if weak then 1 else (flip : ℝ) / 1000) := by split_ifs <;> positivity
  have E0 : 0 ≤ E * (1 + 1 / 2 ^ 17) := mul_nonneg ((exp_pos _).le.trans u.top) (by norm_num)
  have hf : ∀ j ≤ 2, ∀ m ≤ 2 ^ 22 * W.qS + 64 + 2 * Share.mine ρ (2 * N + 2),
      Wide.weight whole (max j (width (setting ρ W))) * q + (m + j * ((Share.work ρ + 1) * (2 * N + 2))) ≤ size ρ W whole q N :=
      fun j hj m hm => by
    rw [max_eq_right (hj.trans κ2), sz]
    have := Nat.mul_le_mul_right ((Share.work ρ + 1) * (2 * N + 2)) hj; omega
  have na : W.qS * ρ.K ≤ W.qS * 240 := Nat.mul_le_mul_left _ c.K
  obtain ⟨p0, p1, p2⟩ := (expo_mem ρ)
  have box (r : ℕ) : let X := 2 * eps (size ρ W whole q N) + 1 / Core.passRate (setting ρ W) * (mlweFactor ρ * a.mlwe r ^ expo ρ + endFactor ρ weak * a.last r +
      eps (size ρ W whole q N))
      0 ≤ X ∧ masked C' (ch ρ) weak ((Wide.planted (signer ρ W) C' ld r).run B)
        (Wide.dealtGains whole (setting ρ W) (Share.work ρ) (Gains.counted q) (2 * N)) (2 * N + 2) ≤ X := by
    have m := masked_le S L₃ c u H C' weak ((Wide.planted (signer ρ W) C' ld r).run B) (2 * N + 2) hf (by omega)
    have hq := hf 2 le_rfl (2 + 2 * (16 * ((480 + 1) * (W.qS * ρ.K)) + 16) + 2 * Share.mine ρ (2 * N + 2)) (by omega)
    have e := end_pow (F := Core.Many.frame ρ W 480) S (L₃.under (max · 2) (Share.mine ρ (2 * N + 2))) hq (K.last r)
    have e0 := rpow_nonneg (end_nonneg (F := Core.Many.frame ρ W 480) (D := boxStage C' ld r B) S
      (L₃.under (max · 2) (Share.mine ρ (2 * N + 2))) hq) (expo ρ)
    have x := rpow_le_rpow (abs_nonneg _) (K.mlwe r) p0
    have x0 := (rpow_nonneg (abs_nonneg _) (expo ρ)).trans x
    have l0 := e0.trans e
    have y := mul_le_mul hl e e0 ((mul_nonneg E0 g0).trans hl)
    have y0 := mul_nonneg ((mul_nonneg E0 g0).trans hl) l0
    have x1 := mul_nonneg (E0.trans hm) x0
    refine ⟨add_nonneg (by linarith only [ε]) (mul_nonneg (zero_le_one.trans c.P) (by linarith only [x1, y0, ε])), m.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (zero_le_one.trans c.P)))⟩
    rw [mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul hm x (rpow_nonneg (abs_nonneg _) _) (E0.trans hm)) y
  have cw : decide (claim weak = .weak) = weak := by cases weak <;> simp [claim]
  have cs : claim weak ≠ .strong := by cases weak <;> simp [claim]
  have i0 : 0 ≤ (W.qRun : ℝ) * eps (size ρ W whole q N) := mul_nonneg (Nat.cast_nonneg _) ε
  have n0 : 0 ≤ (ρ.n : ℝ) * eps (size ρ W whole q N) := mul_nonneg (Nat.cast_nonneg _) ε
  have kp (r : ℕ) : 0 ≤ a.kem r ∧ 0 ≤ a.prf r := ⟨(sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans (K.kem r),
    (sum_nonneg fun _ _ => abs_nonneg _).trans (K.prf r)⟩
  have t := terms_le (T := signer ρ W) (c := claim weak) (C' := C') (ld := ld) (A := keyStage B) (w := Share.work ρ) (N := 2 * N) S L₁ z.n c₀
    c₁ c₂ c₃
    (x := fun r => masked C' (ch ρ) weak ((Wide.planted (signer ρ W) C' ld r).run B)
        (Wide.dealtGains whole (setting ρ W) (Share.work ρ) (Gains.counted q) (2 * N)) (2 * N + 2) + 0)
    (Y := fun r => (1001 / 1000 * W.qRun + (3 * ρ.n + 5) / 2) * eps (size ρ W whole q N) + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (mlweFactor ρ * a.mlwe r ^ expo ρ + endFactor ρ weak * a.last r + eps (size ρ W whole q N)))
    (fun r => by have := (box r).1; have := kp r; dsimp only at *; linarith)
    fun r => (run_le S (L₁.under id n) z.n (show #W.C + 1 ≤ ρ.n by have := z.t.2; omega) c₀ c₁ c₃ c₄
      ((add_zero _).trans_le (box r).2) (box r).1).trans (by
        have a₁ := K.kem r; have a₂ := K.prf r
        unfold kemDistinguisher runStage at a₁; unfold prfDistinguisher runStage at a₂
        dsimp only at *; linarith only [a₁, a₂])
  have hd := heading_le (A := keyStage B) S L₁ z.n (n := 2 * n) c₅
  have z₀ : zero W (Gains.counted q) N ≤ eps (size ρ W whole q N) := by
    unfold zero; rw [L.search]
    exact max_le ε ((cnt (a := 1) (show 1 * q + _ ≤ size ρ W whole q N by rw [sz]; omega) 0 zero_le_one).2.trans (by norm_num))
  have hh : ((1 * q + 56 * n : ℕ) : ℝ) * (1 / 2 ^ 1400) ≤ 1 / 2 ^ 1144 * eps (size ρ W whole q N) :=
    (cnt (a := 1) (show 1 * q + 56 * n ≤ size ρ W whole q N by rw [sz]; omega) 1144 zero_le_one).2
  have id₁ := K.identity
  have id0 : 0 ≤ a.identity := (add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans id₁
  have s0 : 0 ≤ ∑ r ∈ range W.qG, ((1001 / 1000 * W.qRun + (3 * ρ.n + 5) / 2) * eps (size ρ W whole q N) + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (mlweFactor ρ * a.mlwe r ^ expo ρ + endFactor ρ weak * a.last r + eps (size ρ W whole q N))) :=
    sum_nonneg fun r _ => by have := (box r).1; have := kp r; dsimp only at *; linarith
  unfold identityForger identityForgerHeads at id₁
  unfold Wide.hidden side
  simp only [cw, if_neg cs, L.hideX, L.hideE]
  refine (add_le_add z₀ (flat (y := (74 + 2 * ρ.n + W.qRun / 2 ^ 15) * eps (size ρ W whole q N) + a.identity + _) ?_ (add_nonneg (add_nonneg
    (by linarith only [ε, i0, n0]) id0) s0))).trans (le_of_eq (by ring))
  unfold keyStage at t hd id₁
  linarith only [t, hd, hh, id₁, ε]
def spent (ρ : Row) (Λ : ℕ) : ℚ := 1792 * (ρ.K * ρ.n : ℕ) / 2 ^ 30 + (ρ.t * ρ.K + 1 : ℕ) / 94000 + Λ / 100 / order ρ
def peak (ρ : Row) (Λ : ℕ) : ℚ := expUp1 (spent ρ Λ / 2) ^ 2
theorem exp_spent {Λ : ℕ} (h : spent ρ Λ ≤ 2) : exp (spent ρ Λ) ≤ peak ρ Λ := by
  have a := exp_le_expUp1 (x := spent ρ Λ / 2) (by unfold spent; positivity) (by linarith only [h])
  have e : exp (spent ρ Λ : ℝ) = exp ((spent ρ Λ / 2 : ℚ) : ℝ) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e, peak, Rat.cast_pow]
  exact pow_le_pow_left₀ (exp_pos _).le a 2
def Meets (ρ : Row) (x : Num.Entry) : Prop := 1000 ≤ x.flip ∧ x.flip ≤ 7000 ∧ ∀ y ∈ x.lam, spent ρ y.2 ≤ 2 ∧
  peak ρ y.2 * (1 + 1 / 2 ^ 17) ≤ (if ρ.dist = .uniform then 3 / 2 else 36 / 10) ∧
  peak ρ y.2 * (1 + 1 / 2 ^ 17) * (x.flip / 1000) ≤ if ρ.dist = .uniform then 52 / 10 else 20
theorem entry : ∀ ρ ∈ allowed, Sizes ρ ∧ ∃ x, (ρ, x) ∈ Num.entries ∧ ∃ K, ρ.K ≤ K ∧ Meets { ρ with K := K } x := by
  have d : ∀ p ∈ rows.zip Num.table, Meets p.1 p.2 := by unfold Meets; decide +kernel
  intro ρ hρ
  obtain ⟨x, m⟩ := Num.entry_of ρ hρ
  obtain ⟨a, b, c, f⟩ := (by decide +kernel : ∀ ρ ∈ allowed, (2 ≤ ρ.t ∧ ρ.t ≤ ρ.n) ∧ ρ.n ≤ 8 ∧ ρ.K ≤ 240 ∧
    ρ.n.choose (ρ.t - 1) ≤ if ρ.n ≤ 5 then 10 else 70) ρ hρ
  exact ⟨⟨a, b, c, f⟩, x, m, Num.entries_of (P := fun p => ∃ K, p.1.K ≤ K ∧ Meets { p.1 with K := K } p.2)
    (fun p hp _ _ b => ⟨p.1.K, b, d p hp⟩) _ m⟩
theorem rate_le (G : Setting) : Core.passRate G ≤ 1 := by
  unfold Core.passRate; split_ifs
  · exact le_rfl
  · refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one]; unfold Constants.chance
    exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)))
theorem row_le (U : Num.Claims) (P : Bound.Passes) (hρ : ρ ∈ allowed) (cap : Capped W) (few : #W.C < ρ.t) {q N : ℕ} {whole : Bool}
    (hQ : size ρ W whole q N ≤ 2 ^ 256) {weak : Bool} {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {w : Wire (setting ρ W)}
    {A : Wide.Both (Joined.code w)} {a : Advantages}
    (K : Covers C' ld weak ((Wide.toWide (Joined.code w) whole).run A) (eps (size ρ W whole q N)) a) :
    zero W (Gains.counted q) N + Joined.terms w whole C' ld (ch ρ) (claim weak) A (Gains.counted q) (2 * N) 0 ≤
      side ρ W weak (eps (size ρ W whole q N)) a := by
  obtain ⟨z, x, hx, K₀, hK, f0, f1, l⟩ := entry ρ hρ
  obtain ⟨len, pl⟩ := U.2.2 (ρ, x) hx
  have c : #W.C < x.lam.length := len ▸ few
  have H : Plain ρ W (Core.Many.most ρ W * ρ.K + 1) (x.lam[#W.C]).2 x.flip := by
    have e : Num.order ρ true = order ρ := by simp [Num.order, order]
    unfold Plain; rw [← e]
    exact pl W true cap.2.2.2 _ (List.getElem?_eq_getElem c)
  obtain ⟨s, m₁, m₂⟩ := l _ (List.getElem_mem c)
  have most : ((Core.Many.most ρ W * ρ.K + 1 : ℕ) : ℝ) ≤ (ρ.t * K₀ + 1 : ℕ) :=
    Nat.cast_le.2 (Nat.succ_le_succ (Nat.mul_le_mul (min_le_left _ _) hK))
  have all : ((ρ.K * ρ.n : ℕ) : ℝ) ≤ (K₀ * ρ.n : ℕ) := Nat.cast_le.2 (Nat.mul_le_mul_right _ hK)
  have top : exp (1792 * (ρ.K * ρ.n : ℕ) / 2 ^ 30 + (Core.Many.most ρ W * ρ.K + 1 : ℕ) / 94000 + (x.lam[#W.C]).2 / 100 / order ρ) ≤
      peak { ρ with K := K₀ } (x.lam[#W.C]).2 := by
    refine (exp_le_exp.2 ?_).trans (exp_spent s)
    unfold spent; simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    have o : order { ρ with K := K₀ } = order ρ := rfl
    rw [o]; linarith only [most, all]
  have a₁ : (peak { ρ with K := K₀ } (x.lam[#W.C]).2 : ℝ) * (1 + 1 / 2 ^ 17) ≤ mlweFactor ρ := by
    have := (Rat.cast_le (K := ℝ)).2 m₁
    unfold mlweFactor; split_ifs at this ⊢ <;> (push_cast at this; linarith only [this])
  have p := P ρ hρ W
  have pk := (exp_pos _).le.trans top
  refine both_le ⟨size_ge W whole q N, hQ⟩ z ⟨z.n, z.K, cap.1, cap.2.1, cap.2.2.1, cap.2.2.2, one_le_one_div p (rate_le _)⟩
    ⟨top, ?_, f0, f1⟩ H a₁ ?_ few K
  · have : mlweFactor ρ ≤ 4 := by unfold mlweFactor; split_ifs <;> norm_num
    linarith only [a₁, this, pk]
  · unfold endFactor; cases weak
    · simp only [Bool.false_eq_true, if_false]
      have := (Rat.cast_le (K := ℝ)).2 m₂
      split_ifs at this ⊢ <;> (push_cast at this; linarith only [this])
    · simpa using a₁
theorem one_le_side {weak : Bool} {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {B : Inner ρ W} {a : Advantages} {ε : ℝ} (h : 0 ≤ ε)
    (K : Covers C' ld weak B ε a) : ε ≤ side ρ W weak ε a := by
  have id0 : 0 ≤ a.identity := (add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans K.identity
  have i0 : 0 ≤ (W.qRun : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h
  have P0 : 0 ≤ Core.passRate (setting ρ W) := by unfold Core.passRate; split_ifs; exacts [zero_le_one, ENNReal.toReal_nonneg]
  have n0 : 0 ≤ (ρ.n : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h
  have f0 : 0 ≤ mlweFactor ρ := by unfold mlweFactor; split_ifs <;> norm_num
  have l0 : 0 ≤ endFactor ρ weak := by unfold endFactor; split_ifs <;> first | exact f0 | norm_num
  have s0 : 0 ≤ ∑ r ∈ range W.qG, ((1001 / 1000 * W.qRun + (3 * ρ.n + 5) / 2) * ε + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (mlweFactor ρ * a.mlwe r ^ expo ρ + endFactor ρ weak * a.last r + ε)) := sum_nonneg fun r _ => by
    have k0 : 0 ≤ a.kem r := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans (K.kem r)
    have p0 : 0 ≤ a.prf r := (sum_nonneg fun _ _ => abs_nonneg _).trans (K.prf r)
    have m0 : 0 ≤ a.mlwe r := (abs_nonneg _).trans (K.mlwe r)
    have e0 : 0 ≤ a.last r := (K.last r).elim (rpow_nonneg ENNReal.toReal_nonneg _).trans
      (add_nonneg (rpow_nonneg ENNReal.toReal_nonneg _) h).trans
    positivity
  unfold side; linarith only [id0, i0, n0, s0, h]
theorem claim_of (H : Counted) (U : Num.Claims) (P : Bound.Passes) : Claim := by
  intro ρ hρ W C' ld fit cap x k weak q N w whole A hx hk hw hq hN ε
  have ok : (ch ρ).Ok := ⟨by unfold ch order; split_ifs <;> norm_num, by norm_num [ch], by norm_num [ch], by norm_num [ch]⟩
  have few : #W.C < ρ.t := (card_le_card fit.sub).trans_lt (by
    have e : #C'.1 = ρ.t - 1 := C'.2; have := (entry ρ hρ).1.t.1; change #C'.1 < ρ.t; omega)
  have ε0 : 0 ≤ ε := by unfold ε eps; positivity
  by_cases hQ : size ρ W whole q N ≤ 2 ^ 256
  · obtain ⟨b₁, b₂⟩ := (H ρ hρ W C' ld (ch ρ) fit ok x k weak (Gains.counted q) N hx hk).2 w hw whole A ⟨q, rfl, hq⟩ hN
    exact ⟨fun a K => b₂.trans (sum_le_sum fun h hh => row_le (W := counting W h) U P hρ cap few hQ (K h (mem_sdiff.1 hh).2)),
      fun a K => b₁.trans (row_le U P hρ cap few hQ K)⟩
  · have ε1 : 1 ≤ ε := by
      have : (2 : ℝ) ^ 256 ≤ size ρ W whole q N := by exact_mod_cast (not_le.1 hQ).le
      unfold ε eps; linarith only [this]
    refine ⟨fun a K => (chance_le_one _ _).trans (ε1.trans ?_), fun a K => (chance_le_one _ _).trans (ε1.trans (one_le_side ε0 K))⟩
    have s (h) (hh : h ∈ univ \ W.C) : ε ≤ side ρ W weak ε (a h) := one_le_side (W := counting W h) ε0 (K h (mem_sdiff.1 hh).2)
    have m : W.h ∈ univ \ W.C := mem_sdiff.2 ⟨mem_univ _, fit.honest⟩
    exact (s _ m).trans (single_le_sum (f := fun h => side ρ W weak ε (a h)) (fun h hh => ε0.trans (s h hh)) m)
theorem figures : Figures := ⟨fun ρ => ⟨⟨(expo_mem ρ).2.2, (expo_mem ρ).2.1⟩, fun h => by unfold expo order; rw [if_pos h]; norm_num⟩,
  fun ρ W h => if_pos (h.elim (fun e => .inr fun _ => by simp [Row.keeps, e]) .inl)⟩
end Rime.Mldsa87.MaskedForm.Model.Closed
