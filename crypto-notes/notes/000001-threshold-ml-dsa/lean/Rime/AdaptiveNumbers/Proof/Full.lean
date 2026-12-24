import Rime.AdaptiveNumbers.Statement
import Rime.Proof.Identity.Game.All
import Rime.Proof.Top
/-! # The static bound with numbers on whole streams -/
open Common.Hop Rime.Num
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.AdaptiveNumbers
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Model Rime.Model.Closed
variable {ρ : Row} {W : World ρ.n}

structure Covers (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (weak : Bool) (B : Typed ρ W) (ε : ℝ) (a : Advantages) : Prop where
  identity : ∑ i, euf W.identity ((toSigner W.identity i).run ((Shell.toEuf (signer ρ W)).run B)) +
    ∑ i, euf W.identity ((toSigner W.identity i).run ((Shell.toEuf (signer ρ W)).run ((Whole.toRec (signer ρ W)).run B))) ≤ a.identity
  kem : ∀ r, ∑ j ∈ range (ρ.n ^ 2), ∑ i, cca W.kem ((toPair W.kem (ρ.n ^ 2) j i).run
    ((toKem (signer ρ W) (Model.claim weak) C' ld).run (runStage C' ld r B))) ≤ a.kem r
  prf : ∀ r, ∑ i, prf W.prf (prfDistinguisher weak C' ld r i B) ≤ a.prf r
  mlwe : ∀ r, mlweAt ρ.dist.exact (mlweDistinguisher weak C' ld r B) ≤ a.mlwe r
  last : ∀ r, selfTarget (selfTargetSolver C' ld r B) ^ expo ≤ a.last r ∨
    forge (fun _ => unif _) (keyOnlyForger C' ld r B) ^ expo + ε ≤ a.last r
theorem sized (z : Sizes ρ) : Share.work ρ ≤ 8330 ∧ ∀ n, calls (setting ρ W) (Share.work ρ) n ≤ 92850 * (n + 2) := by
  have w : Share.work ρ ≤ 8330 := (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by have := z.n; omega) (show ρ.K + 1 ≤ 245 by have := z.K; omega)).trans (by norm_num)
  have wd : (setting ρ W).width + 1 ≤ 16 := by
    have a := (Costs.parts_length (setting ρ W)).trans z.P; have b := z.n; unfold Setting.width; change ρ.n + _ + 1 ≤ 16; omega
  have uu : work (setting ρ W) (Share.work ρ) ≤ 92850 := by have := Nat.pow_le_pow_left wd 2; unfold work; omega
  exact ⟨w, fun _ => Nat.mul_le_mul_right _ uu⟩
theorem typed_le {v f} {p N Q : ℕ} (L : Lin v f) (hp : ∀ j ≤ ρ.t, ∀ m, f j m ≤ p + m) (S : Size Q) (sz : p + 34000000000 * (N + 1) + 2 ^ 86 ≤ Q)
    (z : Sizes ρ) (c : Caps ρ W) {k Λ flip} (u : Nums k Λ flip) (H : Plain ρ W k Λ flip)
    {weak : Bool} (hl : 151 / 100 * (if weak then 1 else (flip : ℝ) / 1000) ≤ Model.Closed.endFactor ρ weak) (few : #W.C < ρ.t)
    {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {B : Typed ρ W} {a : Advantages} (K : Covers C' ld weak B (eps Q) a) :
    0 ≤ side ρ W weak (eps Q) a - 3 / 2 * eps Q ∧
    termsMasked solvers C' ch (Model.claim weak) ld B v (2 * N) + Whole.heading B v (2 * calls (setting ρ W) (Share.work ρ) (2 * N)) ≤
      side ρ W weak (eps Q) a - 3 / 2 * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  obtain ⟨w, cl⟩ := sized (W := W) z
  have M := cl (2 * N)
  have M₂ := cl (calls (setting ρ W) (Share.work ρ) (2 * N))
  generalize hn : calls (setting ρ W) (Share.work ρ) (2 * N) = n at *
  have κ : width (setting ρ W) ≤ ρ.t := max_le z.t.1 few
  have κ2 : 2 ≤ width (setting ρ W) := le_max_left _ _
  have κM : width (setting ρ W) * n ≤ 5 * n := Nat.mul_le_mul_right _ (κ.trans z.t.2)
  have n₃ : Share.mine ρ (2 * N + 2) ≤ 8330 * (2 * N + 2 + 2) := Nat.mul_le_mul_right _ w
  have a₃ : (Share.work ρ + 1) * (2 * N + 2) ≤ 8331 * (2 * N + 2) := Nat.mul_le_mul_right _ (by omega)
  have t1 : 1 ≤ ρ.t := by have := z.t.1; omega
  have c₁ : 2 ^ 17 * n ≤ Q := by omega
  have c₂ : f 1 n ≤ Q := (hp 1 t1 _).trans (by omega)
  have c₃ : f 1 (calls (setting ρ W) (Share.work ρ) n + 1 * n) ≤ Q := (hp 1 t1 _).trans (by omega)
  have c₄ : f (width (setting ρ W)) (calls (setting ρ W) (Share.work ρ) n + width (setting ρ W) * n) ≤ Q := (hp _ κ _).trans (by omega)
  have c₅ : f 1 (2 * n) ≤ Q := (hp 1 t1 _).trans (by omega)
  have L₃ := L.under (max · (width (setting ρ W))) ((Share.work ρ + 1) * (2 * N + 2))
  have g0 : 0 ≤ (if weak then 1 else (flip : ℝ) / 1000) := by split_ifs <;> positivity
  have hf : ∀ j ≤ 2, ∀ m ≤ 2 ^ 86 + 2 * Share.mine ρ (2 * N + 2),
      f (max j (width (setting ρ W))) (m + j * ((Share.work ρ + 1) * (2 * N + 2))) ≤ Q := fun j hj m hm => by
    rw [max_eq_right (hj.trans κ2)]
    have := Nat.mul_le_mul_right ((Share.work ρ + 1) * (2 * N + 2)) hj
    exact (hp _ κ _).trans (by omega)
  have na : W.qS * ρ.K ≤ 244 * 2 ^ 64 := (Nat.mul_le_mul c.Qs c.K).trans (by norm_num)
  obtain ⟨p0, p1, p2⟩ := expo_mem
  have box (r : ℕ) : let X := 2 * eps Q + 1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo +
      Model.Closed.endFactor ρ weak * a.last r + eps Q)
      0 ≤ X ∧ masked C' ch weak ((toDealt (signer ρ W) C' ld r).run B) (v.under (max · (width (setting ρ W)))
        ((Share.work ρ + 1) * (2 * N + 2))) (2 * N + 2) ≤ X := by
    have m := masked_le S L₃ c u H C' weak ((toDealt (signer ρ W) C' ld r).run B) (2 * N + 2) hf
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
  have cw : decide (Model.claim weak = .weak) = weak := by cases weak <;> simp [Model.claim]
  have cs : Model.claim weak ≠ .strong := by cases weak <;> simp [Model.claim]
  have i0 : 0 ≤ (W.qRun : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have kp (r : ℕ) : 0 ≤ a.kem r ∧ 0 ≤ a.prf r := ⟨(sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans (K.kem r),
    (sum_nonneg fun _ _ => abs_nonneg _).trans (K.prf r)⟩
  subst hn
  have t := terms_le (T := signer ρ W) (c := Model.claim weak) (C' := C') (ld := ld) (A := B) (w := Share.work ρ) (N := 2 * N) S L z.n c.Ni
    c₁ c₂ c₃
    (x := fun r => masked C' ch weak ((toDealt (signer ρ W) C' ld r).run B) (v.under (max · (width (setting ρ W)))
        ((Share.work ρ + 1) * (2 * N + 2))) (2 * N + 2) + 0)
    (Y := fun r => (1001 / 1000 * W.qRun + 10) * eps Q + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + Model.Closed.endFactor ρ weak * a.last r + eps Q))
    (fun r => by have := (box r).1; have := kp r; dsimp only at *; linarith)
    fun r => (run_le S (L.under id _) z.n (show #W.C + 1 ≤ 5 by have := z.t.2; omega) c.Ni c₁ c₃ c₄
      ((add_zero _).trans_le (box r).2) (box r).1).trans (by
        have a₁ := K.kem r; have a₂ := K.prf r
        unfold runStage at a₁; unfold prfDistinguisher runStage at a₂
        dsimp only at *; linarith only [a₁, a₂])
  have hd := heading_le (A := B) S L z.n c₅
  have id₁ := K.identity
  have id0 : 0 ≤ a.identity := (add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans id₁
  have s0 : 0 ≤ ∑ r ∈ range W.qG, ((1001 / 1000 * W.qRun + 10) * eps Q + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + Model.Closed.endFactor ρ weak * a.last r + eps Q)) :=
    sum_nonneg fun r _ => by have := (box r).1; have := kp r; dsimp only at *; linarith
  unfold termsMasked Bound.whole Closed.side
  simp only [cw, if_neg cs]
  exact ⟨by linarith only [id0, s0, i0, ε], by linarith only [t, hd, id₁, ε]⟩
theorem row_le {v f} {p N Q : ℕ} (L : Lin v f) (hp : ∀ j ≤ ρ.t, ∀ m, f j m ≤ p + m) (S : Size Q) (sz : p + 34000000000 * (N + 1) + 2 ^ 86 ≤ Q)
    (hρ : ρ ∈ allowed) (cap : Model.Closed.Capped W) (few : #W.C < ρ.t) {weak : Bool} {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {B : Typed ρ W}
    {a : Advantages} (K : Covers C' ld weak B (eps Q) a) : 0 ≤ side ρ W weak (eps Q) a - 3 / 2 * eps Q ∧
    termsMasked solvers C' ch (Model.claim weak) ld B v (2 * N) + Whole.heading B v (2 * calls (setting ρ W) (Share.work ρ) (2 * N)) ≤
      side ρ W weak (eps Q) a - 3 / 2 * eps Q := by
  obtain ⟨z, x, hx, l, f0, f1⟩ := entry ρ hρ
  obtain ⟨len, pl⟩ := Rime.Num.claims.2.2.2.2 (ρ, x) hx
  have c : #W.C < x.lam.length := len ▸ few
  have H : Plain ρ W (Core.Many.most ρ W * ρ.K + 1) (x.lam[#W.C]).2 x.flip := by
    have e : ((Num.order true : ℕ) : ℝ) = 4096 := by norm_num [Num.order]
    unfold Closed.Plain; rw [← e]
    exact pl W true cap.2.2.2 _ (List.getElem?_eq_getElem c)
  have most : Core.Many.most ρ W * ρ.K ≤ 5 * 244 := Nat.mul_le_mul ((min_le_left _ _).trans z.t.2) z.K
  have p := Bound.passes.2 ρ hρ W
  refine typed_le L hp S sz z ⟨z.n, z.K, cap.1, cap.2.1, cap.2.2.1, cap.2.2.2, one_le_one_div p (rate_le _)⟩
    ⟨by omega, l _ (List.getElem_mem c), f0, f1.trans (by split_ifs <;> norm_num)⟩ H ?_ few K
  unfold Model.Closed.endFactor; cases weak
  · simp only [Bool.false_eq_true, if_false]
    split_ifs at f1 ⊢ <;> (have : (x.flip : ℝ) ≤ _ := Nat.cast_le.2 f1; push_cast at this; linarith only [this])
  · simp
theorem eps_le_side {weak : Bool} {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {B : Typed ρ W} {a : Advantages} {ε : ℝ} (h : 0 ≤ ε)
    (K : Covers C' ld weak B ε a) : ε ≤ side ρ W weak ε a := by
  have id0 : 0 ≤ a.identity := (add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans K.identity
  have i0 : 0 ≤ (W.qRun : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h
  have P0 : 0 ≤ Core.passRate (setting ρ W) := by unfold Core.passRate; split_ifs; exacts [zero_le_one, ENNReal.toReal_nonneg]
  have l0 : 0 ≤ Model.Closed.endFactor ρ weak := by unfold Model.Closed.endFactor; split_ifs <;> norm_num
  have s0 : 0 ≤ ∑ r ∈ range W.qG, ((1001 / 1000 * W.qRun + 10) * ε + a.kem r + a.prf r +
      1 / Core.passRate (setting ρ W) * (151 / 100 * a.mlwe r ^ expo + Model.Closed.endFactor ρ weak * a.last r + ε)) := sum_nonneg fun r _ => by
    have k0 : 0 ≤ a.kem r := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans (K.kem r)
    have p0 : 0 ≤ a.prf r := (sum_nonneg fun _ _ => abs_nonneg _).trans (K.prf r)
    have m0 : 0 ≤ a.mlwe r := (abs_nonneg _).trans (K.mlwe r)
    have e0 : 0 ≤ a.last r := (K.last r).elim (rpow_nonneg ENNReal.toReal_nonneg _).trans
      (add_nonneg (rpow_nonneg ENNReal.toReal_nonneg _) h).trans
    positivity
  unfold Closed.side; linarith only [id0, i0, s0, h]

/-- The gains of q calls under the three layers from whole streams to typed points. -/
theorem lin_full (q : ℕ) : Lin (((Shake.spotted (Gains.counted q)).under (· + 1) 0).under (Whole.weight true) 0)
    fun k n => (k + 2) * q + n := by
  have L := (((lin_counted q).under (max · 1) 0).under (· + 1) 0).under (Whole.weight true) 0
  have e : (fun k n => max (Whole.weight true k + 1) 1 * q + (n + k * 0 + Whole.weight true k * 0 + (Whole.weight true k + 1) * 0)) =
      fun k n => (k + 2) * q + n := funext fun k => funext fun n => by simp [Whole.weight]
  exact e ▸ L
theorem full_le (hρ : ρ ∈ allowed) {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} (fit : Bound.Fit C' ld) (cap : Model.Closed.Capped W)
    {k : Model.Counts} (hk : k.Under W) {w : Encoding.Wire (setting ρ W)} (hw : Wired w) (weak : Bool) {q N Q : ℕ}
    (sz : (ρ.t + 2) * q + 34000000000 * (N + 1) + 2 ^ 86 ≤ Q) {A : Player (Shake.full (code w)) (Output ρ W)}
    (b : (Gains.counted q).Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) {a : Advantages}
    (K : Covers C' ld weak (Shake.typedOf A) (eps Q) a) : chance checks (Shake.full (code w)) k False weak A ≤ side ρ W weak (eps Q) a := by
  have ε0 : 0 ≤ eps Q := by unfold eps; positivity
  by_cases hQ : Q ≤ 2 ^ 256
  swap
  · have : (2 : ℝ) ^ 256 ≤ Q := by exact_mod_cast (not_le.1 hQ).le
    exact (chance_le_one _ _).trans (le_trans (by unfold eps; linarith only [this]) (eps_le_side ε0 K))
  have ok : ch.Ok := ⟨by norm_num [ch], by norm_num [ch], by norm_num [ch], by norm_num [ch]⟩
  obtain ⟨z, -⟩ := entry ρ hρ
  have few : #W.C < ρ.t := (card_le_card fit.sub).trans_lt (by
    have e : #C'.1 = ρ.t - 1 := C'.2; have := z.t.1; change #C'.1 < ρ.t; omega)
  have S : Size Q := ⟨by omega, hQ⟩
  obtain ⟨y0, y⟩ := row_le (p := (ρ.t + 2) * q) (lin_full q)
    (fun j hj m => Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) S sz hρ cap few K
  refine (Shake.full_le ρ hρ W C' ld ch fit ok checks k weak _ N (.inl rfl) hk w hw A (pos_counted q) b n).trans ?_
  have L₁ := (lin_counted q).under (max · 1) 0
  have L₂ := L₁.under (· + 1) 0
  have M₀ := (sized (W := W) z).2 N
  have tq : (ρ.t + 2) * q = ρ.t * q + 2 * q := add_mul ..
  have z₀ : zero W ((Shake.spotted (Gains.counted q)).under (· + 1) 0) N ≤ eps Q := by
    unfold zero Shake.spotted; rw [L₂.search]
    exact max_le ε0 ((cnt (Q := Q) (a := 1) (by simp; omega) 0 zero_le_one).2.trans (by norm_num))
  have hh : ((max 1 1 * q + (30 * calls (setting ρ W) (Share.work ρ) N + 1 * 0) : ℕ) : ℝ) * (1 / 2 ^ 1400) ≤ 1 / 2 ^ 1144 * eps Q :=
    (cnt (a := 1) (by simp; omega) 1144 zero_le_one).2
  unfold Shake.onFull Wide.hidden onBytes
  unfold Shake.typedOf at y
  unfold Shake.spotted at *
  simp only [L₁.hideX, L₁.hideE]
  exact Closed.flat (by linarith only [z₀, y, hh, ε0]) (by linarith only [y0, ε0])
end Rime.AdaptiveNumbers
