import Ml87.ShortLived.Proof.EnvPlan
import Ml87.ShortLived.Proof.Copies
import Ml87.ShortLived.Proof.Returns
import Ml87.ShortLived.Proof.Deconvolves
import Ml87.Common.Tools.GaussConv
import Ml87.Common.Ladder.Proof.Convolve
-- A copy of `ShortLived.Proof.EnvIdeal` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The ideal half of the step from real to ideal

From real hints to hints from a noisy copy (as `ShortLived.Proof.Copies`), the split of the share given its copy into a
Gaussian of width `σ₀` and the rest (`Common.Gauss.conv_gauss` at `α = 2`), which makes the run that of `toKeyEnv` on an
MLWE-G sample, and back from the copy to real hints on a share that a uniform key does not hold (as
`ShortLived.Proof.Returns`). -/
noncomputable section
namespace ShortLived.Env.Plan
open Common Common.Ladder ShortLived ShortLived.Many ShortLived.Hints Classical Finset Function MeasureTheory
open scoped ENNReal
variable {S : Signer} {W : Widths} {α : Type} (fin : Test α)

/-- The run of `Env`'s simulated signer on the image `t` and the hints `hs`, with the last test. -/
def onImageEnv (𝒜 : Adversary S α) (a : Rho × Mat) (x : (ℕ → Out) × (ℕ → Fin 256 → ℤ)) (t : Vec 8 Fq)
    (hs : Fin S.cap → Pair) : Prg Prop := do
  let r ← (𝒜 a).serve (simHost S a ⟨fun o => (t + o, t), x.1, x.2, kept S x.2,
    fun k => if h : k < S.cap then hs ⟨k, h⟩ else 0⟩) .empty
  (fin r.1 (r.2.t.map (·.1)) (digests r.2.sessions)).via (look r.2.table)

/-- The real source draws the share with its hints at once. -/
theorem real_sameEnv (𝒜 : Adversary S α) (a : Rho × Mat) (x : (ℕ → Out) × (ℕ → Fin 256 → ℤ)) (t : Pair → Vec 8 Fq) :
    Same (do let s ← sample (gauss₂ W.s1 W.s2); let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
             onImageEnv fin 𝒜 a x (t s) fun k => (scale (kept S x.2 k) s.1 + (ys k).1, scale (kept S x.2 k) s.2 + (ys k).2))
      (do let y ← sample (realHints W fun k : Fin S.cap => kept S x.2 k); onImageEnv fin 𝒜 a x (t y.1) y.2) :=
  .symm ((Same.sample_bind _ _ _).trans (Same.right _ fun _ => (Same.sample_bind _ _ _).trans
    (Same.right _ fun _ => Same.sample_pure _ _)))

theorem copiesEnv {eS μ : ℝ} (fit : S.Fit W eS μ) (𝒜 : Adversary S α) :
    Pr (fixedGame S W fin .real 𝒜) ≤ Many.chi S * Pr (fixedGame S W fin .copy 𝒜) := by
  obtain ⟨-, s1, s2, y1, y2, hB⟩ := fit.widths
  rw [← rom_pr, ← rom_pr]
  change World.rom.env.Pr _ ≤ Many.chi S * World.rom.env.Pr _
  refine Plan.pr_le_mul World.rom.env (Real.exp_pos _).le fun s => Plan.win_bind_le_mul _ _ _ fun a s =>
    Plan.win_bind_le_mul_of _ (Plan.ahead_light S) _ fun x s hx => ?_
  refine (Plan.same_win _ (real_sameEnv fin 𝒜 a x (Common.image a.2)) s).trans_le ?_
  exact Plan.win_sample_le _ ((real_le_copy _ s1 s2 y1 y2 (by exact_mod_cast hB) (Plan.fills fit hx).1 (Plan.fills fit hx).2).mono
    (band_le S.cap)) (fun y => onImageEnv fin 𝒜 a x (Common.image a.2 y.1) y.2) s

/-! ## The split of the share given its copy -/
/-- A Gaussian of width `post` at any centre lies within a ratio of a Gaussian of width `σ₀` plus one of width `σ'` at that
centre, with `post² = σ₀² + σ'²` and `2 post ≤ σ₀ σ'`, in each coordinate. -/
theorem ratioLe_split {p1 p2 : ℝ} {σ0 σ' : ℝ × ℝ} (h01 : 0 < σ0.1) (h02 : 0 < σ0.2) (h11 : 0 < σ'.1) (h12 : 0 < σ'.2)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (e1 : p1 ^ 2 = σ0.1 ^ 2 + σ'.1 ^ 2) (e2 : p2 ^ 2 = σ0.2 ^ 2 + σ'.2 ^ 2)
    (w1 : 2 * p1 ≤ σ0.1 * σ'.1) (w2 : 2 * p2 ≤ σ0.2 * σ'.2) (u : Vec 7 ℝ × Vec 8 ℝ) :
    RatioLe (.ofReal (((1 + Common.Gauss.delta 2) / (1 - Common.Gauss.delta 2)) ^ 3840)) (gaussAt p1 p2 u)
      (conv (gauss₂ σ0.1 σ0.2) (gaussAt σ'.1 σ'.2 u)) := by
  have r : ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c → c ^ 2 = a ^ 2 + b ^ 2 → 2 * c ≤ a * b → ∀ v : ℝ,
      RatioLe (.ofReal ((1 + Common.Gauss.delta 2) / (1 - Common.Gauss.delta 2))) (gauss c v) (conv (gauss a 0) (gauss b v)) :=
    fun ha hb hc h2 hw v => by
      have := (Common.Gauss.conv_gauss ha hb hc h2 (le_refl 2 |>.trans' (by norm_num)) hw 0 v).2
      simpa only [zero_add] using this
  have hq : 0 ≤ (1 + Common.Gauss.delta 2) / (1 - Common.Gauss.delta 2) := by
    have := Common.Gauss.delta_nonneg 2
    have := Common.Gauss.delta_lt_one (show (1 : ℝ) ≤ 2 by norm_num)
    exact div_nonneg (by linarith) (by linarith)
  have key := ratioLe_indep₂ (fun i => r h01 h11 hp1 e1 w1 (u.1 i)) (fun i => r h02 h12 hp2 e2 w2 (u.2 i))
  rw [indep₂_conv] at key
  refine key.mono (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_mul (pow_nonneg hq _), ← pow_add]

/-- The share given its copy, with its hints, lies within the split's ratio of an MLWE-G secret plus the rest given the
copy, with the same hints. -/
theorem copiedShare_le_split (W : Widths) (B : ℝ) {n : ℕ} (cs : Fin n → Fin 256 → ℤ) {σ0 : ℝ × ℝ}
    (h01 : 0 < σ0.1) (h02 : 0 < σ0.2) (h11 : 0 < (rest W B σ0).1) (h12 : 0 < (rest W B σ0).2)
    (hp1 : 0 < Widths.post B W.s1 W.y1) (hp2 : 0 < Widths.post B W.s2 W.y2)
    (e1 : Widths.post B W.s1 W.y1 ^ 2 = σ0.1 ^ 2 + (rest W B σ0).1 ^ 2)
    (e2 : Widths.post B W.s2 W.y2 ^ 2 = σ0.2 ^ 2 + (rest W B σ0).2 ^ 2)
    (w1 : 2 * Widths.post B W.s1 W.y1 ≤ σ0.1 * (rest W B σ0).1) (w2 : 2 * Widths.post B W.s2 W.y2 ≤ σ0.2 * (rest W B σ0).2) :
    RatioLe (.ofReal (((1 + Common.Gauss.delta 2) / (1 - Common.Gauss.delta 2)) ^ 3840)) (copiedShare W B cs)
      ((gauss₂ σ0.1 σ0.2).bind fun u => (copiedWith W B (gaussAt (rest W B σ0).1 (rest W B σ0).2) cs).map
        fun y => (u + y.1, y.2)) := fun x => by
  have mr := measurable_gaussAt (rest W B σ0).1 (rest W B σ0).2
  have m : ∀ u, Measurable fun e => gaussAt (rest W B σ0).1 (rest W B σ0).2 (centre W B e) (x.1 - u) *
      hintMass W B cs e x.2 := fun u => ((mr _).comp (measurable_centre W B)).mul (measurable_hintMass W B cs _)
  rw [copiedShare, copiedWith_apply W B cs (measurable_gaussAt _ _), PMF.bind_apply]
  simp only [Plan.map_shift_apply, copiedWith_apply W B cs mr]
  simp only [← lintegral_const_mul _ (m _)]
  rw [← lintegral_tsum fun u => ((m u).const_mul _).aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => ?_
  simp only [← mul_assoc, ENNReal.tsum_mul_right]
  rw [← Plan.conv_apply]
  exact mul_le_mul_left (ratioLe_split h01 h02 h11 h12 hp1 hp2 e1 e2 w1 w2 (centre W B e) x.1) _

/-- The factor of the split. -/
abbrev splitFactor : ℝ := ((1 + Common.Gauss.delta 2) / (1 - Common.Gauss.delta 2)) ^ 3840

theorem splitEnv {σ0 : ℝ × ℝ} (hs : Splits S W σ0) (𝒜 : Adversary S α) :
    Pr (fixedGame S W fin .copy 𝒜) ≤ splitFactor *
      World.rom.Pr (do let a ← World.rom.matrix; toKeyEnv fin W σ0 𝒜 a (image a.2 (← sample (gauss₂ σ0.1 σ0.2)))) := by
  obtain ⟨h01, h02, l1, l2, w1, w2⟩ := hs
  have hp1 : 0 < Widths.post S.B W.s1 W.y1 := by linarith
  have hp2 : 0 < Widths.post S.B W.s2 W.y2 := by linarith
  have q1 : 0 < Widths.post S.B W.s1 W.y1 ^ 2 - σ0.1 ^ 2 := by nlinarith
  have q2 : 0 < Widths.post S.B W.s2 W.y2 ^ 2 - σ0.2 ^ 2 := by nlinarith
  have h11 : 0 < (rest W S.B σ0).1 := Real.sqrt_pos.2 q1
  have h12 : 0 < (rest W S.B σ0).2 := Real.sqrt_pos.2 q2
  have e1 : Widths.post S.B W.s1 W.y1 ^ 2 = σ0.1 ^ 2 + (rest W S.B σ0).1 ^ 2 := by
    rw [show (rest W S.B σ0).1 = √(Widths.post S.B W.s1 W.y1 ^ 2 - σ0.1 ^ 2) from rfl, Real.sq_sqrt q1.le]; ring
  have e2 : Widths.post S.B W.s2 W.y2 ^ 2 = σ0.2 ^ 2 + (rest W S.B σ0).2 ^ 2 := by
    rw [show (rest W S.B σ0).2 = √(Widths.post S.B W.s2 W.y2 ^ 2 - σ0.2 ^ 2) from rfl, Real.sq_sqrt q2.le]; ring
  rw [← rom_pr]
  have same : Same (do let a ← World.rom.matrix; toKeyEnv fin W σ0 𝒜 a (image a.2 (← sample (gauss₂ σ0.1 σ0.2))))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S
          let y ← sample ((gauss₂ σ0.1 σ0.2).bind fun u =>
            (copiedWith W S.B (gaussAt (rest W S.B σ0).1 (rest W S.B σ0).2) fun k : Fin S.cap => kept S x.2 k).map
              fun y => (u + y.1, y.2))
          onImageEnv fin 𝒜 a x (image a.2 y.1) y.2) := by
    refine Same.right _ fun a => (Same.sample_comm (gauss₂ σ0.1 σ0.2) (ahead S) fun u x =>
      sample (copiedWith W S.B (gaussAt (rest W S.B σ0).1 (rest W S.B σ0).2) fun k : Fin S.cap => kept S x.2 k) >>=
        fun y => onImageEnv fin 𝒜 a x (image a.2 u + image a.2 y.1) y.2).trans (Same.right _ fun x => ?_)
    refine .symm ((Same.sample_bind (gauss₂ σ0.1 σ0.2) _ _).trans (Same.right _ fun u => (Same.sample_map _ _ _).trans ?_))
    simp only [image_add']
    rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (same.pr World.rom.env).ge (by positivity))
  refine Plan.pr_le_mul World.rom.env (by positivity) fun s => Plan.win_bind_le_mul _ _ _ fun a s =>
    Plan.win_bind_le_mul _ _ _ fun x s => ?_
  exact Plan.win_sample_le _ (copiedShare_le_split W S.B _ h01 h02 h11 h12 hp1 hp2 e1 e2 w1 w2)
    (fun y => onImageEnv fin 𝒜 a x (image a.2 y.1) y.2) s

/-! ## Back to real hints under a uniform key -/
theorem same_assoc {Q α β γ : Type} {R : Q → Type} (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    Same ((p >>= f) >>= g) (p >>= fun a => f a >>= g) := Same.of_eq (Law.bind_assoc p f g)

/-- The ideal signer's game, with its draws in the order of the copy's run. -/
theorem ideal_same (𝒜 : Adversary S α) :
    Same (simGame S fin 𝒜 (ideal S W))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S; let t ← sample (unif (Vec 8 Fq))
          let y ← sample (realHints W fun k : Fin S.cap => kept S x.2 k)
          onImageEnv fin 𝒜 a x t y.2) := by
  refine Same.right _ fun a => ?_
  refine (Same.right (sample (unif (Vec 8 Fq))) fun t => ?_).trans (Same.sample_comm (unif (Vec 8 Fq)) (ahead S) _)
  refine (same_assoc (ahead S) _ _).trans (Same.right _ fun x => ?_)
  exact real_sameEnv fin 𝒜 a x fun _ => t

theorem returnsEnv {σ0 : ℝ × ℝ} {eS μ : ℝ} (fit : S.Fit W eS μ) (𝒜 : Adversary S α) :
    World.rom.Pr (do let a ← World.rom.matrix; toKeyEnv fin W σ0 𝒜 a (← sample (unif _))) ≤
      Many.chi S * Pr (simGame S fin 𝒜 (ideal S W)) := by
  obtain ⟨-, s1, s2, y1, y2, hB⟩ := fit.widths
  rw [← rom_pr]
  have same : Same (do let a ← World.rom.matrix; toKeyEnv fin W σ0 𝒜 a (← sample (unif _)))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S; let b ← sample (unif (Vec 8 Fq))
          let y : Pair × (Fin S.cap → Pair) ←
            sample (copiedWith W S.B (gaussAt (rest W S.B σ0).1 (rest W S.B σ0).2) fun k : Fin S.cap => kept S x.2 k)
          onImageEnv fin 𝒜 a x (b + Common.image a.2 y.1) y.2) :=
    Same.right _ fun a => Same.sample_comm (unif (Vec 8 Fq)) (ahead S) fun b x =>
      sample (copiedWith W S.B (gaussAt (rest W S.B σ0).1 (rest W S.B σ0).2) fun k : Fin S.cap => kept S x.2 k) >>=
        fun y => onImageEnv fin 𝒜 a x (b + Common.image a.2 y.1) y.2
  refine (same.pr World.rom.env).trans_le (le_trans ?_
    (mul_le_mul_of_nonneg_left ((ideal_same fin 𝒜).pr World.rom.env).ge (Real.exp_pos _).le))
  refine Plan.pr_le_mul World.rom.env (Real.exp_pos _).le fun s => Plan.win_bind_le_mul _ _ _ fun a s =>
    Plan.win_bind_le_mul_of _ (Plan.ahead_light S) _ fun x s hx =>
      Plan.win_uniform_le _ s (onImageEnv fin 𝒜 a x) (Common.image a.2) fun G => ?_
  refine (copy_le_real _ (measurable_gaussAt _ _) y1 y2 (by exact_mod_cast hB) (Plan.fills fit hx).1 (Plan.fills fit hx).2 G).trans
    (mul_le_mul_left (band_le S.cap) _)

/-! ## The two halves joined -/
theorem splitFactor_nonneg : 0 ≤ splitFactor := by
  have a := Common.Gauss.delta_nonneg 2
  have b := Common.Gauss.delta_lt_one (show (1 : ℝ) ≤ 2 by norm_num)
  exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _

theorem chain {P C R U I c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (h1 : P ≤ c * C) (h2 : C ≤ s * R) (h3 : U ≤ c * I) :
    P ≤ c * s * (R - U) + c * s * c * I := by
  nlinarith [mul_le_mul_of_nonneg_left h2 hc, mul_le_mul_of_nonneg_left h3 (mul_nonneg hc hs)]

theorem mlweG_eq (σ0 : ℝ × ℝ) (D : World.rom.Distinguisher (Vec 8 Fq)) : mlweG σ0 D =
    World.rom.Pr (do let a ← World.rom.matrix; D a (image a.2 (← sample (gauss₂ σ0.1 σ0.2)))) -
      World.rom.Pr (do let a ← World.rom.matrix; D a (← sample (unif _))) := rfl

theorem idealHalf : IdealHalf := fun S W σ0 eS μ fit hs α fin 𝒜 => by
  rw [mlweG_eq]
  exact chain (c := Many.chi S) (s := splitFactor) (Real.exp_pos _).le splitFactor_nonneg (copiesEnv fin fit 𝒜)
    (splitEnv fin hs 𝒜) (returnsEnv (σ0 := σ0) fin fit 𝒜)

/-- **From the real signer to the ideal one**, given the real half. -/
theorem join {X S0 k P A B m I : ℝ} (hk : 0 ≤ k) (r : X ≤ S0 + k * P) (i : P ≤ A * m + B * I) :
    X ≤ S0 + k * A * m + k * B * I := by
  nlinarith [mul_le_mul_of_nonneg_left i hk]

theorem realToIdeal_of (hR : RealHalf) : RealToIdeal := fun S W σ0 eS μ fit hs α fin 𝒜 q w hq hw => by
  have k0 : 0 ≤ (1 + eS) ^ (S.cap + 1) := pow_nonneg (by linarith [fit.widths.1]) _
  have hp : preFactor S eS = (1 + eS) ^ (S.cap + 1) * (Many.chi S * splitFactor) := by
    unfold preFactor; simp only [mul_assoc]
  have hs' : stepFactor S eS = (1 + eS) ^ (S.cap + 1) * (Many.chi S * splitFactor * Many.chi S) := by
    unfold stepFactor preFactor; simp only [mul_assoc]
  rw [hp, hs']
  exact join k0 (hR S W eS μ fit α fin 𝒜 q w hq hw) (idealHalf S W σ0 eS μ fit hs α fin 𝒜)
end ShortLived.Env.Plan
