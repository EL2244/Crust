import Common.HintMlwe.Proof.Sample
import Common.HintMlwe.Proof.Block
/-! # From Hint-MLWE to MLWE with a rounded continuous secret -/
noncomputable section
namespace Common.HintMlwe
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

variable {α β γ ι κ E E' : Type} {n N : ℕ}

abbrev Zs (N n : ℕ) := Fin N → Vec n ℤ
/-- The mean of `g` over the secret and the hints that the map gives on one part. -/
def mapped (n : ℕ) (π σ B : ℝ) (o : Fin N → Out) (g : Vec n ℤ → Zs N n → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ e, block π σ (width π σ B) B o (frc e) (fun j z => g (rnd e + j) z) ∂normal n (width π σ B)
/-- The map on both parts, given `e`. -/
def both (π1 π2 σ1 σ2 B : ℝ) (o : Fin N → Out) (Q : Vec 5 ℤ → Zs N 5 → Vec 6 ℤ → Zs N 6 → ℝ≥0∞)
    (e : Vec 5 ℝ × Vec 6 ℝ) : ℝ≥0∞ :=
  block π1 σ1 (width π1 σ1 B) B o (frc e.1) fun j1 z1 =>
    block π2 σ2 (width π2 σ2 B) B o (frc e.2) fun j2 z2 => Q (rnd e.1 + j1) z1 (rnd e.2 + j2) z2
abbrev Ok (B : ℝ) (o : Fin N → Out) : Prop := (B • 1 - (stack 1 o)ᵀ * stack 1 o).PosSemidef

theorem mapped_eq (π σ B : ℝ) (o : Fin N → Out) (g : Vec n ℤ → Zs N n → ℝ≥0∞) : mapped n π σ B o g =
    ∫⁻ e, ∑' x : Vec n ℤ × Zs N n, shiftedWeight π σ (width π σ B) B o e x * g x.1 x.2 ∂normal n (width π σ B) :=
  lintegral_congr fun e => block_shift π σ _ B o e g

theorem block_mapped (hB : Block) (n : ℕ) {π σ B : ℝ} {o : Fin N → Out} (h0 : 0 < B) (h1 : 2 < σ) (p1 : 0 < π)
    (w1 : 4 ≤ π ^ 2 - width π σ B ^ 2) (ok : Ok B o) (g : Vec n ℤ → Zs N n → ℝ≥0∞) :
    realBlock n N π σ o g ≤ .ofReal (Real.exp ((N + 1) * n / (11 * 2 ^ 100))) * mapped n π σ B o g ∧
    mapped n π σ B o g ≤ .ofReal (Real.exp ((N + 1) * n / (11 * 2 ^ 100))) * realBlock n N π σ o g :=
  hB n N π σ B o g h0 h1 p1 w1 ok

instance (n : ℕ) (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance

theorem both_spec (π1 π2 σ1 σ2 B : ℝ) (o : Fin N → Out) (Q) : Measurable (both π1 π2 σ1 σ2 B o Q) ∧
    ∫⁻ e, both π1 π2 σ1 σ2 B o Q e ∂(normal 5 (width π1 σ1 B)).prod (normal 6 (width π2 σ2 B)) =
      mapped 5 π1 σ1 B o fun s1 z1 => mapped 6 π2 σ2 B o (Q s1 z1) := by
  have h : both π1 π2 σ1 σ2 B o Q = fun e => ∑' x1 : Vec 5 ℤ × Zs N 5, shiftedWeight π1 σ1 (width π1 σ1 B) B o e.1 x1 *
      ∑' x2 : Vec 6 ℤ × Zs N 6, shiftedWeight π2 σ2 (width π2 σ2 B) B o e.2 x2 *
        Q x1.1 x1.2 x2.1 x2.2 := by
    funext e
    unfold both
    rw [block_shift _ _ _ _ o e.1 fun s1 z1 => block π2 σ2 (width π2 σ2 B) B o (frc e.2) fun j2 z2 =>
      Q s1 z1 (rnd e.2 + j2) z2]
    simp only [block_shift]
  have := lintegral_double (normal 5 (width π1 σ1 B)) (normal 6 (width π2 σ2 B)) _ _
    (fun (x1 : Vec 5 ℤ × Zs N 5) (x2 : Vec 6 ℤ × Zs N 6) => Q x1.1 x1.2 x2.1 x2.2)
    (measurable_shiftedWeight π1 σ1 (width π1 σ1 B) B o)
    (measurable_shiftedWeight π2 σ2 (width π2 σ2 B) B o)
  rw [h]
  refine ⟨this.1, this.2.trans ?_⟩
  simp only [mapped_eq]

theorem run_eq (π1 π2 σ1 σ2 B : ℝ) (Q : Mat → (Fin N → Out) → Vec 5 ℤ → Zs N 5 → Vec 6 ℤ → Zs N 6 → ℝ≥0∞) :
    ∫⁻ e, mean (unif Mat) (fun A => mean (unif (Fin N → Out)) fun o => if Ok B o then both π1 π2 σ1 σ2 B o (Q A o) e else 0)
      ∂(normal 5 (width π1 σ1 B)).prod (normal 6 (width π2 σ2 B)) =
    mean (unif Mat) fun A => mean (unif (Fin N → Out)) fun o => if Ok B o then
      mapped 5 π1 σ1 B o fun s1 z1 => mapped 6 π2 σ2 B o (Q A o s1 z1) else 0 := by
  have hm : ∀ A o, Measurable fun e => if Ok B o then both π1 π2 σ1 σ2 B o (Q A o) e else 0 := fun A o => by
    by_cases h : Ok B o
    · simp only [if_pos h]; exact (both_spec π1 π2 σ1 σ2 B o _).1
    · simp only [if_neg h]; exact measurable_const
  rw [lintegral_mean _ _ _ fun A => measurable_mean _ _ (hm A)]
  refine congrArg _ (funext fun A => ?_)
  rw [lintegral_mean _ _ _ (hm A)]
  refine congrArg _ (funext fun o => ?_)
  by_cases h : Ok B o
  · simp only [if_pos h]; exact (both_spec π1 π2 σ1 σ2 B o _).2
  · simp only [if_neg h, lintegral_zero]

theorem block_mono (π σ a B : ℝ) (o : Fin N → Out) (f : Vec n ℝ) {g g' : Vec n ℤ → Zs N n → ℝ≥0∞}
    (h : ∀ j z, g j z ≤ g' j z) : block π σ a B o f g ≤ block π σ a B o f g' :=
  mean_mono _ fun _ _ => lintegral_mono fun _ => mean_mono _ fun _ _ => h _ _

theorem mean_block (p : PMF α) (π σ a B : ℝ) (o : Fin N → Out) (f : Vec n ℝ) (g : α → Vec n ℤ → Zs N n → ℝ≥0∞) :
    mean p (fun b => block π σ a B o f (g b)) = block π σ a B o f fun j z => mean p fun b => g b j z := by
  simp only [block_eq, ← mean_mul]
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

theorem mapped_le_one (π σ B : ℝ) (o : Fin N → Out) {g : Vec n ℤ → Zs N n → ℝ≥0∞} (h : ∀ s z, g s z ≤ 1) :
    mapped n π σ B o g ≤ 1 :=
  (lintegral_mono fun _ => block_le_one _ _ _ _ _ _ _ fun _ _ => h _ _).trans (by simp)

/-- The bound on both parts. -/
theorem blocks (hB : Block) (π1 π2 σ1 σ2 B : ℝ) (o : Fin N → Out) (h0 : 0 < B) (h1 : 2 < σ1) (h2 : 2 < σ2)
    (p1 : 0 < π1) (p2 : 0 < π2) (w1 : 4 ≤ π1 ^ 2 - width π1 σ1 B ^ 2)
    (w2 : 4 ≤ π2 ^ 2 - width π2 σ2 B ^ 2) (ok : Ok B o)
    (Q : Vec 5 ℤ → Zs N 5 → Vec 6 ℤ → Zs N 6 → ℝ≥0∞) :
    let r := realBlock 5 N π1 σ1 o fun s1 z1 => realBlock 6 N π2 σ2 o (Q s1 z1)
    let m := mapped 5 π1 σ1 B o fun s1 z1 => mapped 6 π2 σ2 B o (Q s1 z1)
    let chi := ENNReal.ofReal (Real.exp ((N + 1) / 2 ^ 100))
    r ≤ chi * m ∧ m ≤ chi * r := by
  intro r m chi
  have b5 := block_mapped hB 5 h0 h1 p1 w1 ok
  have b6 := block_mapped hB 6 h0 h2 p2 w2 ok
  have hchi : chi = ENNReal.ofReal (Real.exp ((N + 1) * (6 : ℕ) / (11 * 2 ^ 100))) *
      ENNReal.ofReal (Real.exp ((N + 1) * (5 : ℕ) / (11 * 2 ^ 100))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine congrArg (fun y => ENNReal.ofReal (Real.exp y)) ?_
    push_cast; ring
  rw [hchi, mul_assoc]
  constructor
  · refine (realBlock_mono _ _ _ fun s1 z1 => (b6 (Q s1 z1)).1).trans ?_
    rw [realBlock_mul]
    exact mul_le_mul_right (b5 _).1 _
  · refine (b5 _).2.trans ?_
    rw [mul_comm (ENNReal.ofReal _) (ENNReal.ofReal _), mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← realBlock_mul]
    exact realBlock_mono _ _ _ fun s1 z1 => (b6 (Q s1 z1)).2

end Common.HintMlwe
namespace Common
open Classical MeasureTheory HintMlwe
open scoped ENNReal

theorem HintMlwe.bridge (hS : Spectrum) (hB : Block) : HintToRounded := by
  intro N π1 π2 σ1 σ2 B x D h0 hx hx' h1 h2 p1 p2 w1 w2 chi
  let l : Mat → Vec 6 Fq × (Fin N → Hint) → ℝ≥0∞ := fun A y => law (D A y) (fun _ => none) True
  have hl : ∀ A y, l A y ≤ 1 := fun A y => PMF.coe_le_one _ _
  have hof : ∀ A y, ENNReal.ofReal (Pr (D A y)) = l A y := fun A y =>
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)
  let QR : Mat → (Fin N → Out) → Vec 5 ℤ → Zs N 5 → Vec 6 ℤ → Zs N 6 → ℝ≥0∞ :=
    fun A o s1 z1 s2 z2 => l A (image A (s1, s2), fun i => (o i, z1 i, z2 i))
  let QI : Mat → (Fin N → Out) → Vec 5 ℤ → Zs N 5 → Vec 6 ℤ → Zs N 6 → ℝ≥0∞ :=
    fun A o _ z1 _ z2 => mean (unif _) fun t => l A (t, fun i => (o i, z1 i, z2 i))
  let run (Q : Mat → (Fin N → Out) → Vec 5 ℤ → Zs N 5 → Vec 6 ℤ → Zs N 6 → ℝ≥0∞) :=
    mean (unif Mat) fun A => mean (unif (Fin N → Out)) fun o => if Ok B o then
      mapped 5 π1 σ1 B o fun s1 z1 => mapped 6 π2 σ2 B o (Q A o s1 z1) else 0
  have hm : mlweR (width π1 σ1 B) (width π2 σ2 B) (hintLift N π1 π2 σ1 σ2 B D) = |(run QR).toReal - (run QI).toReal| := by
    simp only [run, ← run_eq]
    unfold mlweR
    refine congrArg₂ (fun a b : ℝ≥0∞ => |a.toReal - b.toReal|) ?_ ?_
    · refine lintegral_congr fun e => congrArg _ (funext fun A => ?_)
      rw [mean_pure']
      simp only [hintLift, image_add, hof]
      rfl
    · refine lintegral_congr fun e => congrArg _ (funext fun A => ?_)
      unfold hintLift
      simp only [hof]
      rw [mean_comm]
      refine congrArg _ (funext fun o => ?_)
      by_cases h : Ok B o
      · simp only [if_pos h, mean_block]
        refine congrArg _ (funext fun j1 => funext fun z1 => congrArg _ (funext fun j2 => funext fun z2 => ?_))
        exact mean_unif_equiv (Equiv.addRight (image A (j1, j2))) fun t => l A (t, fun i => (o i, z1 i, z2 i))
      · simp only [if_neg h, mean_const]
  have hrun : run QR ≤ 1 := mean_le _ fun A _ => mean_le _ fun o _ => by
    split
    · exact mapped_le_one _ _ _ _ fun _ _ => mapped_le_one _ _ _ _ fun _ _ => hl _ _
    · exact zero_le_one
  have hreal : mean (unif Mat) (fun A => mean (hinted N π1 π2 σ1 σ2 True A) (l A)) ≤
      .ofReal (128 * Real.exp (-x * B) / (1 - 49 * x) ^ N + N / 2 ^ 256) + .ofReal chi * run QR := by
    refine le_trans ?_ (add_le_add (hS N B x h0 hx hx') le_rfl)
    rw [← mean_const (unif Mat) (mean (unif (Fin N → Out)) _), ← mean_mul, ← mean_add]
    refine mean_mono _ fun A _ => ?_
    rw [← mean_mul, ← mean_add, mean_hinted]
    refine mean_mono _ fun o _ => ?_
    simp only [if_true, mean_pure']
    by_cases h : Ok B o
    · rw [if_pos h]
      exact le_add_left (blocks hB π1 π2 σ1 σ2 B o h0 h1 h2 p1 p2 w1 w2 h (QR A o)).1
    · refine le_add_right ((realBlock_le_one _ _ _ fun _ _ => realBlock_le_one _ _ _ fun _ _ => hl _ _).trans ?_)
      exact (if_pos h).ge
  have hideal : run QI ≤ .ofReal chi * mean (unif Mat) fun A => mean (hinted N π1 π2 σ1 σ2 False A) (l A) := by
    rw [← mean_mul]
    refine mean_mono _ fun A _ => ?_
    rw [mean_hinted, ← mean_mul]
    refine mean_mono _ fun o _ => ?_
    simp only [if_false]
    by_cases h : Ok B o
    · rw [if_pos h]
      exact (blocks hB π1 π2 σ1 σ2 B o h0 h1 h2 p1 p2 w1 w2 h (QI A o)).2
    · rw [if_neg h]; exact zero_le
  have hI : mean (unif Mat) (fun A => mean (hinted N π1 π2 σ1 σ2 False A) (l A)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun A _ => mean_le _ fun y _ => hl A y)
  have hR : run QR ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hrun
  have hc : 0 ≤ chi := (Real.exp_pos _).le
  have he : 0 ≤ 128 * Real.exp (-x * B) / (1 - 49 * x) ^ N + N / 2 ^ 256 := by
    have : 0 < 1 - 49 * x := by linarith
    positivity
  have a1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR⟩) hreal
  have a2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI) hideal
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal he, ENNReal.toReal_ofReal hc] at a1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at a2
  rw [hm, Pr, Pr, law_draws, law_draws]
  have a3 := mul_le_mul_of_nonneg_left (le_abs_self ((run QR).toReal - (run QI).toReal)) hc
  have a4 := mul_le_mul_of_nonneg_left a2 hc
  nlinarith

end Common
