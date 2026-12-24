import Common.HintMlwe.Proof.Kernel
import Common.Tools.GaussVec
/-! # A sample of Hint-MLWE, part by part -/
noncomputable section
namespace Common.HintMlwe
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

variable {α β γ ι κ E E' : Type} {n N : ℕ}

theorem mean_each_succ (p : Fin (n + 1) → PMF α) (g : (Fin (n + 1) → α) → ℝ≥0∞) :
    mean (each (n + 1) p) g = mean (p 0) fun a => mean (each n fun i => p i.succ) fun v => g (Fin.cons a v) := by
  simp only [each, mean_bind', mean_pure']

theorem mean_each_pair (p : Fin n → PMF α) (p' : Fin n → PMF β) (f : α → β → γ) (g : (Fin n → γ) → ℝ≥0∞) :
    mean (each n fun i => p i >>= fun a => p' i >>= fun b => pure (f a b)) g =
      mean (each n p) fun u => mean (each n p') fun v => g fun i => f (u i) (v i) := by
  induction n with
  | zero =>
    simp only [each, mean_pure']
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [mean_each_succ, mean_bind', mean_pure', ih]
    refine congrArg _ (funext fun a => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun u => congrArg _ (funext fun b => congrArg _ (funext fun v => congrArg g ?_)))
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem each_unif [Fintype α] [Nonempty α] : (each n fun _ => unif α) = unif (Fin n → α) := by
  ext v
  simp [each_apply, PMF.uniformOfFintype_apply, ENNReal.inv_pow]

theorem mean_hints (σ1 σ2 : ℝ) (s : Pair) (g : (Fin N → Hint) → ℝ≥0∞) : mean (hints N σ1 σ2 s) g =
    mean (unif (Fin N → Out)) fun o => mean (each N fun _ => each _ fun _ => gauss σ1) fun r1 =>
      mean (each N fun _ => each _ fun _ => gauss σ2) fun r2 =>
        g fun i => (o i, scale (sampleInBall (o i)) s.1 + r1 i, scale (sampleInBall (o i)) s.2 + r2 i) := by
  unfold hints
  rw [mean_each_pair (f := fun (o : Out) (r : Pair) =>
    ((o, scale (sampleInBall o) s.1 + r.1, scale (sampleInBall o) s.2 + r.2) : Hint)), each_unif]
  refine congrArg _ (funext fun o => ?_)
  unfold gauss₂
  rw [mean_each_pair (f := Prod.mk)]

theorem mean_hinted (π1 π2 σ1 σ2 : ℝ) (real : Prop) (A : Mat) (g : Vec 6 Fq × (Fin N → Hint) → ℝ≥0∞) :
    mean (hinted N π1 π2 σ1 σ2 real A) g = mean (unif (Fin N → Out)) fun o =>
      realBlock 5 N π1 σ1 o fun s1 z1 => realBlock 6 N π2 σ2 o fun s2 z2 =>
        mean (if real then pure (image A (s1, s2)) else unif _) fun t => g (t, fun i => (o i, z1 i, z2 i)) := by
  simp only [hinted, mean_bind', mean_pure', Gauss.mean_gauss₂, mean_hints, realBlock]
  symm
  rw [mean_comm]
  refine congrArg _ (funext fun s1 => ?_)
  simp only [fun o => mean_comm (each N fun _ => each (5 * 256) fun _ => gauss σ1)
    (each (6 * 256) fun _ => gauss π2) (β := Vec 6 ℤ) (g := o)]
  rw [mean_comm]
  refine congrArg _ (funext fun s2 => ?_)
  symm
  rw [mean_comm]
  refine congrArg _ (funext fun o => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun r1 => ?_)
  rw [mean_comm]

theorem image_add (A : Mat) (a b : Pair) : image A a + image A b = image A (a.1 + b.1, a.2 + b.2) := by
  funext c
  simp only [image, Mat.app, ringMul, modq, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]
  ring

theorem law_draws (l : Mat → PMF β) (D : Mat → β → P Prop) :
    law (do let A ← sample (unif Mat); D A (← sample (l A))) (fun _ => none) True =
      mean (unif Mat) fun A => mean (l A) fun x => law (D A x) (fun _ => none) True := by
  show ((unif Mat).bind fun A => (l A).bind fun x => law (D A x) fun _ => none) True = _
  simp only [PMF.bind_apply, mean]

theorem realBlock_mono (π σ : ℝ) (o : Fin N → Out) {g g' : Vec n ℤ → (Fin N → Vec n ℤ) → ℝ≥0∞}
    (h : ∀ s z, g s z ≤ g' s z) : realBlock n N π σ o g ≤ realBlock n N π σ o g' :=
  mean_mono _ fun _ _ => mean_mono _ fun _ _ => h _ _

theorem realBlock_mul (π σ : ℝ) (o : Fin N → Out) (c : ℝ≥0∞) (g : Vec n ℤ → (Fin N → Vec n ℤ) → ℝ≥0∞) :
    realBlock n N π σ o (fun s z => c * g s z) = c * realBlock n N π σ o g := by
  simp only [realBlock, mean_mul]

theorem realBlock_le_one (π σ : ℝ) (o : Fin N → Out) {g : Vec n ℤ → (Fin N → Vec n ℤ) → ℝ≥0∞}
    (h : ∀ s z, g s z ≤ 1) : realBlock n N π σ o g ≤ 1 :=
  mean_le _ fun _ _ => mean_le _ fun _ _ => h _ _

end Common.HintMlwe
