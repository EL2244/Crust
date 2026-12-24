import Ml87.ShortLived.Proof.Hints
import Ml87.ShortLived.Proof.Bayes
-- A copy of `ShortLived.Proof.Joint` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The share with its real hints, against the share and the hints from a noisy copy -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace ShortLived.Hints
open Common Common.Gauss Common.Ladder
variable (W : Widths) (B : ℝ) {n : ℕ} (cs : Fin n → Fin 256 → ℤ)

/-- A share with its real hints `c_k s + y_k`. -/
def realHints : PMF (Pair × (Fin n → Pair)) := do
  let s ← gauss₂ W.s1 W.s2; let ys ← each n fun _ => gauss₂ W.y1 W.y2
  pure (s, fun k => (scale (cs k) s.1 + (ys k).1, scale (cs k) s.2 + (ys k).2))
/-- The two parts of the hints, each as one vector. -/
abbrev first (z : Fin n → Pair) : Fin n × Fin (7 * 256) → ℤ := fun i => (z i.1).1 i.2
abbrev second (z : Fin n → Pair) : Fin n × Fin (8 * 256) → ℤ := fun i => (z i.1).2 i.2

lemma mean_ind_mul {α : Type} (p : PMF α) (b : α) (g : α → ℝ≥0∞) : mean p (fun a => ind (a = b) * g a) = p b * g b := by
  rw [← mean_ind_eq, ← mean_mul_const]
  refine congrArg _ (funext fun a => ?_)
  by_cases h : a = b
  · rw [h]
  · rw [ind_neg h, zero_mul, zero_mul]

theorem realHints_apply (x : Pair × (Fin n → Pair)) : realHints W cs x =
    gauss₂ W.s1 W.s2 x.1 * (real W.y1 cs x.1.1 (first x.2) * real W.y2 cs x.1.2 (second x.2)) := by
  rw [← mean_ind_eq, realHints]
  simp only [mean_bind', mean_pure']
  rw [← mean_ind_mul (gauss₂ W.s1 W.s2) x.1 fun s => real W.y1 cs s.1 (first x.2) * real W.y2 cs s.2 (second x.2)]
  refine congrArg _ (funext fun s => ?_)
  have e : ∀ ys : Fin n → Pair, ((s, fun k => (scale (cs k) s.1 + (ys k).1, scale (cs k) s.2 + (ys k).2)) = x) ↔
      (s = x.1 ∧ ys = fun k => ((x.2 k).1 - scale (cs k) s.1, (x.2 k).2 - scale (cs k) s.2)) := fun ys => by
    constructor
    · rintro rfl
      exact ⟨rfl, funext fun k => by simp⟩
    · rintro ⟨rfl, rfl⟩
      simp
  simp only [e, ind_and, mean_mul, mean_ind_eq, each_apply, gauss₂_apply, Finset.prod_mul_distrib, real, Pi.sub_apply]

lemma lintegral_toMeasure {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] (p : PMF α)
    (g : α → ℝ≥0∞) : ∫⁻ a, g a ∂p.toMeasure = mean p g := by
  rw [lintegral_countable', mean]
  exact tsum_congr fun a => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm]

/-- The two parts of the copy are independent, and each is a share plus noise. -/
theorem lintegral_copy {f1 : Vec 7 ℝ → ℝ≥0∞} {f2 : Vec 8 ℝ → ℝ≥0∞} (h1 : Measurable f1) (h2 : Measurable f2) :
    ∫⁻ e, f1 e.1 * f2 e.2 ∂copyMeasure W B =
      (mean (each _ fun _ => gauss W.s1) fun s => ∫⁻ y, f1 ((fun i => (s i : ℝ)) + y) ∂normal 7 (Widths.copy B W.y1)) *
        mean (each _ fun _ => gauss W.s2) fun s => ∫⁻ y, f2 ((fun i => (s i : ℝ)) + y) ∂normal 8 (Widths.copy B W.y2) := by
  have hf : Measurable fun e : Vec 7 ℝ × Vec 8 ℝ => f1 e.1 * f2 e.2 := (h1.comp measurable_fst).mul (h2.comp measurable_snd)
  rw [copyMeasure, lintegral_map hf measurable_copyMap]
  refine (lintegral_prod _ (hf.comp measurable_copyMap).aemeasurable).trans ?_
  rw [lintegral_toMeasure, mean_gauss₂, ← mean_mul_const]
  refine congrArg _ (funext fun s1 => ?_)
  rw [← mean_mul]
  refine congrArg _ (funext fun s2 => ?_)
  exact lintegral_prod_mul (f := fun y => f1 ((fun i => (s1 i : ℝ)) + y)) (g := fun y => f2 ((fun i => (s2 i : ℝ)) + y))
    (h1.comp (by fun_prop)).aemeasurable (h2.comp (by fun_prop)).aemeasurable

/-- The mass of one part of the share and of its hints given the copy `e` of that part. -/
def partMass {m : ℕ} (p y : ℝ) (s : Vec m ℤ) (z : Fin n × Fin (m * 256) → ℤ) (e : Vec m ℝ) : ℝ≥0∞ :=
  (∏ i, gauss (Widths.post B p y) (Widths.pull B p y * e i) (s i)) * hintMeasure m (Widths.cont y) B cs e {z}

variable {B} in
/-- Bayes' rule on one part. -/
theorem part {m : ℕ} {p y : ℝ} (hp : 0 < p) (hy : 2 < y) (hB : 0 < B) (s : Vec m ℤ) (z : Fin n × Fin (m * 256) → ℤ) :
    Measurable (partMass B cs p y s z) ∧
    (mean (each _ fun _ => gauss p) fun s' => ∫⁻ e, partMass B cs p y s z ((fun i => (s' i : ℝ)) + e)
      ∂normal m (Widths.copy B y)) = (∏ i, gauss p 0 (s i)) * fromCopy y B cs s z := by
  have w := Bayes.widths hp hy hB
  have hm := measurable_hintMeasure_apply m (Widths.cont y) B cs z
  have e : partMass B cs p y s z = fun e => Bayes.given (Widths.post B p y) (Widths.post B p y ^ 2 / Widths.copy B y ^ 2) e s *
      hintMeasure m (Widths.cont y) B cs e {z} := funext fun e => by rw [partMass, Bayes.given, each_apply, Widths.pull]
  rw [e, fromCopy, normal_eq_Gd, ← each_apply (fun _ => gauss p) s]
  exact ⟨(Bayes.measurable_given w.a_pos.ne' _ _).mul hm, Bayes.bayes w s hm⟩

variable {W B}
/-- **The share given the copy is the share.** Its mass with hints from the copy is the share's own mass times the masses
of the hints from a copy around it. -/
theorem copiedShare_apply (h1 : 0 < W.s1) (h2 : 0 < W.s2) (y1 : 2 < W.y1) (y2 : 2 < W.y2) (hB : 0 < B)
    (x : Pair × (Fin n → Pair)) : copiedShare W B cs x =
    gauss₂ W.s1 W.s2 x.1 * (fromCopy W.y1 B cs x.1.1 (first x.2) * fromCopy W.y2 B cs x.1.2 (second x.2)) := by
  have w1 := part cs h1 y1 hB x.1.1 (first x.2)
  have w2 := part cs h2 y2 hB x.1.2 (second x.2)
  have e : ∀ e : Vec 7 ℝ × Vec 8 ℝ, gaussAt (Widths.post B W.s1 W.y1) (Widths.post B W.s2 W.y2) (centre W B e) x.1 *
      hintMass W B cs e x.2 =
      partMass B cs W.s1 W.y1 x.1.1 (first x.2) e.1 * partMass B cs W.s2 W.y2 x.1.2 (second x.2) e.2 := fun e => by
    rw [gaussAt, indep₂_apply, hintMass, partMass, partMass]
    exact mul_mul_mul_comm _ _ _ _
  rw [copiedShare, copiedWith_apply W B cs (measurable_gaussAt _ _), lintegral_congr e, lintegral_copy W B w1.1 w2.1,
    w1.2, w2.2, gauss₂_apply]
  exact mul_mul_mul_comm _ _ _ _

/-- The real share and hints lie under those from the copy, within the two bands. -/
theorem real_le_copy (h1 : 0 < W.s1) (h2 : 0 < W.s2) (y1 : 2 < W.y1) (y2 : 2 < W.y2) (hB : 0 < B)
    (p1 : Fills 7 (Widths.cont W.y1) B cs) (p2 : Fills 8 (Widths.cont W.y2) B cs) :
    RatioLe (band n 7 * band n 8) (realHints W cs) (copiedShare W B cs) := fun x => by
  rw [realHints_apply, copiedShare_apply cs h1 h2 y1 y2 hB]
  calc _ ≤ gauss₂ W.s1 W.s2 x.1 * ((band n 7 * fromCopy W.y1 B cs x.1.1 (first x.2)) *
        (band n 8 * fromCopy W.y2 B cs x.1.2 (second x.2))) := by
        gcongr
        exacts [(near y1 hB p1 _ _).1, (near y2 hB p2 _ _).1]
    _ = _ := by ring

/-- The hints from the copy, whatever is drawn beside them, lie under real hints on some share, within the two bands. -/
theorem copy_le_real {given : Vec 7 ℝ × Vec 8 ℝ → PMF Pair} (hg : ∀ x, Measurable fun u => given u x)
    (y1 : 2 < W.y1) (y2 : 2 < W.y2) (hB : 0 < B)
    (p1 : Fills 7 (Widths.cont W.y1) B cs) (p2 : Fills 8 (Widths.cont W.y2) B cs) (G : (Fin n → Pair) → ℝ≥0∞) :
    mean (copiedWith W B given cs) (fun x => G x.2) ≤ band n 7 * band n 8 * mean (realHints W cs) fun x => G x.2 := by
  have key : ∀ z : Fin n → Pair, ∑' s, copiedWith W B given cs (s, z) ≤
      band n 7 * band n 8 * ∑' s, realHints W cs (s, z) := fun z => by
    have m1 := measurable_hintMeasure_apply 7 (Widths.cont W.y1) B cs (first z)
    have m2 := measurable_hintMeasure_apply 8 (Widths.cont W.y2) B cs (second z)
    have hm : ∀ s : Pair, Measurable fun e => given (centre W B e) s * hintMass W B cs e z := fun s =>
      ((hg s).comp (measurable_centre W B)).mul (measurable_hintMass W B cs z)
    simp only [copiedWith_apply W B cs hg, realHints_apply]
    rw [← lintegral_tsum fun s => (hm s).aemeasurable]
    simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, hintMass]
    rw [lintegral_copy W B m1 m2]
    change mean _ (fun s => fromCopy W.y1 B cs s (first z)) * mean _ (fun s => fromCopy W.y2 B cs s (second z)) ≤
      _ * mean (gauss₂ W.s1 W.s2) fun s => real W.y1 cs s.1 (first z) * real W.y2 cs s.2 (second z)
    simp only [mean_gauss₂, mean_mul, mean_mul_const]
    calc _ ≤ (mean (each _ fun _ => gauss W.s1) fun s => band n 7 * real W.y1 cs s (first z)) *
          mean (each _ fun _ => gauss W.s2) fun s => band n 8 * real W.y2 cs s (second z) := by
          gcongr
          exacts [mean_mono _ fun s _ => (near y1 hB p1 s _).2, mean_mono _ fun s _ => (near y2 hB p2 s _).2]
      _ = _ := by rw [mean_mul, mean_mul]; ring
  have e : ∀ p : PMF (Pair × (Fin n → Pair)), mean p (fun x => G x.2) = ∑' z, (∑' s, p (s, z)) * G z := fun p => by
    rw [mean, ENNReal.tsum_prod', ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_right]
  rw [e, e, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun z => (mul_le_mul_left (key z) _).trans_eq (mul_assoc _ _ _)

end ShortLived.Hints
