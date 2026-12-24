import Sylvanite.Proof.Math.Live.Defs
import Sylvanite.Proof.Math.Oracle.Basic
/-! Closure properties of sub-Gaussian vectors, and the tail of one coordinate. -/
open Matrix Finset ENNReal
namespace Sylvanite.Live
open Privacy

variable {α β ι κ : Type} [Fintype ι] [Fintype κ] {p : PMF α} {X : α → ι → ℝ} {v w : ℝ}

/-- The scalar form of `SubG`. -/
def SubG1 (p : PMF α) (x : α → ℝ) (v : ℝ) : Prop :=
  ∀ θ : ℝ, (Ex p fun a => ENNReal.ofReal (Real.exp (θ * x a)))
    ≤ ENNReal.ofReal (Real.exp (v * θ ^ 2 / 2))

theorem dot_self_nonneg (θ : ι → ℝ) : 0 ≤ θ ⬝ᵥ θ := sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_self_eq (θ : ι → ℝ) : θ ⬝ᵥ θ = ∑ i, θ i ^ 2 := by simp [dotProduct, sq]

theorem ofReal_exp_add (x y : ℝ) : ENNReal.ofReal (Real.exp (x + y))
    = ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp y) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem ofReal_exp_sum (f : ι → ℝ) : ENNReal.ofReal (Real.exp (∑ i, f i))
    = ∏ i, ENNReal.ofReal (Real.exp (f i)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]

theorem ofReal_exp_mono {x y : ℝ} (h : x ≤ y) :
    ENNReal.ofReal (Real.exp x) ≤ ENNReal.ofReal (Real.exp y) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)

theorem ex_piPMF_prod {γ : ι → Type} (P : ∀ i, PMF (γ i)) (f : ∀ i, γ i → ℝ≥0∞) :
    (Ex (piPMF P) fun x => ∏ i, f i (x i)) = ∏ i, Ex (P i) (f i) := by
  simp only [Ex, piPMF_apply, ← prod_mul_distrib]
  exact tsum_pi_prod fun i a => P i a * f i a

/-- Markov's inequality for the exponential. -/
theorem pr_le_ex_exp (p : PMF α) (E : α → Prop) (f : α → ℝ) (h : ∀ a, E a → 0 ≤ f a) :
    Pr p E ≤ Ex p fun a => ENNReal.ofReal (Real.exp (f a)) := by
  classical
  rw [pr_eq_ex]
  refine ex_mono _ fun a _ => ?_
  split_ifs with ha
  · exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (h a ha))
  · exact zero_le

namespace SubG1
variable {x : α → ℝ}

theorem upper (h : SubG1 p x v) (hv : 0 < v) {Z : ℝ} (hZ : 0 ≤ Z) :
    Pr p (fun a => Z ≤ x a) ≤ ENNReal.ofReal (Real.exp (-(Z ^ 2 / (2 * v)))) := by
  refine (pr_le_ex_exp p _ (fun a => Z / v * x a + -(Z ^ 2 / v)) fun a ha => ?_).trans ?_
  · have : Z / v * Z ≤ Z / v * x a := mul_le_mul_of_nonneg_left ha (by positivity)
    have e : Z / v * Z = Z ^ 2 / v := by ring
    linarith
  · simp only [ofReal_exp_add, ex_mul_const]
    refine (mul_le_mul_left (h _) _).trans (le_of_eq ?_)
    rw [← ofReal_exp_add]; congr 2; field_simp; ring

theorem neg (h : SubG1 p x v) : SubG1 p (fun a => -x a) v := fun θ => by
  simpa using h (-θ)

/-- `Pr[|x| ≥ Z] ≤ 2 exp(-Z² / 2v)`. -/
theorem tail (h : SubG1 p x v) (hv : 0 < v) {Z : ℝ} (hZ : 0 ≤ Z) :
    Pr p (fun a => Z ≤ |x a|) ≤ ENNReal.ofReal (2 * Real.exp (-(Z ^ 2 / (2 * v)))) := by
  refine (Pr_mono p (F := fun a => Z ≤ x a ∨ Z ≤ -x a) fun a _ => le_abs.1).trans
    ((Pr_or _ _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add (h.upper hv hZ) (h.neg.upper hv hZ)

/-- Independent coordinates. -/
theorem pi {γ : ι → Type} {P : ∀ i, PMF (γ i)} {x : ∀ i, γ i → ℝ} (h : ∀ i, SubG1 (P i) (x i) v) :
    SubG (piPMF P) (fun a i => x i (a i)) v := fun θ => by
  simp only [dotProduct, ofReal_exp_sum]
  rw [ex_piPMF_prod P fun i a => ENNReal.ofReal (Real.exp (θ i * x i a)), mul_sum,
    Finset.sum_div, ofReal_exp_sum]
  exact prod_le_prod' fun i _ => (h i (θ i)).trans_eq (by rw [sq])

end SubG1

namespace SubG

theorem mono (h : SubG p X v) (hv : v ≤ w) : SubG p X w := fun θ =>
  (h θ).trans (ofReal_exp_mono (by have := dot_self_nonneg θ; gcongr))

theorem map {q : PMF β} {f : β → α} (h : SubG q (fun b => X (f b)) v) : SubG (q.map f) X v :=
  fun θ => by simpa only [ex_map] using h θ

theorem congr {Y : α → ι → ℝ} (h : SubG p X v) (e : ∀ a ∈ p.support, Y a = X a) : SubG p Y v :=
  fun θ => (ex_congr p fun a ha => by rw [e a ha]).trans_le (h θ)

/-- A linear form of a sub-Gaussian vector. -/
theorem dot (h : SubG p X v) (b : ι → ℝ) : SubG1 p (fun a => b ⬝ᵥ X a) (v * (b ⬝ᵥ b)) := fun θ => by
  have := h (θ • b)
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
  exact this.trans_eq (by congr 2; ring)

theorem coord (h : SubG p X v) (i : ι) : SubG1 p (fun a => X a i) v := by
  classical
  simpa using h.dot (Pi.single i 1)

/-- `Pr[|X i| ≥ Z] ≤ 2 exp(-Z² / 2v)`. -/
theorem tail (h : SubG p X v) (hv : 0 < v) (i : ι) {Z : ℝ} (hZ : 0 ≤ Z) :
    Pr p (fun a => Z ≤ |X a i|) ≤ ENNReal.ofReal (2 * Real.exp (-(Z ^ 2 / (2 * v)))) :=
  (h.coord i).tail hv hZ

/-- Some coordinate is large. -/
theorem tail_max (h : SubG p X v) (hv : 0 < v) {Z : ℝ} (hZ : 0 ≤ Z) :
    Pr p (fun a => ∃ i, Z ≤ |X a i|)
      ≤ ENNReal.ofReal (Fintype.card ι * (2 * Real.exp (-(Z ^ 2 / (2 * v))))) := by
  refine (Pr_exists_le p _).trans ((sum_le_sum fun i _ => h.tail hv i hZ).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- The sum of a vector fixed by the first step and one drawn in the second. -/
theorem bind_add {q : α → PMF β} {X' Y : β → ι → ℝ} (h : SubG p X v)
    (h' : ∀ a ∈ p.support, SubG (q a) Y w) (e : ∀ a ∈ p.support, ∀ b ∈ (q a).support, X' b = X a) :
    SubG (p.bind q) (fun b => X' b + Y b) (v + w) := fun θ => by
  rw [ex_bind]
  calc _ ≤ Ex p fun a => ENNReal.ofReal (Real.exp (θ ⬝ᵥ X a)) *
          ENNReal.ofReal (Real.exp (w * (θ ⬝ᵥ θ) / 2)) := by
        refine ex_mono _ fun a ha => ?_
        rw [ex_congr _ (g := fun b => ENNReal.ofReal (Real.exp (θ ⬝ᵥ Y b)) *
          ENNReal.ofReal (Real.exp (θ ⬝ᵥ X a))) fun b hb => by
            beta_reduce
            rw [e a ha b hb, dotProduct_add, ofReal_exp_add, mul_comm], ex_mul_const, mul_comm]
        exact mul_le_mul_right (h' a ha θ) _
    _ ≤ _ := by
        rw [ex_mul_const]
        refine (mul_le_mul_left (h θ) _).trans_eq ?_
        rw [← ofReal_exp_add]; congr 2; ring

/-- The sum of two independent vectors. -/
theorem prod_add {q : PMF β} {Y : β → ι → ℝ} (h : SubG p X v) (h' : SubG q Y w) :
    SubG (p.bind fun a => q.map (a, ·)) (fun b => X b.1 + Y b.2) (v + w) :=
  h.bind_add (fun _ _ => SubG.map (f := fun b => (_, b)) h') fun a _ b hb => by
    obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb; rfl

end SubG
end Sylvanite.Live
