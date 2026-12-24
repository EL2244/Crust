import Sylvanite.Proof.Math.Live.SubGInt
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
/-! Families of ring elements with independent CBD(2) coefficients. -/
open ENNReal Matrix
namespace Sylvanite.Live
open Privacy Sample Sylvanite.Neg
variable {α β ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ} [NeZero N]

/-- Under `p` the coefficients of `x` are independent CBD(2) values. -/
def Cbd (p : PMF α) (x : α → ι → Neg ℤ N) : Prop :=
  ∀ f : ι → Fin N → ℤ → ℝ≥0∞,
    (Ex p fun a => ∏ i, ∏ j, f i j (coeff (x a i) j)) = ∏ i, ∏ j, Ex cbd2Law (f i j)

theorem cbd_mat {P : Params} (ι κ : Type) [Fintype ι] [Fintype κ] :
    Cbd (piPMF fun _ : ι => piPMF fun _ : κ => Consts.cbdElt P)
      fun M (q : ι × κ) => (M q.1 q.2 : P.Rz) := by
  intro f
  simp only [Fintype.prod_prod_type]
  rw [ex_piPMF_prod (fun _ : ι => piPMF fun _ : κ => Consts.cbdElt P)
    fun i r => ∏ k, ∏ j, f (i, k) j (coeff (r k) j)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ex_piPMF_prod (fun _ : κ => Consts.cbdElt P) fun k r => ∏ j, f (i, k) j (coeff r j)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Consts.cbdElt, ex_map]
  simp only [coeff_ofCoeff]
  exact ex_piPMF_prod _ fun j => f (i, k) j

theorem Cbd.pair {p : PMF α} {q : PMF β} {x : α → ι → Neg ℤ N} {y : β → κ → Neg ℤ N}
    (hx : Cbd p x) (hy : Cbd q y) :
    Cbd (p.bind fun a => q.map (a, ·)) fun o => Sum.elim (x o.1) (y o.2) := by
  intro f
  simp only [ex_bind, ex_map, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [mul_comm (∏ i, ∏ j, f (.inl i) j _), ex_mul_const]
  rw [hy fun i => f (.inr i)]
  simp only [mul_comm (∏ i, ∏ j, Ex cbd2Law (f (.inr i) j)), ex_mul_const]
  rw [hx fun i => f (.inl i)]

/-- A subfamily. -/
theorem Cbd.comp {p : PMF α} {x : α → ι → Neg ℤ N} (hx : Cbd p x) {e : κ → ι}
    (he : Function.Injective e) : Cbd p fun a k => x a (e k) := by
  classical
  intro f
  have h := hx fun i j z => ∏ k, if e k = i then f k j z else 1
  have e1 : ∀ g : ι → κ → Fin N → ℝ≥0∞,
      ∏ i, ∏ j, ∏ k, (if e k = i then g i k j else 1) = ∏ k, ∏ j, g (e k) k j := fun g => by
    simp only [Finset.prod_comm (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset κ))]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Finset.prod_comm]
    simp
  simp only [e1 fun i k j => f k j (coeff (x _ i) j)] at h
  rw [h, ← e1 fun _ k j => Ex cbd2Law (f k j)]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hi : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := hi
    simp [he.eq_iff]
  · simp only [not_exists] at hi
    simp [hi, ex_const]

theorem ex_cbd2Law (g : ℤ → ℝ) (hg : ∀ z, 0 ≤ g z) :
    (Ex cbd2Law fun z => ENNReal.ofReal (g z)) =
      ENNReal.ofReal ((6 * g 0 + 4 * (g 1 + g (-1)) + (g 2 + g (-2))) / 16) := by
  rw [Ex, tsum_eq_sum (s := {0, 1, -1, 2, -2})]
  · have := hg 0; have := hg 1; have := hg (-1); have := hg 2; have := hg (-2)
    have e : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ≥0∞) / 16) * ENNReal.ofReal x = ENNReal.ofReal (n * x / 16) := by
      intro n x hx
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.mul_div_right_comm]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp only [cbd2Law_apply, e _ _ (hg _)]
    rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
    · congr 1; norm_num; ring
    all_goals positivity
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [cbd2Law_apply, if_neg hz.1, if_neg (by rw [abs_eq (by norm_num)]; omega),
      if_neg (by rw [abs_eq (by norm_num)]; omega)]; simp

theorem ex_exp_cbd2Law (θ : ℝ) :
    (Ex cbd2Law fun z => ENNReal.ofReal (Real.exp (θ * z))) ≤ ENNReal.ofReal (Real.exp (θ ^ 2 / 2)) := by
  rw [ex_cbd2Law (fun z => Real.exp (θ * z)) fun _ => (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq (θ / 2)) 4
  rw [← Real.exp_nat_mul, Real.cosh_eq] at h
  have e1 : Real.exp θ = Real.exp (θ / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have e2 : Real.exp (-θ) = Real.exp (-(θ / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have e3 : Real.exp (θ * 2) = Real.exp (θ / 2) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have e4 : Real.exp (-(θ * 2)) = Real.exp (-(θ / 2)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have e5 : Real.exp (θ / 2) * Real.exp (-(θ / 2)) = 1 := by rw [← Real.exp_add]; simp
  refine le_trans (le_of_eq ?_) (h.trans_eq (by congr 1; push_cast; ring))
  push_cast
  simp only [mul_zero, Real.exp_zero, mul_one, mul_neg, e1, e2, e3, e4]
  generalize Real.exp (θ / 2) = a at e5
  generalize Real.exp (-(θ / 2)) = b at e5
  linear_combination (-(4 * a ^ 2 + 4 * b ^ 2 + 6 * (a * b + 1)) / 16) * e5

theorem Cbd.subG {p : PMF α} {x : α → ι → Neg ℤ N} (hx : Cbd p x) :
    SubG p (fun a (q : ι × Fin N) => ((coeff (x a q.1) q.2 : ℤ) : ℝ)) 1 := by
  intro θ
  have h := hx fun i j z => ENNReal.ofReal (Real.exp (θ (i, j) * z))
  have e (g : ι × Fin N → ℝ) : ENNReal.ofReal (Real.exp (∑ q, g q)) =
      ∏ i, ∏ j, ENNReal.ofReal (Real.exp (g (i, j))) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
      Fintype.prod_prod_type]
  have e1 : Real.exp (1 * (θ ⬝ᵥ θ) / 2) = Real.exp (∑ q, θ q ^ 2 / 2) := by
    rw [one_mul, dotProduct, Finset.sum_div]; simp only [sq]
  rw [e1, e]
  refine le_trans (le_of_eq (Eq.trans ?_ h)) (Finset.prod_le_prod' fun i _ =>
    Finset.prod_le_prod' fun j _ => ex_exp_cbd2Law _)
  congr 1; funext a
  exact e fun q => θ q * ((coeff (x a q.1) q.2 : ℤ) : ℝ)

/-- Chernoff bound for the squared norm, from the exact generating function. -/
theorem Cbd.norm_tail {p : PMF α} {x : α → ι → Neg ℤ N} (hx : Cbd p x) {y : ℝ} (hy : 1 ≤ y)
    (T : ℕ) : Pr p (fun a => (T : ℤ) < nsqV (x a)) ≤
      ENNReal.ofReal (((3 + 4 * y + y ^ 4) / 8) ^ (Fintype.card ι * N) / y ^ (T + 1)) := by
  classical
  have y0 : 0 < y := by linarith
  have h := hx fun _ _ z => ENNReal.ofReal (y ^ (z ^ 2).toNat)
  rw [ex_cbd2Law _ fun _ => by positivity] at h
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le (.inl (by simpa using by positivity))
    (.inl ofReal_ne_top), pr_eq_ex, ← ex_mul_const, ENNReal.ofReal_pow (p := (3 + 4 * y + y ^ 4) / 8) (by positivity), mul_comm _ N]
  refine le_trans (ex_mono _ fun a _ => ?_) (h.le.trans (le_of_eq ?_))
  · split_ifs with ha
    · simp only [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (pow_pos y0 _).le, one_mul,
        Finset.prod_pow_eq_pow_sum]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hy ?_)
      have : (∑ i, ∑ j, ((coeff (x a i) j ^ 2).toNat : ℤ)) = nsqV (x a) := by
        simp only [nsqV, nsq, Int.toNat_of_nonneg (sq_nonneg _)]
      zify; omega
    · simp
  · congr 2; norm_num [show Int.toNat 4 = 4 from rfl]; ring

end Sylvanite.Live
