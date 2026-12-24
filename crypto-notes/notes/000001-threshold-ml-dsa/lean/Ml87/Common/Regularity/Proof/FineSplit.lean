import Ml87.Common.Regularity.Proof.Plan
import Ml87.Common.Regularity.Proof.Mean
-- A copy of `Common.Regularity.Proof.FineSplit` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The sum over an ideal whose nonzero elements have many large coefficients -/

noncomputable section
namespace Common.Regularity.Fine
open Classical Finset _root_.Common.Regularity.Ring _root_.Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal slots

/-- The envelope raised to the constant c from the size r on. -/
def raised (psi : Fq → ℝ) (r : ℕ) (c : ℝ) (x : Fq) : ℝ := if r ≤ x.valMinAbs.natAbs then c else psi x

theorem shape_raised {psi : Fq → ℝ} (hs : Shape psi) {r : ℕ} (hr : 0 < r) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    Shape (raised psi r c) := by
  refine ⟨by rw [raised, if_neg (by simpa using hr.ne'), hs.1], fun x => ?_⟩
  unfold raised
  split_ifs
  exacts [⟨c0, c1⟩, hs.2 x]

theorem power_raised {psi : Fq → ℝ} (hs : Shape psi) (r : ℕ) {c : ℝ} (c0 : 0 ≤ c) (m : ℕ) :
    power (raised psi r c) m ≤ power psi m + q * c ^ m := by
  have e : (q : ℝ) * c ^ m = ∑ _x : Fq, c ^ m := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [e, power, power, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold raised
  split_ifs
  · exact le_add_of_nonneg_left (pow_nonneg (hs.2 x).1 m)
  · exact le_add_of_nonneg_right (pow_nonneg c0 m)

theorem prod_le_raised {ι : Type} [Fintype ι] {f g : ι → ℝ} {δ : ℝ} {b : ℕ} (p : ι → Prop) [DecidablePred p]
    (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ i, 0 ≤ g i) (h : ∀ i, f i ≤ (if p i then δ else 1) * g i)
    (hb : b ≤ #{i | p i}) : ∏ i, f i ≤ δ ^ b * ∏ i, g i := by
  refine (prod_le_prod₀ (fun i _ => f0 i) fun i _ => h i).trans ?_
  rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one δ0 δ1 hb) (prod_nonneg fun i _ => g0 i)

theorem sum_le_one_add {X : Type} (S : Finset X) {o : X} {f g : X → ℝ} {k : ℝ} (k0 : 0 ≤ k) (fo : f o = 1)
    (g0 : ∀ x, 0 ≤ g x) (h : ∀ x ∈ S, x ≠ o → f x ≤ k * g x) (ho : o ∈ S) : ∑ x ∈ S, f x ≤ 1 + k * ∑ x ∈ S, g x := by
  rw [← add_sum_erase S f ho, fo, mul_sum]
  refine add_le_add le_rfl ((sum_le_sum fun x hx => h x (mem_of_mem_erase hx) (ne_of_mem_erase hx)).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun x _ _ => mul_nonneg k0 (g0 x)

theorem total_le_large {psi : Fq → ℝ} (hs : Shape psi) {s r b m : ℕ} (large : Large s r b) (hr : 0 < r) {c δ : ℝ}
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hδ : ∀ x : Fq, r ≤ x.valMinAbs.natAbs → psi x ≤ δ * c)
    (hm : 0 < m) (hms : m * s ≤ 256) {J : Finset (Fin 256)} (hJ : #J = s) :
    total psi J ≤ 1 + δ ^ b * (power psi m + q * c ^ m) ^ s := by
  have hc := shape_raised hs hr c0 c1
  have h1 : total psi J ≤ 1 + δ ^ b * total (raised psi r c) J := by
    refine sum_le_one_add (ideal J) (pow_nonneg δ0 b) (prod_eq_one fun _ _ => hs.1)
      (fun x => prod_nonneg fun e _ => (hc.2 _).1) (fun x hx h0 => ?_) (Slots.zero_mem J)
    refine prod_le_raised (fun e => r ≤ (x e).valMinAbs.natAbs) δ0 δ1 (fun e => (hs.2 _).1) (fun e => (hc.2 _).1)
      (fun e => ?_) (large J hJ x hx h0)
    unfold raised
    split_ifs with h
    · exact hδ _ h
    · rw [one_mul]
  have h2 := blocks _ J m hc hm (hJ ▸ hms)
  rw [hJ] at h2
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h2.trans ?_) (pow_nonneg δ0 b)))
  exact pow_le_pow_left₀ (sum_nonneg fun x _ => pow_nonneg (hc.2 x).1 m) (power_raised hs r c0 m) s

end Common.Regularity.Fine
