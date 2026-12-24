import MoulinTracked.Proof.Signs.PDefs
import Moulin.Proof.Renyi.AdXiPoly
open Moulin.Proof.Renyi

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped BigOperators Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.XiP

structure Lines (ι Pt : Type) (XS : ℕ) where
  pt : ι → Fin XS → Pt
  low : ℕ
  w : ι → Fin XS → ℤ
  h : ℝ
  σt : ℝ

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

abbrev Sec (ι Pt : Type) := (Pt → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)

noncomputable def Lines.t (G : Lines ι Pt XS) (A : ι → Fin XS → Bool) (ξ : Sec ι Pt) (a : ι) : ℝ :=
  ((40 * sgn ξ.2.1 a + ∑ x : Fin XS, if x.val < G.low then sgn (A a) x * sgn ξ.1 (G.pt a x) else 0) /
      G.h) *
    (22 * sgn ξ.2.2.1 a +
      ∑ x : Fin XS, if x.val < G.low then 0 else (G.w a x : ℝ) * sgn (A a) x * sgn ξ.1 (G.pt a x))

noncomputable def Lines.src (G : Lines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (A : ι → Fin XS → Bool) :
    Src (Sec ι Pt) ι where
  w _ := 1 / (Fintype.card (Sec ι Pt) : ℝ)
  x ξ := ρ • Moulin.Proof.Renyi.flip ξ.2.2.2 (U *ᵥ fun a => G.t A ξ a / G.σt)
  w_nonneg _ := by positivity
  sum_w := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card (Sec ι Pt) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

noncomputable def Lines.psrc (G : Lines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) :
    PSrc (ι → Fin XS → Bool) (Sec ι Pt) ι where
  u _ := 1 / (Fintype.card (ι → Fin XS → Bool) : ℝ)
  u_nonneg _ := by positivity
  sum_u := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card (ι → Fin XS → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  S := G.src U ρ

variable {Ξ : Type} [Fintype Ξ]

noncomputable def projK (S : Src Ξ ι) (ρ : ℝ) (K : ℕ) : MP ι :=
  ∑ m ∈ piAntidiag (univ : Finset ι) K, monomial (Finsupp.equivFunOnFinite.symm m)
    (ρ ^ K * S.Ex (fun x => ∏ i, He (m i) (x i / ρ)) / ∏ i, ((m i)! : ℝ))

def Sym (S : Src Ξ ι) : Prop :=
  ∀ i, ∃ e : Ξ ≃ Ξ, (∀ ξ, S.w (e ξ) = S.w ξ) ∧ ∀ ξ, S.x (e ξ) = Function.update (S.x ξ) i (-(S.x ξ i))

lemma ex_odd {S : Src Ξ ι} (hS : Sym S) (ρ : ℝ) (m : ι → ℕ) (i : ι) (hi : Odd (m i)) :
    S.Ex (fun x => ∏ j, He (m j) (x j / ρ)) = 0 := by
  obtain ⟨e, hw, hx⟩ := hS i
  have key : S.Ex (fun x => ∏ j, He (m j) (x j / ρ)) = -S.Ex (fun x => ∏ j, He (m j) (x j / ρ)) := by
    unfold Src.Ex
    conv_lhs => rw [← e.sum_comp]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun ξ _ => ?_
    dsimp only
    rw [hw ξ, hx ξ, ← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ (mem_univ i)]
    have e1 : ∏ j ∈ univ.erase i, He (m j) (Function.update (S.x ξ) i (-S.x ξ i) j / ρ) =
        ∏ j ∈ univ.erase i, He (m j) (S.x ξ j / ρ) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [e1, Function.update_self, neg_div, herm_parity, hi.neg_one_pow]
    ring
  linarith

theorem projK_allEv {S : Src Ξ ι} (hS : Sym S) (ρ : ℝ) (K : ℕ) : AllEv univ (projK S ρ K) := by
  intro n hn i _
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  apply (mem_support_iff.1 hn)
  unfold projK
  rw [coeff_sum]
  refine sum_eq_zero fun m _ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · have hm : m i = n i := by rw [← h]; rfl
    rw [ex_odd hS ρ m i (hm ▸ hodd)]
    simp
  · rfl

theorem src_sym (G : Lines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (A : ι → Fin XS → Bool) :
    Sym (G.src U ρ A) := by
  intro i
  let f : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun D => Function.update D i (!D i), fun D => Function.update D i (!D i), fun D => by
      funext j; by_cases h : j = i <;> simp [h, Function.update_of_ne], fun D => by
      funext j; by_cases h : j = i <;> simp [h, Function.update_of_ne]⟩
  refine ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) f)),
    fun ξ => rfl, fun ξ => ?_⟩
  funext j
  by_cases h : j = i
  · subst h
    simp [Lines.src, Moulin.Proof.Renyi.flip, sgn, f, Lines.t]
    split <;> simp_all
  · simp [Lines.src, Moulin.Proof.Renyi.flip, sgn, f, Lines.t, Function.update_of_ne h]

end MoulinTracked.Proof.Signs
