import MoulinTracked.Proof.Lines35.LibDegA
import MoulinTracked.Proof.Lines35.LibF0B
import MoulinTracked.Proof.Lines35.LibNamesWal
import MoulinTracked.Proof.Signs.F0A
open Moulin.Proof.Renyi

open MeasureTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma src_rot (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (A : ι → Fin XS → Bool) (f : (ι → ℝ) → ℝ) :
    (G.src U ρ A).Ex f = ∑ θ : Th ι Pt, (1 / (Fintype.card (Th ι Pt) : ℝ)) *
      avg (fun ε => f (ρ • Moulin.Proof.Renyi.flip ε (U *ᵥ fun a => G.tl a (G.bB A θ.1 a, θ.2.1 a, θ.2.2 a) / G.σt))) := by
  unfold Src.Ex avg
  simp only [PLines.src, t_eq_tl, Fintype.sum_prod_type]
  have e : (Fintype.card (Sec ι Pt) : ℝ) = Fintype.card (Th ι Pt) * 2 ^ Fintype.card ι := by
    simp only [Sec, Th, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, prod_const, card_univ]
    push_cast; ring
  refine sum_congr rfl fun s _ => sum_congr rfl fun e1 _ => sum_congr rfl fun e2 _ => ?_
  rw [← mul_sum, e]
  field_simp

lemma wick_momP {Θ : Type} [Fintype Θ] (w : Θ → ℝ) (τ : Θ → ι → ℝ) (ρ : ℝ) (K : ℕ) (x : ι → ℝ) :
    wick (ρ ^ K • momP w τ K) x = chaos univ K (fun m => ∑ θ, w θ * ∏ a, (ρ ^ m a * h (m a) (τ θ a))) x := by
  rw [(wickS0 ι).smul, momP, (wickS0 ι).sum, chaos, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hK : ∑ a, m a = K := (mem_piAntidiag.1 hm).1
  rw [show ∀ c : ℝ, monomial (Finsupp.equivFunOnFinite.symm m) c =
    c • monomial (Finsupp.equivFunOnFinite.symm m) (1 : ℝ) from fun c => by rw [smul_monomial, smul_eq_mul, mul_one],
    (wickS0 ι).smul, wick_monomial]
  have hs : (∏ a, √((m a)! : ℝ)) * (∏ a, √((m a)! : ℝ)) = ∏ a, ((m a)! : ℝ) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun a _ => Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h0 : ∏ a, √((m a)! : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun a _ => by positivity
  simp only [Hm, h, prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum, hK, Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [← hs, sum_div, sum_mul, mul_sum, sum_mul]
  exact sum_congr rfl fun θ _ => by field_simp

lemma pi_rot_sum {α : Type} (s : Finset α) (c : α → ℝ) (g : α → (ι → ℝ) → ℝ) (U : Matrix ι ι ℝ) (y : ι → ℝ) :
    Pi (rot U fun x => ∑ i ∈ s, c i * g i x) y = ∑ i ∈ s, c i * Pi (rot U (g i)) y := by
  unfold Pi rot avg
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, mul_div_assoc]

lemma wick_projK {Ξ Θ : Type} [Fintype Ξ] [Fintype Θ] (S : Src Ξ ι) {ρ : ℝ} (hρ : ρ ≠ 0) {U : Matrix ι ι ℝ}
    (hU : Uᵀ * U = 1) (w : Θ → ℝ) (τ : Θ → ι → ℝ)
    (hS : ∀ f, S.Ex f = ∑ θ, w θ * avg (fun ε => f (ρ • Moulin.Proof.Renyi.flip ε (U *ᵥ τ θ)))) (K : ℕ) :
    wick (projK S ρ K) = Pi (rot U (chaos univ K fun m => ∑ θ, w θ * ∏ a, (ρ ^ m a * h (m a) (τ θ a)))) := by
  rw [projK_rot S hρ hU w τ hS K, ← funext (wick_momP w τ ρ K), (wickS0 ι).pi_rot U _ hU, map_smul]
  congr 1
  unfold piP
  simp only [map_smul, ← smul_sum]
  rw [smul_comm]

theorem expand (G : PLines ι Pt XS) : Expand G := by
  intro U ρ hU hρ A K y
  rw [wick_projK _ hρ hU _ _ (src_rot G U ρ A) K]
  unfold GS
  rw [← pi_rot_sum]
  congr 2
  funext x
  unfold chaos
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [walsh_prod G A fun a ω => ρ ^ m a * h (m a) (G.tl a ω / G.σt), sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_assoc]
  congr 2
  refine prod_congr rfl fun a _ => ?_
  rw [lc, ← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun ω _ => by ring

theorem zero_term (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} {ρ : ℝ} (hU : Uᵀ * U = 1) (hρ : ρ ≠ 0) (K : ℕ) :
    wick (projK (G.srcInd U ρ) ρ K) = GS G U ρ (fun _ => ∅) K := by
  rw [wick_projK _ hρ hU _ _ (srcInd_rot G U ρ) K]
  unfold GS
  congr 3
  funext m
  rw [← mul_sum, ← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) (fun a (ω : LCoin XS) => ρ ^ m a * h (m a) (G.tl a ω / G.σt))]
  simp only [lc, chiT, prod_empty, one_mul, ← mul_sum, prod_mul_distrib, prod_div_distrib, prod_const, card_univ]
  rw [Fintype.card_fun]; push_cast; ring

def negL (XS : ℕ) : LCoin XS ≃ LCoin XS :=
  ⟨fun ω => (fun x => !ω.1 x, !ω.2.1, !ω.2.2), fun ω => (fun x => !ω.1 x, !ω.2.1, !ω.2.2),
    fun ω => by simp, fun ω => by simp⟩

lemma ite_not (b : Bool) : (if (!b) = true then (1 : ℝ) else -1) = -(if b = true then 1 else -1) := by
  cases b <;> simp

theorem lc_odd (G : PLines ι Pt XS) (ρ : ℝ) (a : ι) {T : Finset (Fin XS)} (hT : Odd T.card) (k : ℕ) :
    lc G ρ a T k = 0 := by
  have h1 : ∀ ω, G.tl a (negL XS ω) = G.tl a ω := fun ω => by
    unfold PLines.tl negL
    simp only [Equiv.coe_fn_mk, ite_not]
    have e1 : ∑ x : Fin XS, (if x.val < G.low then -(if ω.1 x = true then (1 : ℝ) else -1) else 0) =
        -∑ x : Fin XS, if x.val < G.low then (if ω.1 x = true then (1 : ℝ) else -1) else 0 := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by split_ifs <;> simp
    have e2 : ∑ x : Fin XS, (if x.val < G.low then 0 else (G.w a x : ℝ) * -(if ω.1 x = true then (1 : ℝ) else -1)) =
        -∑ x : Fin XS, if x.val < G.low then 0 else (G.w a x : ℝ) * (if ω.1 x = true then (1 : ℝ) else -1) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [e1, e2]; ring
  have h2 : ∀ ω : LCoin XS, chiT (negL XS ω).1 T = -chiT ω.1 T := fun ω => by
    unfold chiT sgn negL
    simp only [Equiv.coe_fn_mk, ite_not]
    rw [prod_neg, hT.neg_one_pow]; ring
  rw [lc, sum_zero_of_flip (negL XS) _ fun ω => by rw [h1, h2]; ring]
  simp

lemma h_zero (x : ℝ) : h 0 x = 1 := by simp [h, He]

lemma lc_zero (G : PLines ι Pt XS) (ρ : ℝ) (a : ι) (T : Finset (Fin XS)) :
    lc G ρ a T 0 = if T = ∅ then 1 else 0 := by
  simp only [lc, pow_zero, one_mul, h_zero, mul_one]
  split_ifs with hT
  · subst hT; simp [chiT]
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hT
    let e : LCoin XS ≃ LCoin XS := ⟨fun ω => (Function.update ω.1 x (!ω.1 x), ω.2),
      fun ω => (Function.update ω.1 x (!ω.1 x), ω.2), fun ω => by simp, fun ω => by simp⟩
    rw [sum_zero_of_flip e _ fun ω => ?_, zero_div]
    unfold chiT
    rw [← mul_prod_erase T _ hx, ← mul_prod_erase T _ hx]
    have e1 : sgn (e ω).1 x = -sgn ω.1 x := by
      simp only [e, sgn, Equiv.coe_fn_mk, Function.update_self, ite_not]
    rw [e1, prod_congr rfl fun z hz => (show sgn (e ω).1 z = sgn ω.1 z by
      simp [e, sgn, Function.update_of_ne (ne_of_mem_erase hz)])]
    ring

end MoulinTracked.Proof.Signs35.Names
