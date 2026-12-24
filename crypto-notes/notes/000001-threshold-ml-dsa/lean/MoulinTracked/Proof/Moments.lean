import MoulinTracked.Proof.Lines18.Join
import MoulinTracked.Proof.Lines18.Tie
import MoulinTracked.Proof.Lines35.Join
import MoulinTracked.Proof.Lines35.LibDegB
import MoulinTracked.Proof.Lines35.Tie
import MoulinTracked.Proof.Signs.DegB
import MoulinTracked.Proof.Table
open MoulinTracked.Proof.Signs MoulinTracked.Rejection Moulin.Proof.Renyi
open Finset
noncomputable section
namespace MoulinTracked.Proof.Game
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs
open Moulin.Rejection (real)
variable {Pub Sec : Type} [Fintype Pub] [Fintype Sec] {m H : ℕ}

theorem moments_of {N : Source Pub Sec m} {W : PSrc Pub Sec (Fin H)} {ρ : ℝ} {mixed : Pub → Sec → Fin H → ℤ}
    (t : Tie N W ρ mixed) (h1 : ∀ α, Signs.Sym (W.S α)) (h2 : ∀ α g, (W.S α).Ex (fun x => He 2 (x g / ρ)) = 0) : Moments N := by
  intro α j i
  have e (β : Sec) : Sum.elim (real (N.nonce α β j)).1 (real (N.nonce α β j)).2 i = (mixed α β (spot t.fits j i) : ℝ) := by
    rw [t.nonce]; cases i <;> rfl
  simp only [e]
  generalize spot t.fits j i = g
  have k0 := t.κ_pos; have k2 := t.κ_sq; have r0 := t.rho_pos
  constructor
  · obtain ⟨f, -, hx⟩ := h1 α g
    have s : ∑ β, (mixed α (f β) g : ℝ) = -∑ β, (mixed α β g : ℝ) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun β _ => mul_left_cancel₀ k0.ne' ?_
      rw [← t.x, hx, Function.update_self, t.x, mul_neg]
    rw [f.sum_comp fun β => (mixed α β g : ℝ)] at s
    linarith
  · have he (y : ℝ) : He 2 y = y ^ 2 - 1 := by simp [He, Polynomial.hermite_succ]; ring
    have h := h2 α g
    have hs := (W.S α).sum_w
    obtain ⟨β₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := (W.S α).w) (by rw [hs]; exact one_ne_zero)
    simp only [Src.Ex, he, t.x, fun β => t.w α β β₀, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h hs
    have w0 : (W.S α).w β₀ ≠ 0 := fun z => by rw [z, mul_zero] at hs; exact zero_ne_one hs
    have h3 := (mul_eq_zero.1 h).resolve_left w0
    generalize ρ / √N.variance = κ at *
    simp only [div_pow, mul_pow, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_div, ← mul_sum,
      ← k2] at h3
    have := t.var_pos
    field_simp at h3
    linarith

theorem he_of_projK {ι Ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype Ξ] {S : Src Ξ ι} {ρ : ℝ} (hρ : ρ ≠ 0)
    (h : projK S ρ 2 = 0) (g : ι) : S.Ex (fun x => He 2 (x g / ρ)) = 0 := by
  have e := projK_coeff S ρ 2 (Finsupp.single g 2)
  have p (x : ι → ℝ) : ∏ i, He (Finsupp.single g 2 i) (x i / ρ) = He 2 (x g / ρ) := by
    rw [prod_eq_single g (fun b _ hb => by simp [Finsupp.single_eq_of_ne hb, He]) (by simp)]; simp
  rw [h, MvPolynomial.coeff_zero, if_pos (by simp [Finsupp.single_apply])] at e
  simp only [p] at e
  have f : ∏ i, ((Finsupp.single g 2 i).factorial : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  exact (mul_eq_zero.1 ((div_eq_zero_iff.1 e.symm).resolve_right f)).resolve_left (pow_ne_zero _ hρ)

open MoulinTracked.Proof.Lines18 in
theorem moments18 : Moments source18 := moments_of P18.tie law_sym fun A => he_of_projK rho_pos.ne' (by
  rw [law_eq, lines_eq]; exact (low_deg_zero rho_pos.ne' (Or.inl rfl)).1 V A V_flat.orth)
open MoulinTracked.Proof.Lines35 in
theorem moments35 : Moments source35 := moments_of P35.tie law_sym fun A => he_of_projK rho_pos.ne' (by
  rw [law_eq, lines_eq]; exact Signs35.low_deg_zero rho_pos.ne' (Or.inl rfl) V A V_flat.orth)

section table
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ)
theorem sym_srcG : Signs.Sym (srcG L ρ U) := fun i => by
  refine ⟨(Function.Involutive.toPerm (fun ε : ι → Bool => Function.update ε i (!ε i)) fun ε => ?_).prodCongr
    (Equiv.refl _), fun _ => rfl, fun ξ => funext fun j => ?_⟩
  · funext b; by_cases h : b = i <;> simp [h]
  · by_cases h : j = i
    · subst h; cases hx : ξ.1 j <;> simp [srcG, Law.x, _root_.Moulin.Proof.Renyi.flip, sgn, hx, Function.Involutive.toPerm]
    · simp [srcG, Law.x, _root_.Moulin.Proof.Renyi.flip, sgn, h, Function.Involutive.toPerm]
theorem pair_law (a b : ι) : ∑ om : ι → Ω, (∏ i, L.w (om i)) * (L.val (om a) * L.val (om b)) = if a = b then 1 else 0 := by
  have m1 : ∑ ω, L.w ω * L.val ω = 0 := by
    have := L.neg.sum_comp fun ω => L.w ω * L.val ω
    simp only [L.w_neg, L.val_neg, mul_neg, sum_neg_distrib] at this
    linarith
  have e (om : ι → Ω) : (∏ i, L.w (om i)) * (L.val (om a) * L.val (om b)) =
      ∏ i, L.w (om i) * ((if i = a then L.val (om i) else 1) * if i = b then L.val (om i) else 1) := by
    simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  simp only [e]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (t := fun _ => univ)
    (f := fun i ω => L.w ω * ((if i = a then L.val ω else 1) * if i = b then L.val ω else 1))]
  split_ifs with h
  · subst h
    refine prod_eq_one fun i _ => ?_
    by_cases h : i = a
    · simpa only [if_pos h, ← pow_two] using L.var
    · simpa only [if_neg h, mul_one] using L.sum_w
  · exact prod_eq_zero (mem_univ a) (by simpa only [if_true, if_neg h, mul_one] using m1)
theorem he_srcG (hρ : ρ ≠ 0) (hU : U.transpose * U = 1) (g : ι) : (srcG L ρ U).Ex (fun x => He 2 (x g / ρ)) = 0 := by
  have he (y : ℝ) : He 2 y = y ^ 2 - 1 := by simp [He, Polynomial.hermite_succ]; ring
  have row : ∑ a, U g a * U g a = 1 := by
    have hU' : U * U.transpose = 1 := mul_eq_one_comm.1 hU
    simpa [Matrix.mul_apply] using congrFun (congrFun hU' g) g
  have one : ∑ om : ι → Ω, ∏ i, L.w (om i) = 1 := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [L.sum_w]
  have e (ε : ι → Bool) (om : ι → Ω) : (L.x ρ U ε om g / ρ) ^ 2 = ∑ a, ∑ b, U g a * U g b * (L.val (om a) * L.val (om b)) := by
    show (ρ * (sgn ε g * ∑ a, U g a * L.val (om a)) / ρ) ^ 2 = _
    rw [mul_div_cancel_left₀ _ hρ, mul_pow, show sgn ε g ^ 2 = 1 by unfold sgn; split <;> norm_num, one_mul, pow_two,
      sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have swap (w : ℝ) (a b : ι) (v : ℝ) : w * (U g a * U g b * v) = U g a * U g b * (w * v) := by ring
  have z (ε : ι → Bool) : ∑ om : ι → Ω, (∏ i, L.w (om i)) * He 2 (L.x ρ U ε om g / ρ) = 0 := by
    simp only [he, e, mul_sub, sum_sub_distrib, mul_one, one, mul_sum]
    rw [sum_comm]
    simp only [swap, sum_comm (s := (univ : Finset (ι → Ω))), ← mul_sum, pair_law, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, if_true, row, sub_self]
  rw [srcG_Ex, Law.Ex, avg]
  simp only [z, sum_const_zero, zero_div]
theorem momentsTable : Moments Table.source :=
  moments_of Tab.tie (fun _ => sym_srcG _ _ _) fun _ =>
    he_srcG _ _ _ Tab.tie.rho_pos.ne' (Tab.flat_sub Tab.split3 FlatM.flat_Ubuilt).orth
end table
end MoulinTracked.Proof.Game
