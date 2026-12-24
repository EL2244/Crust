import Glaze.Links.Statement.Samples
import Glaze.Samples.Proof.Column

/-! # The column test where one set holds over 64 digits

The proof is that of the column test on samples. At least 64 points are left, so 63 pairs or more meet. -/

noncomputable section

namespace Glaze.Links

open Finset Glaze.Samples
open Glaze.Lasting (chance chance_mono)
open scoped Classical

theorem narrowColumnClaim : NarrowColumnClaim := by
  intro p V n _ hp a θ Δ
  let vec : (_ : Column) × Digit → Fin V ⊕ Fin n → ZMod p := fun x i =>
    ((a i).key (θ i x.1) x.2 - (a i).key (θ i x.1) (Δ x.1)) / (dig x.2 - dig (Δ x.1))
  let img : (Fin n → Fin V → ZMod p) → (Fin V ⊕ Fin n → ZMod p) → Fin n → ZMod p := fun χ w l =>
    ∑ v, χ l v * w (.inl v) + w (.inr l)
  let pts : Finset ((_ : Column) × Digit) := univ.sigma fun c => univ.erase (Δ c)
  have hpts : pts.card = 40940 := by
    rw [card_sigma, sum_congr rfl fun c _ => card_erase_of_mem (mem_univ _), sum_const, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin]
    rfl
  let S := pts.offDiag.filter fun x => vec x.1 ≠ vec x.2
  have hS : (S.card : ℝ) ≤ 40940 * 40939 := by
    have := card_filter_le pts.offDiag fun x => vec x.1 ≠ vec x.2
    rw [offDiag_card, hpts] at this
    exact_mod_cast this
  have p0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  refine (markov_count S (fun x χ => img χ (vec x.1) = img χ (vec x.2)) _ (k := 126) (by norm_num) (ε := 1 / p ^ n)
    (fun x hx => ?_) fun χ hχ => ?_).trans ?_
  · have ne := (mem_filter.1 hx).2
    by_cases hv : (fun v => vec x.1 (.inl v) - vec x.2 (.inl v)) = 0
    · rw [chance_never fun χ e => ne (funext fun i => ?_)]
      · positivity
      have hv' : ∀ v, vec x.1 (.inl v) = vec x.2 (.inl v) := fun v => sub_eq_zero.1 (congrFun hv v)
      rcases i with v | l
      · exact hv' v
      · have := congrFun e l
        simp only [img, hv'] at this
        exact add_left_cancel this
    · refine (chance_mono fun χ e l => ?_).trans (meet_chance _ hv fun l => vec x.2 (.inr l) - vec x.1 (.inr l))
      have := congrFun e l
      simp only [img] at this
      simp only [mul_sub, sum_sub_distrib]
      linear_combination this
  · obtain ⟨u, y, G, hΔ, hy, hG, bad⟩ := hχ
    let A : Finset ((_ : Column) × Digit) := univ.sigma fun c => (G c).erase (Δ c)
    have hA : 64 ≤ A.card := by
      obtain ⟨c, hc⟩ := hG
      have e := card_erase_add_one (hΔ c)
      have := single_le_sum (f := fun c => ((G c).erase (Δ c)).card) (fun _ _ => Nat.zero_le _) (mem_univ c)
      rw [card_sigma]
      omega
    have image : ∀ x ∈ A, img χ (vec x) = u := fun x hx => funext fun l => by
      obtain ⟨ne, hx⟩ := mem_erase.1 (mem_sigma.1 hx).2
      have d := dig_sub_ne hp ne
      have e1 := hy _ _ hx l
      have e2 := hy _ _ (hΔ x.1) l
      simp only [img, vec, ← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib]
      rw [← add_div, div_eq_iff d]
      linear_combination e1 - e2
    obtain ⟨x₀, h₀⟩ : A.Nonempty := card_pos.1 (by omega)
    have : ∃ x₁ ∈ A, vec x₀ ≠ vec x₁ := by
      by_contra hn
      have same : ∀ x ∈ A, vec x₀ = vec x := fun x hx => by_contra fun e => hn ⟨x, hx, e⟩
      have line : ∀ i c, (a i).Line (θ i c) (vec x₀ i) (G c) := fun i c =>
        ⟨(a i).key (θ i c) (Δ c) - vec x₀ i * dig (Δ c), fun δ hδ => by
          by_cases e : δ = Δ c
          · rw [e]
          · have := congrFun (same ⟨c, δ⟩ (mem_sigma.2 ⟨mem_univ _, mem_erase.2 ⟨e, hδ⟩⟩)) i
            rw [eq_div_iff (dig_sub_ne hp e)] at this
            linear_combination -this⟩
      obtain ⟨c, hc⟩ := hG
      exact bad ⟨vec x₀, fun i => ⟨⟨_, _, line i c, hc⟩, line i⟩, fun l => (congrFun (image x₀ h₀) l).symm⟩
    obtain ⟨x₁, h₁, ne⟩ := this
    have sub : ∀ x ∈ A, x ∈ pts := fun x hx =>
      mem_sigma.2 ⟨mem_univ _, mem_erase.2 ⟨(mem_erase.1 (mem_sigma.1 hx).2).1, mem_univ _⟩⟩
    refine le_trans (by omega) (pairs_ge A vec h₀ h₁ ne _ fun x hx y hy e => ?_)
    exact (@mem_filter _ _ (_) _ _).2 ⟨mem_filter.2 ⟨mem_offDiag.2 ⟨sub x hx, sub y hy, fun e' => e (congrArg vec e')⟩, e⟩,
      (image x hx).trans (image y hy).symm⟩
  · have : (13301926 : ℝ) ≤ 2 ^ (23.7 : ℝ) := le_rpow 10 237 (by norm_num) (by norm_num) (by norm_num)
    rw [mul_one_div, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    linarith

end Glaze.Links

end
