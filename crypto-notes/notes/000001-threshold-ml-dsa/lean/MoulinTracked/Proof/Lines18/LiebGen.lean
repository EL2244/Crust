import Moulin.Proof.Renyi.Khin

open Finset
open scoped Nat

namespace MoulinTracked.Proof.Lines18.Lieb

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Khin

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}

noncomputable def wn (U : Matrix ι ι ℝ) (R : Finset ι) (η : ι → Bool) : ℝ := opn (WS U R η)

lemma wn_nonneg (R : Finset ι) (η : ι → Bool) : 0 ≤ wn U R η := norm_nonneg _
lemma wn_le_one (hU : Flat U) (R : Finset ι) (η : ι → Bool) : wn U R η ≤ 1 := opnLeOne U hU R η

theorem mgf_wn (hU : Flat U) {R : Finset ι} (hR : R.Nonempty) {μ θ : ℝ} (hμ : (R.card : ℝ) / Fintype.card ι ≤ μ)
    (hθ : 0 ≤ θ) : avg (fun η => Real.exp (θ * wn U R η)) ≤ 2 * R.card * Real.cosh (θ * μ) ^ (1 / μ) := by
  have c1 : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  have c2 : (0 : ℝ) < Fintype.card ι := by obtain ⟨i, -⟩ := hR; exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hμ0 := (div_pos c1 c2).trans_le hμ
  have hu := frame_rows hU R
  have hn : ∀ a, rows U R a ⬝ᵥ rows U R a ≤ μ := fun a => (rows_norm hU R a).le.trans hμ
  set u := rows U R
  have h1 := mgf_le hu hμ0 hn (spX u) hθ
  have h2 := mgf_le hu hμ0 hn (fun η => negSp u η (spX u (negAll η))) hθ
  have h3 : avg (fun η => ∑ i, Real.exp (θ * (negSp u η (spX u (negAll η))).lam i)) =
      avg (fun η => ∑ i, Real.exp (θ * -(spX u η).lam i)) :=
    avg_equiv negAll fun η => ∑ i, Real.exp (θ * -(spX u η).lam i)
  rw [h3, Fintype.card_coe] at h2
  rw [Fintype.card_coe] at h1
  have : Nonempty R := hR.to_subtype
  calc _ ≤ avg (fun η => ∑ i, Real.exp (θ * (spX u η).lam i) + ∑ i, Real.exp (θ * -(spX u η).lam i)) := by
        refine avg_mono fun η => ?_
        obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |(spX u η).lam i|) univ_nonempty
        have h4 : wn U R η ≤ |(spX u η).lam i| := (spX u η).opn_le (abs_nonneg _) fun j => hi j (mem_univ _)
        have h5 := single_le_sum (f := fun j => Real.exp (θ * (spX u η).lam j)) (fun j _ => (Real.exp_pos _).le) (mem_univ i)
        have h6 := single_le_sum (f := fun j => Real.exp (θ * -(spX u η).lam j)) (fun j _ => (Real.exp_pos _).le) (mem_univ i)
        refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 hθ)).trans ?_
        rcases abs_cases ((spX u η).lam i) with h | h <;> rw [h.1] <;>
          linarith [Real.exp_pos (θ * (spX u η).lam i), Real.exp_pos (θ * -(spX u η).lam i)]
    _ ≤ _ := by rw [avg_add]; linarith

theorem mgf_nat (hU : Flat U) {R : Finset ι} (hR : R.Nonempty) {s n : ℕ} (hs : R.card ≤ s) (hn : 0 < n)
    (hsn : s * n ≤ Fintype.card ι) {v : ℝ} (hv : 0 ≤ v) :
    avg (fun η => Real.exp (n * v * wn U R η)) ≤ 2 * s * Real.cosh v ^ n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have c2 : (0 : ℝ) < Fintype.card ι := by obtain ⟨i, -⟩ := hR; exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hs' : (R.card : ℝ) ≤ s := by exact_mod_cast hs
  have hsn' : (s : ℝ) * n ≤ Fintype.card ι := by exact_mod_cast hsn
  have h := mgf_wn hU hR (μ := 1 / n) (θ := n * v) (by rw [div_le_div_iff₀ c2 n0]; nlinarith) (by positivity)
  rw [one_div_one_div, Real.rpow_natCast, show n * v * (1 / (n : ℝ)) = v by field_simp] at h
  exact h.trans (by gcongr)

end MoulinTracked.Proof.Lines18.Lieb
