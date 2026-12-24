import Moulin.Proof.Nonce.TabCnt
import Moulin.Proof.Nonce.TabProd

open Finset

set_option linter.constructorNameAsVariable false

namespace Moulin.Proof.Nonce
open Moulin.Proof.Nonce.Htab Moulin.Proof.Nonce.Hcnt

namespace Hpair

def negE : Om ≃ Om := Equiv.prodCongr flipE (Equiv.refl _)

lemma tv_negE (ω : Om) : tv (negE ω) = -tv ω := by
  obtain ⟨η, β⟩ := ω
  exact tv_flip η β

noncomputable def φ (m : ℤ) : ℝ := if m < 0 then 2 else if m = 0 then 1 else 0

lemma sum_neg (F : Om → ℝ) : ∑ ω, F (negE ω) = ∑ ω, F ω := Equiv.sum_comp negE F

theorem atoms_fold (f γ : ℤ → ℝ) (hf : ∀ t, f (-t) = f t) (hγ : ∀ d, γ (-d) = γ d) :
    ∑ ω : Om, ∑ ω' : Om, f (tv ω) * f (tv ω') * γ (tv ω - tv ω') =
      ∑ ω : Om, ∑ ω' : Om, f (tv ω) * f (tv ω') * γ (tv ω + tv ω') * φ (tv ω + tv ω') := by
  have h1 : ∑ ω : Om, ∑ ω' : Om, f (tv ω) * f (tv ω') * γ (tv ω - tv ω') =
      ∑ ω : Om, ∑ ω' : Om, f (tv ω) * f (tv ω') * γ (tv ω + tv ω') := by
    refine sum_congr rfl fun ω _ => ?_
    rw [← sum_neg (fun ω' => f (tv ω) * f (tv ω') * γ (tv ω - tv ω'))]
    refine sum_congr rfl fun ω' _ => ?_
    rw [tv_negE, hf, sub_neg_eq_add]
  have hpos : ∑ ω : Om, ∑ ω' : Om, f (tv ω) * f (tv ω') * γ (tv ω + tv ω') *
        (if 0 < tv ω + tv ω' then 1 else 0) =
      ∑ ω : Om, ∑ ω' : Om, f (tv ω) * f (tv ω') * γ (tv ω + tv ω') *
        (if tv ω + tv ω' < 0 then 1 else 0) := by
    rw [← sum_neg (fun ω => ∑ ω' : Om, f (tv ω) * f (tv ω') * γ (tv ω + tv ω') *
        (if 0 < tv ω + tv ω' then 1 else 0))]
    refine sum_congr rfl fun ω _ => ?_
    rw [← sum_neg (fun ω' => f (tv (negE ω)) * f (tv ω') * γ (tv (negE ω) + tv ω') *
        (if 0 < tv (negE ω) + tv ω' then 1 else 0))]
    refine sum_congr rfl fun ω' _ => ?_
    rw [tv_negE, tv_negE, hf, hf, ← neg_add, hγ]
    simp only [neg_pos]
  have hsplit : ∀ ω ω' : Om, f (tv ω) * f (tv ω') * γ (tv ω + tv ω') =
      f (tv ω) * f (tv ω') * γ (tv ω + tv ω') * φ (tv ω + tv ω') +
      (f (tv ω) * f (tv ω') * γ (tv ω + tv ω') * (if 0 < tv ω + tv ω' then 1 else 0) -
        f (tv ω) * f (tv ω') * γ (tv ω + tv ω') * (if tv ω + tv ω' < 0 then 1 else 0)) := by
    intro ω ω'
    unfold φ
    rcases lt_trichotomy (tv ω + tv ω') 0 with h | h | h
    · rw [if_pos h, if_neg (by omega), if_pos h]; ring
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega)]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega)]; ring
  rw [h1, sum_congr rfl fun ω _ => sum_congr rfl fun ω' _ => hsplit ω ω']
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [hpos, sub_self, add_zero]

theorem atoms_values (K : ℤ → ℤ → ℝ) :
    ∑ ω : Om, ∑ ω' : Om, K (tv ω) (tv ω') =
      ∑ s ∈ range (2 * T + 1), ∑ s' ∈ range (2 * T + 1),
        (cnt s : ℝ) * cnt s' * K ((s : ℤ) - T) ((s' : ℤ) - T) := by
  rw [sum_F (fun t => ∑ ω' : Om, K t (tv ω'))]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_F (fun u => K ((s : ℤ) - T) u), nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun s' _ => ?_
  rw [nsmul_eq_mul]; ring

theorem pair_bound (n nG P GD : ℕ) (N ea ga : ℕ → ℕ) (f γ : ℤ → ℝ) (hf0 : ∀ t, 0 ≤ f t)
    (hγ0 : ∀ d, 0 ≤ γ d) (hγ1 : γ 0 = 1)
    (hE : ∀ s < 2 * n + 1, f ((s : ℤ) - n) * 2 ^ P ≤ ea s)
    (hG : ∀ d < nG, 0 < d → γ (-(d : ℤ)) * 2 ^ P ≤ ga d) (hG0 : 0 < nG → 2 ^ P ≤ 2 * ga 0)
    (hGD : ∀ d : ℕ, nG ≤ d → γ (-(d : ℤ)) * 2 ^ P ≤ GD) :
    ∑ s ∈ range (2 * n + 1), ∑ s' ∈ range (2 * n + 1),
        (N s : ℝ) * N s' * (f ((s : ℤ) - n) * f ((s' : ℤ) - n) *
          γ (((s : ℤ) - n) + ((s' : ℤ) - n)) * φ (((s : ℤ) - n) + ((s' : ℤ) - n))) ≤
      2 * ((coef3 (2 * n + 1) nG (fun s => N s * ea s) ga (2 * n) : ℝ) +
        GD * (∑ s ∈ range (2 * n + 1), ((N s * ea s : ℕ) : ℝ)) ^ 2) / 2 ^ (3 * P) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hterm : ∀ s ∈ range (2 * n + 1), ∀ s' ∈ range (2 * n + 1),
      (N s : ℝ) * N s' * (f ((s : ℤ) - n) * f ((s' : ℤ) - n) *
          γ (((s : ℤ) - n) + ((s' : ℤ) - n)) * φ (((s : ℤ) - n) + ((s' : ℤ) - n))) ≤
        (2 * (((if s + s' ≤ 2 * n ∧ 2 * n - s - s' < nG then
            N s * ea s * ga (2 * n - s - s') * (N s' * ea s') else 0 : ℕ) : ℝ) +
          GD * (((N s * ea s : ℕ) : ℝ) * ((N s' * ea s' : ℕ) : ℝ)))) / 2 ^ (3 * P) := by
    intro s hs s' hs'
    have e1 := hE s (mem_range.1 hs)
    have e2 := hE s' (mem_range.1 hs')
    have hA : (0 : ℝ) ≤ ((N s * ea s : ℕ) : ℝ) * ((N s' * ea s' : ℕ) : ℝ) := by positivity
    have hpow : (2 : ℝ) ^ (3 * P) = 2 ^ P * 2 ^ P * 2 ^ P := by rw [← pow_add, ← pow_add]; ring_nf
    have key : ∀ w : ℝ, γ (((s : ℤ) - n) + ((s' : ℤ) - n)) * φ (((s : ℤ) - n) + ((s' : ℤ) - n)) * 2 ^ P ≤ w →
        0 ≤ γ (((s : ℤ) - n) + ((s' : ℤ) - n)) * φ (((s : ℤ) - n) + ((s' : ℤ) - n)) →
        (N s : ℝ) * N s' * (f ((s : ℤ) - n) * f ((s' : ℤ) - n) *
          γ (((s : ℤ) - n) + ((s' : ℤ) - n)) * φ (((s : ℤ) - n) + ((s' : ℤ) - n))) ≤
        ((N s * ea s : ℕ) : ℝ) * ((N s' * ea s' : ℕ) : ℝ) * w / 2 ^ (3 * P) := by
      intro w hw hw0
      rw [le_div_iff₀ (by positivity), hpow]
      have h0 := hf0 ((s : ℤ) - n)
      have h0' := hf0 ((s' : ℤ) - n)
      push_cast
      calc (N s : ℝ) * N s' * (f ((s : ℤ) - n) * f ((s' : ℤ) - n) *
            γ (((s : ℤ) - n) + ((s' : ℤ) - n)) * φ (((s : ℤ) - n) + ((s' : ℤ) - n))) * (2 ^ P * 2 ^ P * 2 ^ P)
          = ((N s : ℝ) * (f ((s : ℤ) - n) * 2 ^ P)) * ((N s' : ℝ) * (f ((s' : ℤ) - n) * 2 ^ P)) *
              (γ (((s : ℤ) - n) + ((s' : ℤ) - n)) * φ (((s : ℤ) - n) + ((s' : ℤ) - n)) * 2 ^ P) := by ring
        _ ≤ ((N s : ℝ) * ea s) * ((N s' : ℝ) * ea s') * w := by gcongr
    by_cases hle : s + s' ≤ 2 * n
    · obtain ⟨d, hd⟩ : ∃ d, d = 2 * n - s - s' := ⟨_, rfl⟩
      have hm : ((s : ℤ) - n) + ((s' : ℤ) - n) = -(d : ℤ) := by omega
      rw [← hd]
      rw [hm] at key ⊢
      have hφ2 : φ (-(d : ℤ)) ≤ 2 := by unfold φ; split_ifs <;> norm_num
      have hφ0 : 0 ≤ φ (-(d : ℤ)) := by unfold φ; split_ifs <;> norm_num
      have hw0 : 0 ≤ γ (-(d : ℤ)) * φ (-(d : ℤ)) := mul_nonneg (hγ0 _) hφ0
      by_cases hdG : d < nG
      · rw [if_pos ⟨hle, hdG⟩]
        have hw : γ (-(d : ℤ)) * φ (-(d : ℤ)) * 2 ^ P ≤ 2 * ga d := by
          rcases Nat.eq_zero_or_pos d with h0 | h0
          · subst h0
            have := hG0 hdG
            have h' : ((2 ^ P : ℕ) : ℝ) ≤ ((2 * ga 0 : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at h'
            simp only [Nat.cast_zero, neg_zero, hγ1, φ, lt_irrefl, if_false, if_true]
            linarith
          · have := hG d hdG h0
            nlinarith [hγ0 (-(d : ℤ)), mul_nonneg (hγ0 (-(d : ℤ))) hP.le]
        refine (key _ hw hw0).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        push_cast
        have : (0 : ℝ) ≤ GD * ((N s : ℝ) * ea s * ((N s' : ℝ) * ea s')) := by positivity
        nlinarith
      · rw [if_neg (fun h => hdG h.2)]
        have hw : γ (-(d : ℤ)) * φ (-(d : ℤ)) * 2 ^ P ≤ 2 * GD := by
          have := hGD d (by omega)
          nlinarith [hγ0 (-(d : ℤ)), mul_nonneg (hγ0 (-(d : ℤ))) hP.le]
        refine (key _ hw hw0).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        push_cast
        nlinarith
    · have hφ : φ (((s : ℤ) - n) + ((s' : ℤ) - n)) = 0 := by
        unfold φ; rw [if_neg (by omega), if_neg (by omega)]
      rw [hφ, mul_zero, mul_zero]
      positivity
  refine (sum_le_sum fun s hs => sum_le_sum fun s' hs' => hterm s hs s' hs').trans (le_of_eq ?_)
  rw [coef3_pairs, sq, sum_mul_sum]
  push_cast
  simp only [← sum_div, ← mul_sum, sum_add_distrib]

end Hpair

end Moulin.Proof.Nonce
