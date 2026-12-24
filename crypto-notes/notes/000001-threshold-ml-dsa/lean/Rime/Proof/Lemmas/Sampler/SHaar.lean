import Rime.Proof.Lemmas.Sampler.SHaarJ
import Rime.Proof.Lemmas.Sampler.SStmt

open scoped BigOperators Nat
open PowerSeries

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

theorem dep_le (l n : ℕ) : dep l n ≤ l := by
  unfold dep; split_ifs
  · exact min_le_right _ _
  · exact Nat.zero_le _

theorem level_L2' (m : List ℕ) (l n j : ℕ) (hl : l < j) (hpos : ∀ i < l, 1 ≤ m.getD i 0) :
    ∑ s ∈ Finset.range (2 ^ j), coeff n (KS m l * OS m 0 l (s : ℤ)) ^ 2 ≤ 2 ^ j * lev2 m l n := by
  have hd := dep_le l n
  have h := level_L2 m (l - dep l n) (dep l n) n j (by omega) (fun i hi => hpos i (by omega))
  rw [Nat.sub_add_cancel hd] at h
  unfold lev2; exact h

theorem level_sup' (m : List ℕ) (l n : ℕ) (hpos : ∀ i < l, 1 ≤ m.getD i 0) (s : ℤ) :
    |coeff n (KS m l * OS m 0 l s)| ≤ levS m l n := by
  have hd := dep_le l n
  have hM : ∀ σ : ℤ, 0 ≤ σ → σ < 2 ^ dep l n → majC m (l - dep l n + dep l n) (dep l n) σ n ≤ levS m l n := by
    intro σ h0 h1
    rw [Nat.sub_add_cancel hd]
    unfold levS
    have hσ : σ.toNat < 2 ^ dep l n := by
      have : ((σ.toNat : ℕ) : ℤ) < 2 ^ dep l n := by rw [Int.toNat_of_nonneg h0]; exact h1
      exact_mod_cast this
    have := le_ciSup (Finite.bddAbove_range fun s : Fin (2 ^ dep l n) => majC m l (dep l n) ((s : ℕ) : ℤ) n)
      ⟨σ.toNat, hσ⟩
    simpa [Int.toNat_of_nonneg h0] using this
  have h := level_sup m (l - dep l n) (dep l n) n (fun i hi => hpos i (by omega)) (levS m l n) hM s
  rwa [Nat.sub_add_cancel hd] at h

theorem coeff_decomp (m : List ℕ) (n : ℕ) (s : ℤ) :
    coeff n (PS m * ES m m.length s - 1) =
      coeff n (rhoS m) + ∑ l ∈ Finset.range m.length, coeff n (KS m l * OS m 0 l s) := by
  rw [decomp, map_add, map_sum]

theorem haarL2 : HaarL2 := by
  intro m hpos n
  have hf : ∀ l < m.length, ∀ s : ℤ, (fun l s => coeff n (KS m l * OS m 0 l s)) l (s + 2 ^ l) =
      - (fun l s => coeff n (KS m l * OS m 0 l s)) l s := by
    intro l _ s
    show coeff n (KS m l * OS m 0 l (s + 2 ^ l)) = -coeff n (KS m l * OS m 0 l s)
    rw [OS_add_pow, mul_neg, map_neg]
  simp_rw [coeff_decomp]
  rw [sum_sq_orth m.length _ (fun l s => coeff n (KS m l * OS m 0 l s)) hf]
  have hlev : ∀ l ∈ Finset.range m.length,
      ∑ s ∈ Finset.range (2 ^ m.length), coeff n (KS m l * OS m 0 l (s : ℤ)) ^ 2 ≤ 2 ^ m.length * lev2 m l n := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    exact level_L2' m l n m.length hl' fun i hi => hpos i (by omega)
  have h2 : (0 : ℝ) < 2 ^ m.length := by positivity
  rw [div_le_iff₀ h2]
  have := Finset.sum_le_sum hlev
  rw [← Finset.mul_sum] at this
  nlinarith

theorem haarSup : HaarSup := by
  intro m hpos n s
  rw [coeff_decomp]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  exact level_sup' m l n (fun i hi => hpos i (by omega)) s

end Rime.Lemmas.Sampler.S
