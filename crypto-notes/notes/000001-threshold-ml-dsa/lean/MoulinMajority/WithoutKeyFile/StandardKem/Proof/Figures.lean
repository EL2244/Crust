import MoulinMajority.WithoutKeyFile.StandardKem.Joined
import MoulinMajority.WithoutKeyFile.Proof.Combined.Print
/-! # Values of the joined bound -/
open MoulinMajority.ManyKeys MoulinMajority.WithoutKeyFile.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.StandardKem
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
set_option exponentiation.threshold 6000
open MoulinMajority.StandardKem
variable {G : Setup} {k : Kit G}

theorem term_at {M : ℕ} (hc : Caps k M) (hs : spread k.K ≤ 1 / 2 ^ 255) {ε : ℝ} (e : 0 ≤ ε) : kemTerm k M ε ≤ 2 ^ 59 * ε + 1.001 / 2 ^ 85 := by
  obtain ⟨-, -, -, -, hM, hm, hh, -⟩ := hc
  have a : (M : ℝ) ≤ 2 ^ 73 := by exact_mod_cast hM
  have b : (k.m : ℝ) ≤ 2 ^ 39 := by exact_mod_cast hm
  have c : (#{p | k.host p = p} : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hh
  have s : 0 ≤ spread k.K := ENNReal.toReal_nonneg
  calc kemTerm k M ε ≤ 2 ^ 39 * 2 ^ 20 * (ε + 2 ^ 38 * (2 ^ 73 + 2) * (1 / 2 ^ 255)) := by unfold kemTerm; gcongr
    _ ≤ _ := by linarith
theorem term_few {M : ℕ} (hc : Caps k M) (hs : spread k.K ≤ 1 / 2 ^ 255) {ε : ℝ} (e : 0 ≤ ε) (hM : M + 2 ≤ 2 ^ 26) :
    kemTerm k M ε ≤ 2 ^ 59 * ε + 1 / 2 ^ 132 := by
  obtain ⟨-, -, -, -, -, hm, hh, -⟩ := hc
  have a : (M : ℝ) + 2 ≤ 2 ^ 26 := by exact_mod_cast hM
  have b : (k.m : ℝ) ≤ 2 ^ 39 := by exact_mod_cast hm
  have c : (#{p | k.host p = p} : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hh
  have s : 0 ≤ spread k.K := ENNReal.toReal_nonneg
  calc kemTerm k M ε ≤ 2 ^ 39 * 2 ^ 20 * (ε + 2 ^ 38 * 2 ^ 26 * (1 / 2 ^ 255)) := by unfold kemTerm; gcongr
    _ ≤ _ := by linarith
theorem shift {z z' a b c d y : ℝ} (h : z ≤ z') (e : z' + a + b + c + d ≤ y) : z + a + b + c + d ≤ y := by linarith
theorem figures : Figures := fun G k M hc hs => by
  have zero := inner_le (Y := 0) (c := 1) (c' := 1.001) (i := 500) (j := 134) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have deep := inner_near (Y := 1 / 2 ^ 59) (a := 1.001 / 2 ^ 59) (b := 1.1 / 2 ^ 59) (c := 1.15 / 2 ^ 59) (e := 1.2 / 2 ^ 59) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have flat := inner_near (Y := 1 / 2 ^ 96) (a := 1.001 / 2 ^ 96) (b := 1.15 / 2 ^ 96) (c := 1.2 / 2 ^ 96) (e := 1.25 / 2 ^ 96) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u := term_at hc hs le_rfl
  have v := term_at hc hs (ε := 1 / 2 ^ 90) (by norm_num)
  have w := term_at hc hs (ε := 1 / 2 ^ 127) (by norm_num)
  exact ⟨fun _ e => ⟨term_at hc hs e, term_few hc hs e⟩,
    figure_le (a := 1 / 2 ^ 47) (r := 1.07 / 2 ^ 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero (shift u (by norm_num)) (by norm_num),
    figure_le (a := 1 / 2 ^ 47) (r := 1.447 / 2 ^ 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) deep (shift v (by norm_num)) (by norm_num),
    figure_le (a := 1 / 2 ^ 47) (r := 1.107 / 2 ^ 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) deep (by norm_num) (by norm_num),
    figure_le (a := 0) (r := 1.02 / 2 ^ 34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) flat (shift w (by norm_num)) (by norm_num)⟩
theorem limits : Limits := fun G k hm hH => by
  have s : 0 ≤ spread k.K := ENNReal.toReal_nonneg
  unfold kemTerm; rw [hm, hH]; push_cast
  exact ⟨fun h => by linarith, by linarith, by linarith⟩
end MoulinMajority.WithoutKeyFile.StandardKem
