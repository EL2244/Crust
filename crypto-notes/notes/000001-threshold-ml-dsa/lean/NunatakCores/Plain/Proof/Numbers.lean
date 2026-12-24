import NunatakCores.Plain.Statement.Online
import NunatakCores.Plain.Proof.Local.Pass
import Common.Ladder.Main
/-! # The shown dither, the bound in numbers, and the key's own instance -/
noncomputable section
namespace NunatakCores.Plain
open Finset Common

theorem ditherShown : DitherShown := fun p w κ s x o ok hs => by
  intro ψ' t i
  have e := congrFun (congrArg Prod.fst (Near.view_eq (κ := κ) (x := x) ok (Gyre.Online.bounds o hs (image 0 s))
    fun i => by simpa only [Int.cast_natCast] using t i)) i
  simp only [Scene.view, Near.claimed] at e
  rw [e]; ring
theorem ownInstance (h : Widens) : OwnInstance := fun w n n' W D a b => by rw [h w n n' a b]; exact Ladder.Main.convolution.2 _ _ _ D
set_option exponentiation.threshold 300 in
theorem inNumbers (h : Unforgeable) : InNumbers := by
  intro p w H expandA Q L A ε δ W B ok hL hQ hδ small
  refine (h p w H expandA Q L A ok hL).trans ?_
  have sum : ∑ k ∈ range Q, (W.mlwe w.mask (detach w H expandA Q A false k) - W.mlwe w.mask (detach w H expandA Q A true k) +
      W.mlwe w.mask ((prep p w).test H expandA L B k)) ≤ ∑ _k ∈ range Q, 3 * ε := sum_le_sum fun k hk => by
    obtain ⟨a, b⟩ := small k (mem_range.1 hk)
    linarith [(abs_le.1 (a false)).2, (abs_le.1 (a true)).1]
  rw [sum_const, card_range, nsmul_eq_mul] at sum
  have q : (Q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ
  have e2 : (Q : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 235 := by
    calc (Q : ℝ) / 2 ^ 299 ≤ 2 ^ 64 / 2 ^ 299 := by gcongr
      _ = _ := by norm_num
  have e3 := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) Q)
  simp only [bound]
  linarith
end NunatakCores.Plain
