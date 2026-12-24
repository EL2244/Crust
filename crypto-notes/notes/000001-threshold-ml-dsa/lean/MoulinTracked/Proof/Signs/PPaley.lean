import MoulinTracked.Proof.Paley.Conf
import MoulinTracked.Proof.Signs.LinesP
import Moulin.Model.Window.Defs
open MoulinTracked.Proof.Paley

open scoped BigOperators Classical
open Finset Matrix

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Chaos.OG

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs

noncomputable def paleyIx (q H : ℕ) [NeZero q] (h : H = q + 1) : Fin H ≃ Option (ZMod q) :=
  (finCongr h).trans ((finSuccEquiv q).trans (Equiv.optionCongr (ZMod.finEquiv q).toEquiv))

noncomputable def paleyU (q H : ℕ) [Fact q.Prime] (h : H = q + 1) : Matrix (Fin H) (Fin H) ℝ :=
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  (confMix 1 (paley (ZMod q))).submatrix (paleyIx q H h) (paleyIx q H h)

theorem paleyU_flat (q H : ℕ) [Fact q.Prime] (h : H = q + 1) (h4 : q % 4 = 3) : Flat (paleyU q H h) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hC := paley_isConference (F := ZMod q) (by rw [ZMod.card]; exact h4)
  have hc : Fintype.card (Option (ZMod q)) = q + 1 := by simp [ZMod.card]
  have hN : 2 ≤ Fintype.card (Option (ZMod q)) := by rw [hc]; omega
  refine ⟨?_, fun a i => ?_⟩
  · have ho : (confMix 1 (paley (ZMod q)))ᵀ * confMix 1 (paley (ZMod q)) = 1 :=
      confMix_orth hN hC 1
    unfold paleyU
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, ho, Matrix.submatrix_one_equiv]
  · unfold paleyU
    rw [Matrix.submatrix_apply, confMix_sq hN hC, hc, Fintype.card_fin]
    have e : (H : ℝ) = q + 1 := by exact_mod_cast h
    rw [e]; push_cast; ring

instance : Fact (Nat.Prime 670399) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 640847) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 168991) := ⟨by norm_num⟩

noncomputable def UBIG : Matrix (Fin BIG.H) (Fin BIG.H) ℝ := paleyU 670399 BIG.H rfl

theorem UBIG_flat : Flat UBIG := paleyU_flat _ _ _ (by norm_num)

end MoulinTracked.Proof.Chaos.OG
