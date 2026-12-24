import Graupel.Witness.IdealKeygen.CountsSpec
import Graupel.Witness.IdealKeygen.Premise
open Graupel.Proof Graupel.Rejection
/-! # Graupel after the ideal key generation: an evaluator that passes every block and does not read the seed -/
noncomputable section
namespace Graupel.IdealKeygen.Control
open Classical Finset Common
open Graupel.Tamper.Premise (size_iff quiet_iff seed_iff)
set_option maxRecDepth 100000
attribute [local irreducible] rowsUnderSk rowsUnderOk
theorem everyBlind : EveryBlind := by
  let E' : Evaluator := { Luck.Every.searching with eval t := Luck.Every.searching.eval (seeded 0 t) }
  refine ⟨E', fun _ => trivial, fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, le_trans (MeasureTheory.measure_mono ?_) Luck.Every.rare⟩
  rintro κ ⟨b, Γ, w, near, ⟨main, seeds, side, ⟨v, short, key⟩, zeros, -⟩, bad⟩ ⟨dealt, binds⟩
  obtain ⟨v', short', zero⟩ := zeros 0
  have one {v : Coefficients} (h : ∑ k, v k ^ 2 ≤ 42200 ^ 2) (k) : |v k| ≤ 42200 :=
    abs_le.2 (abs_le_of_sq_le_sq' ((single_le_sum (fun _ _ => sq_nonneg _) (mem_univ k)).trans h) (by norm_num))
  have back {R : Type} [CommRing R] (b a m : R) : b = -a + (b + a - m) + m := by ring
  have r : Luck.Every.searching.Right { κ with table := seeded 0 (fill b κ.table), Γ, sk := (κ.sk.1, w) } := by
    refine Luck.Every.searching_right (Luck.Every.secretsOf_eq ⟨dealt.key, fun k => Luck.Every.gamma_near dealt.key k ?_, dealt.sk,
      fun b a k => (Luck.Every.coef_le (B := 2665796) ((size_iff (by norm_num) _).1 (seeds b)) a k).trans (by norm_num), dealt.ok, dealt.image,
      ⟨_, (quiet_iff ..).1 main, back ..⟩, _, (quiet_iff ..).1 side, ⟨v, one short, key⟩, ⟨v', one short', zero⟩, back ..⟩ binds)
    exact abs_le.2 (abs_le_of_sq_le_sq' ((single_le_sum (f := fun k => ((Γ k : ℝ) - gammaCentre κ.s k) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ k)).trans near) (by norm_num))
  exact bad ⟨r.1, r.2, r.3⟩
end Graupel.IdealKeygen.Control
