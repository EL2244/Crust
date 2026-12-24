import Graupel.Flat.Proof.Ending.Parts
/-! # Flat Graupel: the keys on which the last step runs -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps eSmooth eApart)
open Graupel.Proof.Sign.SetAt (Good good_few chance_avg)
open Graupel.Proof.Hops.Core (avg_bind' avg_add)
open scoped ENNReal

section
variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
theorem avg_fst (f : A → ℝ≥0∞) : avg (unif (A × B)) (fun x => f x.1) = avg (unif A) f := by
  rw [← PMF.bind_pure (unif (A × B)), Reprogram.unif_prod]; simp only [avg_bind', avg_pure, avg_const]
theorem avg_snd (f : B → ℝ≥0∞) : avg (unif (A × B)) (fun x => f x.2) = avg (unif B) f := by
  rw [← PMF.bind_pure (unif (A × B)), Reprogram.unif_prod]; simp only [avg_bind', avg_pure, avg_const]
end
theorem keys : Keys := fun parts C law bits => by
  have a := good_few
  have b : chance (unif WMatrix) (¬ Parting ·) ≤ _ := parts
  rw [chance_avg] at a b
  let f (A : Mat) : ℝ≥0∞ := if Good A then 0 else 1
  let f' (W : WMatrix) : ℝ≥0∞ := if Parting W then 0 else 1
  have a' : avg (unif (Key × Mat × WMatrix × ZMatrix)) (fun x => f x.2.1) ≤ .ofReal (eSmooth + eApart) :=
    ((avg_snd fun x : Mat × WMatrix × ZMatrix => f x.1).trans (avg_fst f)).trans_le
      ((avg_le_avg fun A _ => by by_cases g : Good A <;> simp [f, g]).trans a)
  have b' : avg (unif (Key × Mat × WMatrix × ZMatrix)) (fun x => f' x.2.2.1) ≤ .ofReal (1 / 2 ^ 4000) :=
    ((avg_snd fun x : Mat × WMatrix × ZMatrix => f' x.2.1).trans
      ((avg_snd fun x : WMatrix × ZMatrix => f' x.1).trans (avg_fst f'))).trans_le
      ((avg_le_avg fun A _ => by by_cases g : Parting A <;> simp [f', g]).trans b)
  calc _ ≤ avg (unif (Key × Mat × WMatrix × ZMatrix)) fun x => f x.2.1 + f' x.2.2.1 + ENNReal.ofReal (1 / 2 ^ 200) := by
        rw [plainsOn, avg_bind']
        refine avg_le_avg fun x _ => (avg_bind' ..).trans_le ((avg_le_avg fun s _ =>
          (Proof.Hops.Core.avg_map ..).trans_le ?_).trans (avg_const ..).le)
        by_cases g : Good x.2.1 ∧ Parting x.2.2.1
        · rw [bits]
          refine le_add_left (le_trans (avg_le_avg fun r _ => ?_) LastMessage.End.normal_far)
          by_cases h : ∀ i, |r i| ≤ 64
          · rw [if_pos ⟨g.1, g.2, h⟩]; exact zero_le
          · rw [if_neg h]; split_ifs; exacts [zero_le, le_rfl]
        · refine le_add_right ((avg_le_avg (F' := fun _ => 1) fun r _ => ?_).trans ((avg_const ..).trans_le ?_))
          · split_ifs; exacts [zero_le, le_rfl]
          · rcases not_and_or.1 g with g | g
            exacts [le_add_right (if_neg g).ge, le_add_left (if_neg g).ge]
    _ ≤ .ofReal (eSmooth + eApart) + .ofReal (1 / 2 ^ 4000) + .ofReal (1 / 2 ^ 200) := by
        rw [avg_add, avg_add, avg_const]; exact add_le_add (add_le_add a' b') le_rfl
    _ ≤ _ := by
        have less {m n : ℕ} (h : m ≤ n) : (1 / 2 ^ n : ℝ) ≤ 1 / 2 ^ m :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)
        have e : eApart ≤ 1 / 2 ^ 200 := less (m := 200) (n := 4400) (by decide)
        have e' := less (m := 200) (n := 4000) (by decide)
        have p : (0 : ℝ) ≤ 1 / 2 ^ 4000 := one_div_nonneg.2 (pow_nonneg zero_le_two _)
        have p' : 0 ≤ eSmooth + eApart := by unfold eSmooth eApart; positivity
        rw [← ENNReal.ofReal_add p' p, ← ENNReal.ofReal_add (add_nonneg p' p) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold eSmooth; generalize eApart = x at e; generalize (1 / 2 ^ 4000 : ℝ) = y at e'; norm_num at e e' ⊢; linarith
end Graupel.Flat.Signer.End
