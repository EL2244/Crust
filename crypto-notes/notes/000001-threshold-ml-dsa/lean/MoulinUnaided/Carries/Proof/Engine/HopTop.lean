import Moulin.Proof.Engine.HopTop
import MoulinUnaided.Carries.Proof.Engine.HopAgree
import MoulinUnaided.Carries.Proof.Engine.HopJoin
open Common Common.Coin Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {ρ : Rules G} (𝒜 : Adv F α) {U : Upper F}
  {event : α → U.σ → Prop} (i : ℕ) (back : Bool)

theorem chance_ckC (A b) : distM H (toCkC ρ 𝒜 U event i back A b) true =
    mean strLaw fun s => valC H ρ 𝒜 U event i back (ckStr s A) (Scene.coveredC (ckOn b)) := by
  rw [toCkC, chance_bind, law_string]; rfl
theorem chance_rkC (j A b) : distM H (toRkC ρ 𝒜 U event i back j A b) true = mean strLaw fun s =>
    mean (distM H (samples (rkStr j s A))) fun y =>
      valC H ρ 𝒜 U event i back (rkStr j s A) (only j (Scene.formedC (rkOn j b y))) := by
  rw [show toRkC ρ 𝒜 U event i back j A b = (do
    let s ← crs
    let y ← samples (rkStr j s A)
    solveC ρ 𝒜 U event i back (rkStr j s A) (only j (Scene.formedC (rkOn j b y)))) from rfl, chance_bind, law_string]
  refine mean_ext _ fun s => ?_
  rw [chance_bind, ← lawM_eq]; rfl
theorem chance_ukC (A b) : distM H (toUkC ρ 𝒜 U event i back A b) true = mean strLaw fun s => ukMean fun sk e0 nz u =>
    valC H ρ 𝒜 U event i back (ukStr s A) fun D h => D.formedC (blank h u (ukOn (ukStr s A) b sk e0 nz)) h := by
  rw [show toUkC ρ 𝒜 U event i back A b = (do
    let s ← crs
    let sk ← elt 1 (Coin.call (Ask.gauss 3.2 0)); let e0 ← family fun _ => elt 1 (Coin.call (Ask.gauss 3.2 0))
    let nz ← family fun _ => elt 1 (Coin.call (Ask.gauss 3.2 0)); let u ← flat
    solveC ρ 𝒜 U event i back (ukStr s A) fun D h => D.formedC (blank h u (ukOn (ukStr s A) b sk e0 nz)) h) from rfl]
  simp only [chance_bind, law_string, law_family, law_bell, law_flat, ukMean, valC]
theorem chance_skC (A b) : distM H (toSkC ρ 𝒜 U event i back A b) true = mean strLaw fun s => mean flatLaw fun u =>
    valC H ρ 𝒜 U event i back (skStr s A) fun D h => D.formedC (blank h u (skOn b u)) h := by
  rw [show toSkC ρ 𝒜 U event i back A b = (do
    let s ← crs
    let u ← flat
    solveC ρ 𝒜 U event i back (skStr s A) fun D h => D.formedC (blank h u (skOn b u)) h) from rfl]
  simp only [chance_bind, law_string, law_flat, valC]
theorem ViewC.formed {s : Crs G} {j : Party G} {V : Code G → ℝ≥0∞} (h : ViewC s j V) (y : Party G → Field G → O) :
    V (fun D h => D.formedC (y h) h) = V (Scene.formedC (y j)) := h.seat _ _ fun _ => rfl

variable (hI : IsolatesC) (hS : Setting H ρ U event)
include hI hS
theorem hop_ckC : lwe H 1 Q 1 3 (toCkC ρ 𝒜 U event i back) =
    |wonC H ρ 𝒜 U event i back coveredRealC - wonC H ρ 𝒜 U event i back coveredFlatC| := by
  rw [lwe_eq, won_eqC, won_eqC,
    ← branchC 𝒜 i back hI hS _ ckStr mean_ckStr (fun _ A => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun k =>
      (Subgaussian.pi fun _ : Fin 3 => bell 1).bind fun e => .pure (Scene.coveredC (ckOn fun i => pos Q (∑ j, A i j * k j + e i))))
      coveredRealC fun s A j _ V hV => ?_,
    ← branchC 𝒜 i back hI hS _ ckStr mean_ckStr (fun _ _ => (Subgaussian.pi fun _ : Fin 3 => even 1 Q).bind fun b =>
      .pure (Scene.coveredC (ckOn b))) coveredFlatC fun s A j _ V hV => ?_]
  · simp only [chance_ckC, Base.mean_bind, Base.mean_pure, Base.mean_comm _ strLaw]
  · simp only [Base.mean_bind, Base.mean_pure]
    exact (ck_flat (fair_coveredC V)).trans hV.flat.symm
  · simp only [Base.mean_bind, Base.mean_pure]
    refine (ck_real (fair_coveredC V) A ?_ ?_ ?_).trans hV.real.symm <;> simp only [ckStr]
theorem hop_rkC (j : Party G) : lwe H 16 Q0 6 38 (toRkC ρ 𝒜 U event i back j) =
    |wonC H ρ 𝒜 U event i back (only j (stagedC 0)) - wonC H ρ 𝒜 U event i back (only j (stagedC 1))| := by
  rw [lwe_eq, won_eqC, won_eqC,
    ← branchC 𝒜 i back hI hS _ (rkStr j) (mean_rkStr · j) (fun s A => (Subgaussian.pi fun _ : Fin 6 => bell 16).bind fun k =>
      (Subgaussian.pi fun _ : Fin 38 => bell 16).bind fun e => (distM H (samples (rkStr j s A))).bind fun y =>
        .pure (only j (Scene.formedC (rkOn j (fun i => pos Q0 (∑ c, A i c * k c + e i)) y))))
      (only j (stagedC 0)) fun s A h _ V hV => ?_,
    ← branchC 𝒜 i back hI hS _ (rkStr j) (mean_rkStr · j) (fun s A => (Subgaussian.pi fun _ : Fin 38 => even 16 Q0).bind fun b =>
      (distM H (samples (rkStr j s A))).bind fun y => .pure (only j (Scene.formedC (rkOn j b y))))
      (only j (stagedC 1)) fun s A h _ V hV => ?_]
  · simp only [chance_rkC, Base.mean_bind, Base.mean_pure, Base.mean_comm _ strLaw]
  · obtain rfl | hj := eq_or_ne h j
    · simp only [Base.mean_bind, Base.mean_pure, hV.only_self]
      exact (rk_flat (fair_formedC V) H h _).trans (hV.staged 1).symm
    · simp only [Base.mean_bind, Base.mean_pure, hV.only_ne hj, Base.mean_const]
  · obtain rfl | hj := eq_or_ne h j
    · simp only [Base.mean_bind, Base.mean_pure, hV.only_self]
      exact (rk_real (s := rkStr h s A) (fair_formedC V) H h A rfl (update_self ..)).trans (hV.staged 0).symm
    · simp only [Base.mean_bind, Base.mean_pure, hV.only_ne hj, Base.mean_const]
theorem hop_ukC : lwe H 1 Q 1 1 (toUkC ρ 𝒜 U event i back) =
    |wonC H ρ 𝒜 U event i back (stagedC 1) - wonC H ρ 𝒜 U event i back (stagedC 2)| := by
  let X (s : Crs G) (b : Fin 1 → O) : PMF (Code G) := (bell 1).bind fun sk => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun e0 =>
    (Subgaussian.pi fun _ : Fin 176 => bell 1).bind fun nz => flatLaw.bind fun u =>
      .pure fun D h => D.formedC (blank h u (ukOn s b sk e0 nz)) h
  rw [lwe_eq, won_eqC, won_eqC,
    ← branchC 𝒜 i back hI hS _ ukStr mean_ukStr (fun s A => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun k =>
      (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun e => X (ukStr s A) fun i => pos Q (∑ c, A i c * k c + e i))
      (stagedC 1) fun s A j _ V hV => ?_,
    ← branchC 𝒜 i back hI hS _ ukStr mean_ukStr (fun s A => (Subgaussian.pi fun _ : Fin 1 => even 1 Q).bind (X (ukStr s A)))
      (stagedC 2) fun s A j _ V hV => ?_]
  · simp only [X, chance_ukC, ukMean, Base.mean_bind, Base.mean_pure, Base.mean_comm _ strLaw]
  · simp only [X, Base.mean_bind, Base.mean_pure, hV.formed]
    exact (uk_flat (fair_formedC V) j _).trans (hV.staged 2).symm
  · simp only [X, Base.mean_bind, Base.mean_pure, hV.formed]
    exact (uk_real (fair_formedC V) j A (by simp only [ukStr])).trans (hV.staged 1).symm
theorem hop_skC : lwe H 1 Q 1 177 (toSkC ρ 𝒜 U event i back) =
    |wonC H ρ 𝒜 U event i back (stagedC 2) - wonC H ρ 𝒜 U event i back (stagedC 3)| := by
  let X (b : Fin 177 → O) : PMF (Code G) := flatLaw.bind fun u => .pure fun D h => D.formedC (blank h u (skOn b u)) h
  rw [lwe_eq, won_eqC, won_eqC,
    ← branchC 𝒜 i back hI hS _ skStr mean_skStr (fun s A => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun k =>
      (Subgaussian.pi fun _ : Fin 177 => bell 1).bind fun e => X fun i => pos Q (∑ c, A i c * k c + e i))
      (stagedC 2) fun s A j _ V hV => ?_,
    ← branchC 𝒜 i back hI hS _ skStr mean_skStr (fun _ _ => (Subgaussian.pi fun _ : Fin 177 => even 1 Q).bind X)
      (stagedC 3) fun s A j _ V hV => ?_]
  · simp only [X, chance_skC, Base.mean_bind, Base.mean_pure, Base.mean_comm _ strLaw]
  · simp only [X, Base.mean_bind, Base.mean_pure, hV.formed]
    exact (sk_flat (fair_formedC V) j _).trans (hV.staged 3).symm
  · simp only [X, Base.mean_bind, Base.mean_pure, hV.formed]
    refine (sk_real (fair_formedC V) j A ?_ ?_).trans (hV.staged 2).symm <;> simp only [skStr]
omit hS in
theorem hopsC : HopsC := fun G F α H ρ 𝒜 U event hS i back => by
  refine ⟨(hop_ckC 𝒜 i back hI hS).ge, ?_, (hop_ukC 𝒜 i back hI hS).ge, (hop_skC 𝒜 i back hI hS).ge⟩
  simp only [hop_rkC 𝒜 i back hI hS]
  rw [won_splitC 𝒜 i back hI hS (stagedC 0), won_splitC 𝒜 i back hI hS (stagedC 1), ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _
end Moulin.Engine.Hop
