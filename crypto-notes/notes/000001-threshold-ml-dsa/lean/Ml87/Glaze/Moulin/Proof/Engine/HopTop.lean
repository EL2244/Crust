import Ml87.Glaze.Moulin.Proof.Engine.HopCk
import Ml87.Glaze.Moulin.Proof.Engine.HopJoin
import Ml87.Glaze.Moulin.Proof.Engine.HopKeys
-- A copy of `Moulin.Proof.Engine.HopTop`, cut to what is used here, with no constant changed.
open Common Common.Coin Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {ρ : Rules G} (𝒜 : Adv F α) {U : Upper F}
  {event : α → U.σ → Prop} (i : ℕ) (back : Bool)

theorem chance_ck (A b) : distM H (toCk ρ 𝒜 U event i back A b) true =
    mean strLaw fun s => val H ρ 𝒜 U event i back (ckStr s A) (Scene.covered (ckOn b)) := by
  rw [toCk, chance_bind, law_string]; rfl
theorem chance_rk (j A b) : distM H (toRk ρ 𝒜 U event i back j A b) true = mean strLaw fun s =>
    mean (distM H (samples (rkStr j s A))) fun y =>
      val H ρ 𝒜 U event i back (rkStr j s A) (only j (Scene.formed (rkOn j b y))) := by
  rw [show toRk ρ 𝒜 U event i back j A b = (do
    let s ← crs
    let y ← samples (rkStr j s A)
    solve ρ 𝒜 U event i back (rkStr j s A) (only j (Scene.formed (rkOn j b y)))) from rfl, chance_bind, law_string]
  refine mean_ext _ fun s => ?_
  rw [chance_bind, ← lawM_eq]; rfl
theorem chance_uk (A b) : distM H (toUk ρ 𝒜 U event i back A b) true = mean strLaw fun s => ukMean fun sk e0 nz u =>
    val H ρ 𝒜 U event i back (ukStr s A) fun D h => D.formed (blank h u (ukOn (ukStr s A) b sk e0 nz)) h := by
  rw [show toUk ρ 𝒜 U event i back A b = (do
    let s ← crs
    let sk ← elt 1 (Coin.call (Ask.gauss 3.2 0)); let e0 ← family fun _ => elt 1 (Coin.call (Ask.gauss 3.2 0))
    let nz ← family fun _ => elt 1 (Coin.call (Ask.gauss 3.2 0)); let u ← flat
    solve ρ 𝒜 U event i back (ukStr s A) fun D h => D.formed (blank h u (ukOn (ukStr s A) b sk e0 nz)) h) from rfl]
  simp only [chance_bind, law_string, law_family, law_bell, law_flat, ukMean, val]
theorem chance_sk (A b) : distM H (toSk ρ 𝒜 U event i back A b) true = mean strLaw fun s => mean flatLaw fun u =>
    val H ρ 𝒜 U event i back (skStr s A) fun D h => D.formed (blank h u (skOn b u)) h := by
  rw [show toSk ρ 𝒜 U event i back A b = (do
    let s ← crs
    let u ← flat
    solve ρ 𝒜 U event i back (skStr s A) fun D h => D.formed (blank h u (skOn b u)) h) from rfl]
  simp only [chance_bind, law_string, law_flat, val]
theorem View.formed {s : Crs G} {j : Party G} {V : Code G → ℝ≥0∞} (h : View s j V) (y : Party G → Field G → O) :
    V (fun D h => D.formed (y h) h) = V (Scene.formed (y j)) := h.seat _ _ fun _ => rfl

variable (hI : Isolates) (hS : Setting H ρ U event)
include hI hS
theorem hop_ck : lwe H 1 Q 1 3 (toCk ρ 𝒜 U event i back) =
    |won H ρ 𝒜 U event i back coveredReal - won H ρ 𝒜 U event i back coveredFlat| := by
  rw [lwe_eq, won_eq, won_eq,
    ← branch 𝒜 i back hI hS _ ckStr mean_ckStr (fun _ A => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun k =>
      (Subgaussian.pi fun _ : Fin 3 => bell 1).bind fun e => .pure (Scene.covered (ckOn fun i => pos Q (∑ j, A i j * k j + e i))))
      coveredReal fun s A j _ V hV => ?_,
    ← branch 𝒜 i back hI hS _ ckStr mean_ckStr (fun _ _ => (Subgaussian.pi fun _ : Fin 3 => even 1 Q).bind fun b =>
      .pure (Scene.covered (ckOn b))) coveredFlat fun s A j _ V hV => ?_]
  · simp only [chance_ck, Base.mean_bind, Base.mean_pure, Base.mean_comm _ strLaw]
  · simp only [Base.mean_bind, Base.mean_pure]
    exact (ck_flat (fair_covered V)).trans hV.flat.symm
  · simp only [Base.mean_bind, Base.mean_pure]
    refine (ck_real (fair_covered V) A ?_ ?_ ?_).trans hV.real.symm <;> simp only [ckStr]
theorem hop_rk (j : Party G) : lwe H 16 Q0 6 38 (toRk ρ 𝒜 U event i back j) =
    |won H ρ 𝒜 U event i back (only j (staged 0)) - won H ρ 𝒜 U event i back (only j (staged 1))| := by
  rw [lwe_eq, won_eq, won_eq,
    ← branch 𝒜 i back hI hS _ (rkStr j) (mean_rkStr · j) (fun s A => (Subgaussian.pi fun _ : Fin 6 => bell 16).bind fun k =>
      (Subgaussian.pi fun _ : Fin 38 => bell 16).bind fun e => (distM H (samples (rkStr j s A))).bind fun y =>
        .pure (only j (Scene.formed (rkOn j (fun i => pos Q0 (∑ c, A i c * k c + e i)) y))))
      (only j (staged 0)) fun s A h _ V hV => ?_,
    ← branch 𝒜 i back hI hS _ (rkStr j) (mean_rkStr · j) (fun s A => (Subgaussian.pi fun _ : Fin 38 => even 16 Q0).bind fun b =>
      (distM H (samples (rkStr j s A))).bind fun y => .pure (only j (Scene.formed (rkOn j b y))))
      (only j (staged 1)) fun s A h _ V hV => ?_]
  · simp only [chance_rk, Base.mean_bind, Base.mean_pure, Base.mean_comm _ strLaw]
  · obtain rfl | hj := eq_or_ne h j
    · simp only [Base.mean_bind, Base.mean_pure, hV.only_self]
      exact (rk_flat (fair_formed V) H h _).trans (hV.staged 1).symm
    · simp only [Base.mean_bind, Base.mean_pure, hV.only_ne hj, Base.mean_const]
  · obtain rfl | hj := eq_or_ne h j
    · simp only [Base.mean_bind, Base.mean_pure, hV.only_self]
      exact (rk_real (s := rkStr h s A) (fair_formed V) H h A rfl (update_self ..)).trans (hV.staged 0).symm
    · simp only [Base.mean_bind, Base.mean_pure, hV.only_ne hj, Base.mean_const]
theorem hop_uk : lwe H 1 Q 1 1 (toUk ρ 𝒜 U event i back) =
    |won H ρ 𝒜 U event i back (staged 1) - won H ρ 𝒜 U event i back (staged 2)| := by
  let X (s : Crs G) (b : Fin 1 → O) : PMF (Code G) := (bell 1).bind fun sk => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun e0 =>
    (Subgaussian.pi fun _ : Fin 176 => bell 1).bind fun nz => flatLaw.bind fun u =>
      .pure fun D h => D.formed (blank h u (ukOn s b sk e0 nz)) h
  rw [lwe_eq, won_eq, won_eq,
    ← branch 𝒜 i back hI hS _ ukStr mean_ukStr (fun s A => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun k =>
      (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun e => X (ukStr s A) fun i => pos Q (∑ c, A i c * k c + e i))
      (staged 1) fun s A j _ V hV => ?_,
    ← branch 𝒜 i back hI hS _ ukStr mean_ukStr (fun s A => (Subgaussian.pi fun _ : Fin 1 => even 1 Q).bind (X (ukStr s A)))
      (staged 2) fun s A j _ V hV => ?_]
  · simp only [X, chance_uk, ukMean, Base.mean_bind, Base.mean_pure, Base.mean_comm _ strLaw]
  · simp only [X, Base.mean_bind, Base.mean_pure, hV.formed]
    exact (uk_flat (fair_formed V) j _).trans (hV.staged 2).symm
  · simp only [X, Base.mean_bind, Base.mean_pure, hV.formed]
    exact (uk_real (fair_formed V) j A (by simp only [ukStr])).trans (hV.staged 1).symm
theorem hop_sk : lwe H 1 Q 1 177 (toSk ρ 𝒜 U event i back) =
    |won H ρ 𝒜 U event i back (staged 2) - won H ρ 𝒜 U event i back (staged 3)| := by
  let X (b : Fin 177 → O) : PMF (Code G) := flatLaw.bind fun u => .pure fun D h => D.formed (blank h u (skOn b u)) h
  rw [lwe_eq, won_eq, won_eq,
    ← branch 𝒜 i back hI hS _ skStr mean_skStr (fun s A => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun k =>
      (Subgaussian.pi fun _ : Fin 177 => bell 1).bind fun e => X fun i => pos Q (∑ c, A i c * k c + e i))
      (staged 2) fun s A j _ V hV => ?_,
    ← branch 𝒜 i back hI hS _ skStr mean_skStr (fun _ _ => (Subgaussian.pi fun _ : Fin 177 => even 1 Q).bind X)
      (staged 3) fun s A j _ V hV => ?_]
  · simp only [X, chance_sk, Base.mean_bind, Base.mean_pure, Base.mean_comm _ strLaw]
  · simp only [X, Base.mean_bind, Base.mean_pure, hV.formed]
    exact (sk_flat (fair_formed V) j _).trans (hV.staged 3).symm
  · simp only [X, Base.mean_bind, Base.mean_pure, hV.formed]
    refine (sk_real (fair_formed V) j A ?_ ?_).trans (hV.staged 2).symm <;> simp only [skStr]
omit hS in
theorem hops : Hops := fun G F α H ρ 𝒜 U event hS i back => by
  refine ⟨(hop_ck 𝒜 i back hI hS).ge, ?_, (hop_uk 𝒜 i back hI hS).ge, (hop_sk 𝒜 i back hI hS).ge⟩
  simp only [hop_rk 𝒜 i back hI hS]
  rw [won_split 𝒜 i back hI hS (staged 0), won_split 𝒜 i back hI hS (staged 1), ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _
end Moulin.Engine.Hop
