import Ml87.Glaze.Moulin.Proof.Engine.HopTop
import Ml87.Glaze.MoulinUnaided.Proof.Shared.HopJoin
-- A copy of `MoulinUnaided.Proof.Shared.HopTop`, cut to what is used here, with no constant changed.
open _root_.Common Common.Subgaussian Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Hop
open Classical Finset Function Moulin.Engine.Hop
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {ν : Naming G} {H : Bytes → Out} {ρ : Rules G} (𝒜 : Adv F ν α) {U : Upper F}
  {event : α → U.σ → Prop} (i : ℕ) (back : Bool)

theorem chanceOn_ck (A b) : distM H (solver ν ρ 𝒜 U event i back (forCk ν) (A, b)) true =
    mean strLaw fun s => valOn ν H ρ 𝒜 U event i back (ckStr s A) (Scene.covered (ckOn b)) := by
  rw [chance_solver, show forCk ν (A, b) = (do
    let s ← crs
    pure (ckStr s A, Scene.covered (ckOn b))) from rfl]
  simp only [lawOf_bind, lawOf_pure, Moulin.Base.mean_bind, Moulin.Base.mean_pure, law_string]
theorem chanceOn_rk (n A b) : distM H (solver ν ρ 𝒜 U event i back (forRk ν n) (A, b)) true = mean strLaw fun s =>
    mean (distM H (samples (ν.bare (rkStr n s A)))) fun y =>
      valOn ν H ρ 𝒜 U event i back (rkStr n s A) (named ν n fun D h => D.formed (rkOn h b y) h) := by
  rw [chance_solver, show forRk ν n (A, b) = (do
    let s ← crs
    let y ← samples (ν.bare (rkStr n s A))
    pure (rkStr n s A, named ν n fun D h => D.formed (rkOn h b y) h)) from rfl]
  simp only [lawOf_bind, lawOf_pure, Moulin.Base.mean_bind, Moulin.Base.mean_pure, law_string, lawM_eq]
theorem chanceOn_uk (A b) : distM H (solver ν ρ 𝒜 U event i back (forUk ν) (A, b)) true =
    mean strLaw fun s => ukMean fun sk e0 nz u => valOn ν H ρ 𝒜 U event i back (ukStr s A)
      fun D h => D.formed (blank h u (ukOn (ν.bare (ukStr s A)) b sk e0 nz)) h := by
  rw [chance_solver]
  simp only [forUk, lawOf_bind, lawOf_pure, Moulin.Base.mean_bind, Moulin.Base.mean_pure, law_string, law_family, law_bell, law_flat, ukMean]
  refine mean_ext _ fun s => mean_ext _ fun sk => mean_ext _ fun e0 => mean_ext _ fun nz => mean_ext _ fun u => ?_
  refine congrArg (fun y : Moulin.Engine.Field G → O => valOn ν H ρ 𝒜 U event i back (ukStr s A) fun D h => D.formed (blank h u y) h)
    (funext fun f => ?_)
  cases f <;> simp only [ukOn, ukStr, Naming.bare]
theorem chanceOn_sk (A b) : distM H (solver ν ρ 𝒜 U event i back (forSk ν) (A, b)) true =
    mean strLaw fun s => mean flatLaw fun u =>
      valOn ν H ρ 𝒜 U event i back (skStr s A) fun D h => D.formed (blank h u (skOn b u)) h := by
  rw [chance_solver, show forSk ν (A, b) = (do
    let s ← crs
    let u ← flat
    pure (skStr s A, fun D h => D.formed (blank h u (skOn b u)) h)) from rfl]
  simp only [lawOf_bind, lawOf_pure, Moulin.Base.mean_bind, Moulin.Base.mean_pure, law_string, law_flat]
theorem samples_bare (s : Crs ν.N) (t : Moulin.Engine.Task G) : samples (ν.bare s) = samples (ν.str s t) := rfl
theorem ukOn_bare (s : Crs ν.N) (t : Moulin.Engine.Task G) : ukOn (ν.bare s) = ukOn (ν.str s t) := rfl

section
variable (hν : ν.Ok) (hA : Alone ν H ρ 𝒜 U event i back)
include hν hA
theorem hopOn_ck : lwe H 1 Q 1 3 (fun A b => solver ν ρ 𝒜 U event i back (forCk ν) (A, b)) =
    |won ν H ρ 𝒜 U event i back coveredReal - won ν H ρ 𝒜 U event i back coveredFlat| := by
  rw [lwe_eq, wonOn_eq, wonOn_eq,
    ← branchOn 𝒜 i back hν hA _ ckStr mean_ckStr (fun _ A => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun k =>
      (Subgaussian.pi fun _ : Fin 3 => bell 1).bind fun e => .pure (Scene.covered (ckOn fun i => pos Q (∑ j, A i j * k j + e i))))
      coveredReal fun s A t j V hV => ?_,
    ← branchOn 𝒜 i back hν hA _ ckStr mean_ckStr (fun _ _ => (Subgaussian.pi fun _ : Fin 3 => even 1 Q).bind fun b =>
      .pure (Scene.covered (ckOn b))) coveredFlat fun s A t j V hV => ?_]
  · simp only [chanceOn_ck, Moulin.Base.mean_bind, Moulin.Base.mean_pure, Moulin.Base.mean_comm _ strLaw]
  · simp only [Moulin.Base.mean_bind, Moulin.Base.mean_pure]
    exact (ck_flat (fair_covered V)).trans hV.view.flat.symm
  · simp only [Moulin.Base.mean_bind, Moulin.Base.mean_pure]
    refine (ck_real (fair_covered V) A ?_ ?_ ?_).trans hV.view.real.symm <;> simp only [ckStr, Naming.str]
theorem hopOn_rk (n : Party ν.N) : lwe H 16 Q0 6 38 (fun A b => solver ν ρ 𝒜 U event i back (forRk ν n) (A, b)) =
    |won ν H ρ 𝒜 U event i back (named ν n (staged 0)) - won ν H ρ 𝒜 U event i back (named ν n (staged 1))| := by
  rw [lwe_eq, wonOn_eq, wonOn_eq,
    ← branchOn 𝒜 i back hν hA _ (rkStr n) (mean_rkStr · n) (fun s A => (Subgaussian.pi fun _ : Fin 6 => bell 16).bind fun k =>
      (Subgaussian.pi fun _ : Fin 38 => bell 16).bind fun e => (distM H (samples (ν.bare (rkStr n s A)))).bind fun y =>
        .pure (named ν n fun D h => D.formed (rkOn h (fun i => pos Q0 (∑ c, A i c * k c + e i)) y) h))
      (named ν n (staged 0)) fun s A t h V hV => ?_,
    ← branchOn 𝒜 i back hν hA _ (rkStr n) (mean_rkStr · n) (fun s A => (Subgaussian.pi fun _ : Fin 38 => even 16 Q0).bind fun b =>
      (distM H (samples (ν.bare (rkStr n s A)))).bind fun y => .pure (named ν n fun D h => D.formed (rkOn h b y) h))
      (named ν n (staged 1)) fun s A t h V hV => ?_]
  · simp only [chanceOn_rk, Moulin.Base.mean_bind, Moulin.Base.mean_pure, Moulin.Base.mean_comm _ strLaw]
  · obtain rfl | hn := eq_or_ne (ν.name t h) n
    · simp only [Moulin.Base.mean_bind, Moulin.Base.mean_pure, hV.named_self, hV.view.formed, samples_bare _ t]
      exact (rk_flat (fair_formed V) H h _).trans (hV.view.staged 1).symm
    · simp only [Moulin.Base.mean_bind, Moulin.Base.mean_pure, hV.named_ne hn, Moulin.Base.mean_const]
  · obtain rfl | hn := eq_or_ne (ν.name t h) n
    · simp only [Moulin.Base.mean_bind, Moulin.Base.mean_pure, hV.named_self, hV.view.formed, samples_bare _ t]
      exact (rk_real (s := ν.str (rkStr (ν.name t h) s A) t) (fair_formed V) H h A rfl (update_self ..)).trans
        (hV.view.staged 0).symm
    · simp only [Moulin.Base.mean_bind, Moulin.Base.mean_pure, hV.named_ne hn, Moulin.Base.mean_const]
theorem hopOn_uk : lwe H 1 Q 1 1 (fun A b => solver ν ρ 𝒜 U event i back (forUk ν) (A, b)) =
    |won ν H ρ 𝒜 U event i back (staged 1) - won ν H ρ 𝒜 U event i back (staged 2)| := by
  let X (s : Crs G) (b : Fin 1 → O) : PMF (Code G) := (bell 1).bind fun sk => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun e0 =>
    (Subgaussian.pi fun _ : Fin 176 => bell 1).bind fun nz => flatLaw.bind fun u =>
      .pure fun D h => D.formed (blank h u (ukOn s b sk e0 nz)) h
  rw [lwe_eq, wonOn_eq, wonOn_eq,
    ← branchOn 𝒜 i back hν hA _ ukStr mean_ukStr (fun s A => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun k =>
      (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun e => X (ν.bare (ukStr s A)) fun i => pos Q (∑ c, A i c * k c + e i))
      (staged 1) fun s A t j V hV => ?_,
    ← branchOn 𝒜 i back hν hA _ ukStr mean_ukStr
      (fun s A => (Subgaussian.pi fun _ : Fin 1 => even 1 Q).bind (X (ν.bare (ukStr s A)))) (staged 2) fun s A t j V hV => ?_]
  · simp only [X, chanceOn_uk, ukMean, Moulin.Base.mean_bind, Moulin.Base.mean_pure, Moulin.Base.mean_comm _ strLaw]
  · simp only [X, Moulin.Base.mean_bind, Moulin.Base.mean_pure, hV.view.formed, ukOn_bare _ t]
    exact (uk_flat (fair_formed V) j _).trans (hV.view.staged 2).symm
  · simp only [X, Moulin.Base.mean_bind, Moulin.Base.mean_pure, hV.view.formed, ukOn_bare _ t]
    exact (uk_real (fair_formed V) j A (by simp only [ukStr, Naming.str])).trans (hV.view.staged 1).symm
theorem hopOn_sk : lwe H 1 Q 1 177 (fun A b => solver ν ρ 𝒜 U event i back (forSk ν) (A, b)) =
    |won ν H ρ 𝒜 U event i back (staged 2) - won ν H ρ 𝒜 U event i back (staged 3)| := by
  let X (b : Fin 177 → O) : PMF (Code G) := flatLaw.bind fun u => .pure fun D h => D.formed (blank h u (skOn b u)) h
  rw [lwe_eq, wonOn_eq, wonOn_eq,
    ← branchOn 𝒜 i back hν hA _ skStr mean_skStr (fun s A => (Subgaussian.pi fun _ : Fin 1 => bell 1).bind fun k =>
      (Subgaussian.pi fun _ : Fin 177 => bell 1).bind fun e => X fun i => pos Q (∑ c, A i c * k c + e i))
      (staged 2) fun s A t j V hV => ?_,
    ← branchOn 𝒜 i back hν hA _ skStr mean_skStr (fun _ _ => (Subgaussian.pi fun _ : Fin 177 => even 1 Q).bind X)
      (staged 3) fun s A t j V hV => ?_]
  · simp only [X, chanceOn_sk, Moulin.Base.mean_bind, Moulin.Base.mean_pure, Moulin.Base.mean_comm _ strLaw]
  · simp only [X, Moulin.Base.mean_bind, Moulin.Base.mean_pure, hV.view.formed]
    exact (sk_flat (fair_formed V) j _).trans (hV.view.staged 3).symm
  · simp only [X, Moulin.Base.mean_bind, Moulin.Base.mean_pure, hV.view.formed]
    refine (sk_real (fair_formed V) j A ?_ ?_).trans (hV.view.staged 2).symm <;> simp only [skStr, Naming.str]
theorem hops_core : let w := won ν H ρ 𝒜 U event i back
    let by' {ι : Type} (pre : ι → M (Crs ν.N × Code G)) := solver ν ρ 𝒜 U event i back pre
    |w (coveredReal) - w (coveredFlat)| ≤ lwe H 1 Q 1 3 (fun A b => by' (forCk ν) (A, b)) ∧
    |w (staged 0) - w (staged 1)| ≤ ∑ n ∈ univ \ ν.N.C, lwe H 16 Q0 6 38 (fun A b => by' (forRk ν n) (A, b)) ∧
    |w (staged 1) - w (staged 2)| ≤ lwe H 1 Q 1 1 (fun A b => by' (forUk ν) (A, b)) ∧
    |w (staged 2) - w (staged 3)| ≤ lwe H 1 Q 1 177 (fun A b => by' (forSk ν) (A, b)) := by
  refine ⟨(hopOn_ck 𝒜 i back hν hA).ge, ?_, (hopOn_uk 𝒜 i back hν hA).ge, (hopOn_sk 𝒜 i back hν hA).ge⟩
  simp only [hopOn_rk 𝒜 i back hν hA]
  rw [wonOn_split 𝒜 i back hν hA (staged 0), wonOn_split 𝒜 i back hν hA (staged 1), ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _
end
theorem hops (hI : Isolates) : Hops := fun G F α ν H ρ 𝒜 U event hS i back =>
  hops_core 𝒜 i back hS.1 (hI G F α ν H ρ 𝒜 U event hS i back)
end MoulinUnaided.Engine.Shared.Hop
