import Block.Engine.Proof.HopCoef
import Moulin.Proof.Engine.HopString
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin (Base.mean_bind Base.mean_comm Base.mean_const Base.mean_pure)
export Moulin.Engine (Hop.In_coef Hop.Q_pos Hop.even_smul Hop.mats Hop.mean_ck Hop.mean_column Hop.mean_pi_append
  Hop.mean_pi_map Hop.mean_pi_update Hop.mean_uk Hop.mem_pi coprime_q lawH_eq lawOf_pure)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {Q' : Type} {R : Q' → Type}

def strLaw : PMF (Crs G) := Shared.Circuit.Stock.lawH 0 crs
theorem law_string (a : (x : Q') → PMF (R x)) : lawOf a (crs : Coin.Prog Q' R (Crs G)) = strLaw := by
  unfold strLaw; rw [lawH_eq]; exact lawOf_string_congr _ _
theorem mean_str (φ : Crs G → ℝ≥0∞) : mean strLaw φ =
    mean (Subgaussian.pi fun _ => even 1 Q) fun a => mean (Subgaussian.pi fun _ => even 1 Q) fun ka => mean (even 1 Q0) fun ca =>
      mean (even 1 Q0) fun cb => mean (even 1 Q) fun cm => mean (Subgaussian.pi fun _ => Subgaussian.pi fun _ => even 16 Q0) fun Ae =>
        mean (Subgaussian.pi fun _ => Subgaussian.pi fun _ => Subgaussian.pi fun _ => even 16 Q0) fun W => φ ⟨a, ka, ca, cb, cm, Ae, W⟩ := by
  unfold strLaw; rw [lawH_eq]; unfold crs
  simp only [lawOf_bind, Base.mean_bind, lawOf_pure, Base.mean_pure, law_family, law_even]
theorem rings_of_mem {s : Crs G} (h : s ∈ strLaw.support) : s.Rings := by
  have h0 : mean strLaw (fun s : Crs G => if s.Rings then 0 else 1) = 0 := by
    simp only [mean_str, mean_eq_zero_iff]
    intro a _ ka _ ca _ cb _ cm _ Ae hA W hW
    exact if_pos ⟨fun i e => In_coef (by norm_num) (mem_pi.1 (mem_pi.1 hA i) e),
      fun j g e => In_coef (by norm_num) (mem_pi.1 (mem_pi.1 (mem_pi.1 hW j) g) e)⟩
  by_contra hs
  simpa [hs] using (mean_eq_zero_iff _ _).1 h0 s h
def ckStr (s : Crs G) (A : Fin 3 → Fin 1 → O) : Crs G :=
  { s with ca := pos Q0 (A 0 0), cm := A 1 0, cb := pos Q0 (A 2 0 + Θ • A 1 0) }
def rkStr (j : Party G) (s : Crs G) (A : Fin 38 → Fin 6 → O) : Crs G :=
  { s with Ae := fun e => A (e.castAdd 32), W := update s.W j fun g => A (g.natAdd 6) }
def ukStr (s : Crs G) (A : Fin 1 → Fin 1 → O) : Crs G := { s with ka := fun r => pos Q (-A r 0) }
def skStr (s : Crs G) (A : Fin 657 → Fin 1 → O) : Crs G :=
  { s with ka := fun r => A (r.castAdd 656) 0, a := fun k => pos Q ((P : ℤ) • A (k.natAdd 1) 0) }

theorem mean_sk (ψ : (Fin 1 → O) → (Fin 656 → O) → ℝ≥0∞) : mean (mats 1 Q 1 657)
    (fun A => ψ (fun r => A (r.castAdd 656) 0) fun k => pos Q ((P : ℤ) • A (k.natAdd 1) 0)) =
      mean (Subgaussian.pi fun _ => even 1 Q) fun ka => mean (Subgaussian.pi fun _ => even 1 Q) fun a => ψ ka a := by
  refine (mean_column fun B : Fin (1 + 656) → O =>
    ψ (fun r => B (r.castAdd 656)) fun k => pos Q ((P : ℤ) • B (k.natAdd 1))).trans ?_
  refine (mean_pi_append _ fun (x : Fin 1 → O) (y : Fin 656 → O) => ψ x fun k => pos Q ((P : ℤ) • y k)).trans
    (congrArg _ (funext fun ka => ?_))
  exact mean_pi_map _ (fun _ x => pos Q ((P : ℤ) • x)) (fun _ => even_smul (one_dvd _) Q_pos coprime_q) (ψ ka)

variable (φ : Crs G → ℝ≥0∞)
theorem mean_ckStr : mean strLaw (fun s => mean (mats 1 Q 1 3) fun A => φ (ckStr s A)) = mean strLaw φ := by
  have h (s : Crs G) : mean (mats 1 Q 1 3) (fun A => φ (ckStr s A)) = _ :=
    mean_ck fun ca cb cm => φ { s with ca := ca, cb := cb, cm := cm }
  simp only [h, mean_str, Base.mean_const]
  refine congrArg _ (funext fun a => congrArg _ (funext fun ka => ?_))
  simp only [Base.mean_comm (α := Party G → Fin 32 → Fin 6 → O) (β := O), Base.mean_comm (α := Fin 6 → Fin 6 → O) (β := O)]
theorem mean_rkStr (j : Party G) : mean strLaw (fun s => mean (mats 16 Q0 6 38) fun A => φ (rkStr j s A)) = mean strLaw φ := by
  have h (s : Crs G) : mean (mats 16 Q0 6 38) (fun A => φ (rkStr j s A)) = _ :=
    mean_pi_append (m := 6) (n := 32) _ fun Ae w => φ { s with Ae := Ae, W := update s.W j w }
  simp only [h, mean_str, Base.mean_const]
  iterate 5 refine congrArg _ (funext fun _ => ?_)
  rw [Base.mean_comm]
  refine congrArg _ (funext fun Ae => ?_)
  rw [Base.mean_comm, mean_pi_update (fun _ : Party G => Subgaussian.pi fun _ => Subgaussian.pi fun _ => even 16 Q0) j fun W => φ ⟨_, _, _, _, _, Ae, W⟩]
theorem mean_ukStr : mean strLaw (fun s => mean (mats 1 Q 1 1) fun A => φ (ukStr s A)) = mean strLaw φ := by
  have h (s : Crs G) : mean (mats 1 Q 1 1) (fun A => φ (ukStr s A)) = _ := mean_uk fun ka => φ { s with ka := ka }
  simp only [h, mean_str, Base.mean_const]
  refine congrArg _ (funext fun a => ?_)
  simp only [Base.mean_comm (β := Fin 1 → O)]
theorem mean_skStr : mean strLaw (fun s => mean (mats 1 Q 1 657) fun A => φ (skStr s A)) = mean strLaw φ := by
  have h (s : Crs G) : mean (mats 1 Q 1 657) (fun A => φ (skStr s A)) = _ :=
    mean_sk fun ka a => φ { s with ka := ka, a := a }
  simp only [h, mean_str, Base.mean_const]
  conv_lhs => simp only [Base.mean_comm (β := Fin 1 → O)]
  conv_lhs => simp only [Base.mean_comm (β := Fin 656 → O)]
end MoulinBlock.Engine.Hop
