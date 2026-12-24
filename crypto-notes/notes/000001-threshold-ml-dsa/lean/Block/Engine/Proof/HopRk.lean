import Block.Engine.Proof.HopAgree
import Block.Engine.Proof.HopView
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Hop.Q0_pos Hop.even_shift Hop.law_bell Hop.mean_ext Hop.mean_pi_append Hop.mean_pi_map
  Hop.mean_pi_two In_strand cong_pos lawM_eq)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {Ψ : (Field G → O) → ℝ≥0∞}

def sampleOn (s : Crs G) (sk uk : O) (e0 e1 : Fin 1 → O) (nz : Fin 656 → O) : Field G → O
  | .line (.ub g) => Θ • strand 16 (g % 16) (if g.val < 16 then sk else uk) | .ka r => s.ka r * sk + e0 r
  | .kb r => Γ • sk - s.ka r * uk + e1 r | .ct k => s.a k * sk + (P : ℤ) • nz k | _ => 0
theorem mean_samples (H : Bytes → Out) (s : Crs G) (φ : (Field G → O) → ℝ≥0∞) : mean (distM H (samples s)) φ =
    mean (bell 1) fun sk => mean (bell 1) fun uk => mean (Subgaussian.pi fun _ => bell 1) fun e0 => mean (Subgaussian.pi fun _ => bell 1) fun e1 =>
      mean (Subgaussian.pi fun _ => bell 1) fun nz => φ (sampleOn s sk uk e0 e1 nz) := by
  unfold samples
  simp only [lawM_eq, lawOf_bind, lawOf_pure, law_family, law_bell, Base.mean_bind, Base.mean_pure]
  rfl
theorem stageMean_one (s : Crs G) (j : Party G) : stageMean 1 s j Ψ =
    mean (bell 1) fun sk => mean (bell 1) fun uk => mean (Subgaussian.pi fun _ => bell 1) fun e0 => mean (Subgaussian.pi fun _ => bell 1) fun e1 =>
      mean (Subgaussian.pi fun _ => bell 1) fun nz => mean flatLaw fun u => Ψ (blank j u (sampleOn s sk uk e0 e1 nz)) := by
  have h (rk sk uk e2 e3 e0 e1 nz u) : stage 1 s j rk sk uk e2 e3 e0 e1 nz u = blank j u (sampleOn s sk uk e0 e1 nz) := by
    funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp [stage, blank, sampleOn]
  simp only [stageMean, h, Base.mean_const]
def rkOn (j : Party G) (b : Fin 38 → O) (y : Field G → O) : Field G → O
  | .line (.ua i e) => if i = j then b (e.castAdd 32) else 0 | .line (.ub g) => b (g.natAdd 6) + y (.line (.ub g))
  | f => y f
variable (hΨ : Fair Ψ) (H : Bytes → Out) (j : Party G)
include hΨ
theorem rk_real (A : Fin 38 → Fin 6 → O) {s : Crs G} (he : s.Ae = fun e => A (e.castAdd 32))
    (hW : s.W j = fun g => A (g.natAdd 6)) :
    mean (Subgaussian.pi fun _ : Fin 6 => bell 16) (fun k => mean (Subgaussian.pi fun _ : Fin 38 => bell 16) fun e => mean (distM H (samples s)) fun y =>
      Ψ (rkOn j (fun i => pos Q0 (∑ c, A i c * k c + e i)) y)) = stageMean 0 s j Ψ := by
  simp only [mean_samples, stageMean]
  refine mean_ext _ fun k => (Base.mean_comm _ _ _).trans (mean_ext _ fun sk => (Base.mean_comm _ _ _).trans (mean_ext _ fun uk => ?_))
  rw [← mean_pi_append (m := 6) (n := 32)]
  refine mean_ext _ fun e => mean_ext _ fun e0 => mean_ext _ fun e1 => mean_ext _ fun nz =>
    (Base.mean_const flatLaw _).symm.trans (mean_ext _ fun u => hΨ _ _ fun f => ?_)
  rcases f with (⟨i, c⟩ | g | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [rkOn, stage, sampleOn, modOf, Relation.mod, he, hW, zero_lt_one, zero_lt_two, zero_lt_three, if_true, Cong.refl]
  · split_ifs
    exacts [cong_pos _ _, .refl _ _]
  · rw [add_right_comm]
    exact (cong_pos _ _).add (.refl _ _)
theorem rk_blank {y : Field G → O} (hy : ∀ g, In 16 (y (.line (.ub g)))) :
    mean (Subgaussian.pi fun _ : Fin 38 => even 16 Q0) (fun b => Ψ (rkOn j b y)) = mean flatLaw fun u => Ψ (blank j u y) := by
  let put (a : Fin 6 → O) (b : Fin 32 → O) : Field G → O
    | .line (.ua i e) => if i = j then a e else 0 | .line (.ub g) => b g | f => y f
  have hu (u : Field G → O) : blank j u y = put (fun e => u (.line (.ua j e))) fun g => u (.line (.ub g)) := by
    funext f; rcases f with (⟨i, c⟩ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp +contextual [put, blank]
  simp only [hu, flatLaw, Base.mean_map, Field.merged, Relation.merged]
  refine .trans ?_ (mean_pi_two _ (e := fun e => Field.line (.ua (G := oneSeat) ⟨0, one_pos⟩ e)) (e' := fun g => Field.line (.ub g))
    (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) (by simp) fun a b => Ψ (put a b)).symm
  refine .trans ?_ (mean_ext _ fun a => mean_pi_map (fun _ => even 16 Q0) (fun g x => pos Q0 (x + y (.line (.ub g))))
    (fun g => even_shift (by norm_num) Q0_pos dvd_rfl (hy g)) fun b => Ψ (put a b))
  refine .trans (mean_ext _ fun b => hΨ _ _ fun f => ?_) (mean_pi_append (m := 6) (n := 32) (even 16 Q0)
    fun a b => Ψ (put a fun g => pos Q0 (b g + y (.line (.ub g)))))
  rcases f with (⟨i, c⟩ | g | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [rkOn, put, modOf, Relation.mod, Cong.refl]
  exact (cong_pos _ _).symm
theorem rk_flat (s : Crs G) : mean (Subgaussian.pi fun _ : Fin 38 => even 16 Q0) (fun b => mean (distM H (samples s)) fun y =>
    Ψ (rkOn j b y)) = stageMean 1 s j Ψ := by
  simp only [mean_samples, stageMean_one, Base.mean_comm (Subgaussian.pi fun _ : Fin 38 => even 16 Q0)]
  exact mean_ext _ fun sk => mean_ext _ fun uk => mean_ext _ fun e0 => mean_ext _ fun e1 => mean_ext _ fun nz =>
    rk_blank hΨ j fun g => (In_strand (by norm_num) _ _).smul (by norm_num) _
end MoulinBlock.Engine.Hop
