import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.CommitmentBox.Sound
import Rime.Mldsa87.Proof.CommitmentBox.TapeBefore
import Rime.Mldsa87.Proof.CommitmentBox.TapeDraw
import Rime.Mldsa87.Proof.CommitmentBox.TapeReal
open Rime.Lemmas.Binding Rime.Lemmas.OneRound Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn]
theorem share_eq (O : Opener ρ Cn) (hO : O.Ok) : 1 - (1 - O.share) * (1 - O.fails) = 1 / 2 ^ ρ.eb := by
  have h : (1 - O.φ) ^ ρ.K ≠ 0 := pow_ne_zero _ (by linarith [hO.2.1])
  simp only [Opener.share, Opener.fails]
  field_simp
  ring
theorem half_pow (e : ℕ) : 0 ≤ (1 / 2 ^ e : ℝ) ∧ (1 / 2 ^ e : ℝ) ≤ 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)⟩
variable (gad : Mat → Cols ρ) (A : Mat)
theorem late_real (h : ρ.eb ≤ 32) (x g : Cores ρ) (R : Fin ρ.m → Pair) :
    ((unif (Mldsa87.Mixes ρ × Dig)).bind fun v => ((realHead A ⟨x, g, R⟩).late v.1).map (v, ·)) =
      Tok.mix (1 / 2 ^ ρ.eb) ((unif (Mldsa87.Mixes ρ × Dig)).map (·, none))
        ((unif (Mldsa87.Mixes ρ × Dig)).map fun v => (v, some (x, blend R v.1 g))) := by
  obtain ⟨p0, p1⟩ := half_pow ρ.eb
  refine pmf_ext fun F => ?_
  simp only [realHead, abort_eq h, Ex_bind, Ex_map, Tok.Ex_mix p0 p1, Tok.Ex_bias p0 p1, if_true,
    Bool.false_eq_true, if_false, Ex_add, Ex_mul_left]
theorem real_hide (h : ρ.eb ≤ 32) (x g : Cores ρ) (R : Fin ρ.m → Pair) (j : Option Dig) :
    (tapeOf (realHead A ⟨x, g, R⟩)).map (Tok.hide j) =
      (Tok.mix (1 / 2 ^ ρ.eb) (Tok.tape ((Tok.scheme ρ gad A).D false R) ((Tok.scheme ρ gad A).rd0 (x, g))
        Tok.Hop.blank) (Tok.tape ((Tok.scheme ρ gad A).D false R) ((Tok.scheme ρ gad A).rd0 (x, g))
          ((unif (Mldsa87.Mixes ρ × Dig)).map fun v => (v, some (x, (Tok.scheme ρ gad A).hint R v.1 g))))).map
        (Tok.hide j) := by
  obtain ⟨p0, p1⟩ := half_pow ρ.eb
  have hD : (realHead A ⟨x, g, R⟩).D = (Tok.scheme ρ gad A).D false R := by
    funext a; simp [realHead, Tok.scheme]
  have hs : ((unif (Mldsa87.Mixes ρ × Dig)).map (·, none)).map strip =
      ((unif (Mldsa87.Mixes ρ × Dig)).map fun v => (v, some (x, blend R v.1 g))).map strip := by
    simp only [PMF.map_comp]; rfl
  rw [tapeOf, late_real A h, hD, tape_hide_map, pi_mix p0 p1 _ _ hs, Tok.mix_map, Tok.mix_map, tape_hide_map,
    tape_hide_map]
  rfl
theorem before_of : Before := by
  intro ρ n Cn _ _ O w B hS hO
  have hb : ρ.eb ≤ 32 := hS.2.2.2.2.2.2.2.2.2.2
  let H := Tok.hop O.gad w (setup O B)
  have hp : 1 - (1 - H.η₁) * (1 - H.η₂) = 1 / 2 ^ ρ.eb := share_eq O hO
  have fin : (Lemmas.Binding.Ex H.ν fun A => Lemmas.Binding.ind (H.Good A) * Tok.W (H.V A) fun _ =>
      (H.S A).PR.bind (H.realWith A (1 / 2 ^ ρ.eb))) ≠ ⊤ :=
    Tok.Ex_ne_top _ fun A => (Tok.ind_mul_le _ _).trans (Tok.W_le_one (sound B A).mass _)
  unfold Tok.Hop.before
  rw [hp]
  refine (ENNReal.toReal_ofReal (Hop.chance_nonneg _ _)).symm.le.trans (ENNReal.toReal_mono fin ?_)
  refine (drawn_le B).trans (le_of_eq (congrArg _ (funext fun A => congrArg _ ?_)))
  rw [show (fun ts => worth ts (fun _ => 1) (B A) fun _ => none) = fun ts => ∑ a, table B A ts a from
    funext fun ts => (table_all B A ts).symm]
  refine W_hidden (sound B A) fun θ j => pmf_ext fun F => ?_
  rw [Ex_map, Ex_map, PMF.bind_map, Ex_bind, Function.comp_def, bodies_Ex O.gad A]
  simp only [Tok.Hop.realWith, Ex_bind, Scheme.P, Ex_prod]
  symm
  rw [Ex_comm]
  refine congrArg _ (funext fun x => ?_)
  rw [Ex_comm]
  refine congrArg _ (funext fun g => congrArg _ (funext fun R => ?_))
  rw [← Ex_map (tapeOf (realHead A ⟨x, g, R⟩)) (Tok.hide j) F, real_hide O.gad A hb x g R j, Ex_map]
  rfl
theorem before : Before := before_of
end Rime.Mldsa87.Tokens
