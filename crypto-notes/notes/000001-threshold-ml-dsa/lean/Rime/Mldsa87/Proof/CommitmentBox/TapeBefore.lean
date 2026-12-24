import Rime.Mldsa87.Proof.CommitmentBox.Base
import Rime.Mldsa87.Proof.Commitments.SlopeBase
import Rime.Mldsa87.Proof.Commitments.StepBase
open Rime.Lemmas.OneRound Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {n : ℕ}
def strip (e : Entry ρ) : Entry ρ := (e.1, none)
def cut (j : Option Dig) (mu : Dig) (e : Entry ρ) : Entry ρ := (e.1, if j = some mu then e.2 else none)
theorem tape_hide_map (D : Cols ρ) (d : Tops ρ) (L : PMF (Entry ρ)) (j : Option Dig) :
    (Tok.tape (M := Dig) D d L).map (Tok.hide j) = (piPMF fun mu => L.map (cut j mu)).map fun f => (D, d, f) := by
  unfold Tok.tape
  rw [PMF.map_comp, ← Lemmas.Binding.piPMF_map (fun _ : Dig => L) fun mu e => cut j mu e, PMF.map_comp]
  congr 1
  funext f
  simp only [Function.comp_apply, Tok.hide, cut]
theorem cut_self (mu : Dig) (e : Entry ρ) : cut (some mu) mu e = e := by simp [cut]
theorem cut_other {m mu : Dig} (h : mu ≠ m) (e : Entry ρ) : cut (some m) mu e = strip e := by
  simp [cut, strip, Ne.symm h]
theorem cut_none (mu : Dig) (e : Entry ρ) : cut none mu e = strip e := by simp [cut, strip]
theorem cut_none_fun (mu : Dig) : cut (ρ := ρ) none mu = strip := funext (cut_none mu)
theorem cut_self_fun (mu : Dig) : cut (ρ := ρ) (some mu) mu = id := funext (cut_self mu)
theorem cut_other_fun {m mu : Dig} (h : mu ≠ m) : cut (ρ := ρ) (some m) mu = strip := funext (cut_other h)
theorem pi_mix {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (X Y : PMF (Entry ρ)) (hXY : X.map strip = Y.map strip)
    (j : Option Dig) : (piPMF fun mu => (Tok.mix p X Y).map (cut j mu)) =
      Tok.mix p (piPMF fun mu => X.map (cut j mu)) (piPMF fun mu => Y.map (cut j mu)) := by
  have hs : (Tok.mix p X Y).map strip = Y.map strip := by
    rw [Tok.mix_map, hXY, Tok.mix_same]
  cases j with
  | none =>
    simp only [cut_none_fun, hs, hXY, Tok.mix_same]
  | some m =>
    have form (L : PMF (Entry ρ)) (h : L.map strip = Y.map strip) :
        (fun mu => L.map (cut (some m) mu)) = update (fun _ => Y.map strip) m L := by
      funext mu; by_cases c : mu = m
      · subst c; rw [update_self, cut_self_fun, PMF.map_id]
      · rw [update_of_ne c, cut_other_fun c, h]
    rw [form _ hs, form X hXY, form Y rfl]
    refine pmf_ext fun F => ?_
    rw [Ex_pi_update, Tok.Ex_mix p0 p1, Tok.Ex_mix p0 p1, Ex_pi_update, Ex_pi_update]
theorem W_hidden {V : Tok.Table n Dig (Mldsa87.Mixes ρ) Dig (Cores ρ) (Cores ρ) (Cols ρ) (Tops ρ)}
    (hV : Tok.Sound (narrow · = true) (low ρ.wb · = true) V) {μ ν : Fin n → PMF (Tape ρ)}
    (h : ∀ θ j, (μ θ).map (Tok.hide j) = (ν θ).map (Tok.hide j)) : Tok.W V μ = Tok.W V ν := by
  unfold Tok.W
  rw [Ex_sum, Ex_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (fun ts => V ts a) = fun ts => V (fun θ => Tok.hide (a θ) (ts θ)) a from funext fun ts => hV.reads ts a,
    Tok.Ex_pi_map μ (fun θ => Tok.hide (a θ)) (V · a), Tok.Ex_pi_map ν (fun θ => Tok.hide (a θ)) (V · a)]
  simp only [h]
end Rime.Mldsa87.Tokens
