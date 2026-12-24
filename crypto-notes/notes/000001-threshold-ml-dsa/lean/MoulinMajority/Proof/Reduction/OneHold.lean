import Common.Tools.Prog
import Shared.Games.Base.Mean
import MoulinMajority.Model.Reduction
noncomputable section
namespace MoulinMajority.OnBytes
open Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Common
open Moulin.Proof.Chain hiding below toOne Ask Ask.Reply Ask.isOra Ask.f Ask.opens Ask.use Inner moves toCore simulate reply toKey toSis coreBound bound Bound reading Profiles
open MoulinMajority.Reduction
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal

variable (C : Caps)
theorem step_like {x : Step} (hx : x ≠ .publish) (k : KeyState) (sh : Option (Moulin.Proof.Quotient × Vec 6 Moulin.Fp)) :
    step C x { k with shown := sh } =
      Option.map (fun r => (r.1, { k with shown := sh, runs := r.2.runs, tries := r.2.tries })) <$> step C x k := by
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  cases x with
  | publish => exact (hx rfl).elim
  | mask j rid => simp only [step]; split_ifs <;> rfl
  | seed j =>
    simp only [step]
    rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rfl
  | sums j =>
    simp only [step]
    rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;> rfl
  | use u =>
    rcases live with _ | ⟨pk, T⟩
    · rfl
    · simp only [step, Functor.map_map]
      congr 1; funext r; cases r <;> rfl
theorem moves_like {Q : Type} {R : Q → Type} (ω₀ : Option Omega) (x : Step) (k k' : KeyState) (e : k'.runs = k.runs)
    (e' : k'.live = k.live) : (keygenFree C ω₀ x k' : Prog Q R _) =
      Option.map (fun r => (r.1, { k' with runs := r.2.runs })) <$> keygenFree C ω₀ x k := by
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  obtain ⟨cls', s', _, shown', _, tries'⟩ := k'
  dsimp only at e e'
  subst e e'
  cases x with
  | publish => rfl
  | use u => rfl
  | mask j rid => simp only [keygenFree]; split_ifs <;> rfl
  | seed j =>
    simp only [keygenFree]
    rcases List.lookup j _ with _ | ⟨rid, D, _ | ω, Xi⟩
    · rfl
    · simp only [Functor.map_map]; rfl
    · rfl
  | sums j =>
    simp only [keygenFree]
    rcases List.lookup j _ with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;> rfl
end MoulinMajority.OnBytes
