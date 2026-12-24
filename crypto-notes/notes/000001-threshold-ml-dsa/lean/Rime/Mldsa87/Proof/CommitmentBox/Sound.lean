import Rime.Mldsa87.Proof.CommitmentBox.Base
open Rime.Lemmas.Binding Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {n : ℕ} {ts : Fin n → Tape ρ} {a : Asked n}
theorem worth_away (Inv : Asked n → Prop) (keep : ∀ x s, Inv s → Inv (step ts x s).2) (away : ¬ Inv a) (p s) (h : Inv s) :
    worth ts (fun t => if t = a then 1 else 0) p s = 0 := by
  induction p generalizing s with
  | ret b => cases b; exacts [rfl, if_neg fun (e : s = a) => away (e ▸ h)]
  | draw p k ih => exact (congrArg (Lemmas.Binding.Ex p) (funext fun c => ih c s h)).trans (Ex_const ..)
  | ask x k ih => exact ih _ _ (keep x s h)
theorem step_keeps {θ mu} (x s) (h : s θ = some mu) : (step ts x s).2 θ = some mu := by
  cases x with
  | ask θ' mu' =>
    simp only [step]; split_ifs with c
    · exact (update_of_ne (fun e => by rw [← e, h] at c; cases c.1) ..).trans h
    · exact h
  | _ => exact h
theorem worth_hide (p s) : worth ts (fun t => if t = a then 1 else 0) p s =
    worth (fun θ => Tok.hide (a θ) (ts θ)) (fun t => if t = a then 1 else 0) p s := by
  induction p generalizing s with
  | ret b => rfl
  | draw p k ih => exact congrArg (Lemmas.Binding.Ex p) (funext fun c => ih c s)
  | ask x k ih =>
    cases x with
    | ask θ mu =>
      by_cases c : s θ = none ∧ Passes ((ts θ).2.2 mu).1.1 ((ts θ).2.2 mu).1.2
      · rw [worth, worth, step_pass c, step_pass (ts := fun θ => Tok.hide (a θ) (ts θ)) c]
        by_cases e : a θ = some mu
        · have u : ((Tok.hide (a θ) (ts θ)).2.2 mu).2 = ((ts θ).2.2 mu).2 := if_pos e
          rw [u]; exact ih ..
        · have z (ts : Fin n → Tape ρ) (p) := worth_away (ts := ts) (a := a) (· θ = some mu) (fun x s => step_keeps x s) e p
            (update s θ (some mu)) (update_self ..)
          rw [z, z]
      · rw [worth, worth, step_fail c, step_fail (ts := fun θ => Tok.hide (a θ) (ts θ)) c]; exact ih ..
    | _ => exact ih ..
theorem sound (B : Caller ρ n) (A : Mat) : Tok.Sound (narrow · = true) (low ρ.wb · = true) (table B A) := by
  refine ⟨fun ts => ?_, fun ts a => ?_, fun ts a θ m e h => ?_⟩
  · rw [table_all]; exact worth_le _ (fun _ => le_rfl) ..
  · rw [table_eq, table_eq]; exact worth_hide ..
  · rw [table_eq]
    refine worth_away (· θ ≠ some m) (fun x s k => ?_) (not_not.2 e) _ _ nofun
    cases x with
    | ask θ' mu =>
      simp only [step]; split_ifs with c
      · by_cases u : θ = θ'
        · subst u; dsimp only; rw [update_self]; rintro ⟨rfl⟩; exact h c.2
        · dsimp only; rwa [update_of_ne u]
      · exact k
    | _ => exact k
theorem sounds : Sounds := fun _ _ _ _ _ _ _ B _ _ A => sound B A
end Rime.Mldsa87.Tokens
