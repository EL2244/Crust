import Rime.Estimates.Proof.Costs.AskBase
import Rime.Estimates.Proof.Rest
import Rime.Estimates.Repair.Proof.Costs.AskUp
open Rime.Estimates.Repair.Still.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Costs
open Classical Function Shared.Games Common
open Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
open Rime.Estimates.Costs (leaves_through leaves_imp)
variable {G : Setting} {T : Signer G} {α : Type} {a : Keygen.Op T → Bool} {k : ℕ} {C' : PieceSet G} {ld : Party G} {p : Description G} {i : Party G} {m : ℕ}
def stage : Option (Run G) → ℕ | none => 0 | some (.four ..) => 1 | some (.three ..) => 2 | some (.two ..) => 3 | some (.one ..) => 4
def spend (G : Setting) (k : ℕ) : Run G → ℕ | .three .. => (G.n - 1) * k | _ => 0
theorem few_on (h : Quiet a) (ht : ∀ j V ct, (a (.take i j V ct)).toNat ≤ k) (R x r) :
    Few a (spend G k x) (Still.Keygen.onRun (T := T) C' ld p i m R x r) := by
  cases x <;> cases r <;> first | exact few_fail | exact (zero_onTwo h ..).mono (Nat.zero_le _) | exact few_onThree h ht .. | exact (zero_onFour h ..).mono (Nat.zero_le _)
theorem step_forms (s : Up T) (x r) (P : W T (Message G × Option (Run G) × Option (Still.Keygen.Run G)) → Prop)
    (one : ∀ u v mine e (b : Prop), x = .one u v mine → P (do
      Still.Keygen.keep b; let x ← Still.Keygen.replyOne p i m s mine e; pure (.two (x.1, x.2.1), some (.two 0 0 x.2.2.1 e (x.1, x.2.1)), x.2.2.2)))
    (ours : ∀ R ∈ s.run, R.ms i = m → P ((fun x => (x.1, x.2.1, some x.2.2)) <$> Still.Keygen.onRun C' ld p i m R x r))
    (three : ∀ u v w V₂ e₁ rho sid k mine e parcel, x = .three u v w V₂ e₁ rho sid k mine →
      P ((fun x => (x.1, x.2, s.run)) <$> Still.Keygen.replyThree p i m V₂ e₁ rho sid k mine e parcel))
    (off : P ((fun x => (x.1, x.2, s.run)) <$> Still.Keygen.text i m (x.step p 0 i r))) (other : ∀ q, P q → P (q <|> Still.Keygen.quit)) :
    P (Still.Keygen.step C' ld p i m s x r) := by
  unfold Still.Keygen.step
  dsimp only
  split_ifs
  on_goal 1 => apply other
  all_goals
    generalize e : Option.filter (fun R => decide (R.ms i = m)) s.run = o
    split
    · exact one _ _ _ _ _ rfl
    · exact ours _ (Option.filter_eq_some_iff.1 e).1 (by simpa using (Option.filter_eq_some_iff.1 e).2)
    · exact three _ _ _ _ _ _ _ _ _ _ _ rfl
    · exact off
theorem few_step' (h : Quiet a) (hd : ∀ ct, (a (.dec m ct)).toNat ≤ k) (s : Up T)
    (ht : ∀ R ∈ s.run, R.ms i = m → ∀ j V ct, (a (.take i j V ct)).toNat ≤ k) (x r) :
    Few a (spend G k x) (Still.Keygen.step C' ld p i m s x r) :=
  step_forms s x r _ (fun _ _ _ _ _ _ => few_then (zero_keep h _) fun _ => few_then (zero_one h ..) fun _ => trivial)
    (fun R e e' => few_map (few_on h (ht R e e') ..))
    (fun _ _ _ _ _ _ _ _ _ _ _ e => few_map ((few_three h hd ..).mono (by rw [e]; exact le_rfl)))
    (few_map ((zero_text h).mono (Nat.zero_le _))) fun _ u => few_else u (zero_quit h)
theorem gives_text {P : α → Prop} {q : Y T α} (h : Gives P q) : Gives P (Still.Keygen.text i m q) := leaves_through h _
theorem gives_quit {P : α → Prop} : Gives P (Still.Keygen.quit : W T α) := fun _ _ e => nomatch e
theorem gives_else {P : α → Prop} {q : W T α} (h : Gives P q) : Gives P (q <|> Still.Keygen.quit) :=
  Hop.leaves_bind (p := q.run) h fun | some _, u => u | none, _ => gives_quit
theorem next_text (x : Run G) (r) : Gives (fun o => stage o.2 < stage (some x)) (Run.step (T := T) p 0 i x r) := by
  cases x <;> cases r <;> simp only [Run.step]
  all_goals
    repeat' first
      | with_reducible first
        | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
      | dsimp only | split
  all_goals simp [stage]
theorem gives_third (V₂ e sid A) (R : Still.Keygen.Run G) :
    Gives (fun R' : Still.Keygen.Run G => R'.ms = R.ms) (Still.Keygen.third (T := T) C' ld i m V₂ e sid A R) := by
  unfold Still.Keygen.third
  repeat' first
    | with_reducible first
      | exact gives_fail | exact gives_stop | exact gives_quit | refine gives_pure ?_ | refine gives_any fun _ => ?_
      | refine gives_ite (fun _ => ?_) fun _ => ?_
    | dsimp only | split
  all_goals rfl
theorem gives_fold {f : Still.Keygen.Run G → Party G → W T (Still.Keygen.Run G)} (hf : ∀ R a, Gives (fun R' : Still.Keygen.Run G => R'.ms = R.ms) (f R a))
    (l : List (Party G)) (R₀ : Still.Keygen.Run G) {ms : Party G → ℕ} (hR : R₀.ms = ms) : Gives (fun R' : Still.Keygen.Run G => R'.ms = ms) (l.foldlM f R₀) := by
  induction l generalizing R₀ with
  | nil => exact gives_pure hR
  | cons a l ih => rw [List.foldlM_cons]; exact gives_bind (hf R₀ a) fun R₁ u => ih R₁ (u.trans hR)
theorem next_on (R : Still.Keygen.Run G) (x : Run G) (r) :
    Gives (fun o => stage o.2.1 < stage (some x) ∧ o.2.2.ms = R.ms) (Still.Keygen.onRun (T := T) C' ld p i m R x r) := by
  cases x <;> cases r <;> simp only [Still.Keygen.onRun]
  all_goals
    repeat' first
      | with_reducible first
        | exact gives_fail | exact gives_stop | refine gives_pure ?_
        | refine gives_bind (P := fun R' : Still.Keygen.Run G => R'.ms = R.ms) (gives_pure rfl) fun _ u => ?_
        | refine gives_bind (P := fun R' : Still.Keygen.Run G => R'.ms = R.ms) (gives_fold (fun R a => by split; exacts [gives_third .., gives_pure rfl]) _ _ rfl) fun _ u => ?_
        | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
      | dsimp only | split
  all_goals first | simp_all [stage] | simp [stage]
theorem next_three (b c d e f x y z) : Gives (fun o => stage o.2 < 2) (Still.Keygen.replyThree (T := T) p i m b c d e f x y z) := by
  unfold Still.Keygen.replyThree
  refine gives_any fun _ => gives_any fun _ => gives_any fun _ => gives_text ?_
  repeat' first
    | with_reducible first
      | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
    | dsimp only | split
  all_goals simp [stage]
theorem step_cases (s : Up T) (x r) (P : W T (Message G × Option (Run G) × Option (Still.Keygen.Run G)) → Prop)
    (one : ∀ mine e (b : Prop), stage (some x) = 4 → P (do
      Still.Keygen.keep b; let x ← Still.Keygen.replyOne p i m s mine e; pure (.two (x.1, x.2.1), some (.two 0 0 x.2.2.1 e (x.1, x.2.1)), x.2.2.2)))
    (rest : ∀ q, Gives (fun o => stage o.2.1 < stage (some x) ∧ ∀ R' ∈ o.2.2, ∃ R ∈ s.run, R'.ms = R.ms) q → P q)
    (other : ∀ q, P q → P (q <|> Still.Keygen.quit)) : P (Still.Keygen.step C' ld p i m s x r) :=
  step_forms s x r P (fun _ _ _ _ _ e => one _ _ _ (by rw [e]; rfl))
    (fun R e _ => rest _ (gives_over (next_on R x r) fun o u => ⟨u.1, fun R' e' => ⟨R, e, by cases e'; exact u.2⟩⟩))
    (fun _ _ _ _ _ _ _ _ _ _ _ e => rest _ (gives_over (next_three _ _ _ _ _ _ _ _) fun o u => ⟨by rw [e]; exact u, fun R' e' => ⟨R', e', rfl⟩⟩))
    (rest _ (gives_over (gives_text (next_text x r)) fun o u => ⟨u, fun R' e' => ⟨R', e', rfl⟩⟩)) other
theorem next_step (s : Up T) (x r) : Gives (fun o => stage o.2.1 < stage (some x)) (Still.Keygen.step C' ld p i m s x r) :=
  step_cases s x r _ (fun _ _ _ e => gives_any fun _ => gives_any fun _ => gives_pure (by rw [e]; simp [stage]))
    (fun _ u => leaves_imp u fun _ v o e => (v o e).1) fun _ => gives_else
theorem next_recover (s : Up T) (r) : Gives (fun s' => s'.insts = s.insts ∧ ∀ R' ∈ s'.run, ∃ R ∈ s.run, R'.ms = R.ms)
    (Still.Keygen.recover p i s r) := by
  refine gives_any fun b => gives_bind (P := fun o => ∀ R' ∈ o, ∃ R ∈ s.run, R'.ms = R.ms) ?_ fun o u => ?_
  · unfold Still.Keygen.claim; split
    · rename_i R e
      have := (Option.filter_eq_some_iff.1 e).1
      repeat' first
        | with_reducible first
          | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
        | dsimp only | split
      all_goals exact fun _ e => ⟨R, this, by cases e; rfl⟩
    · exact gives_pure fun _ e => nomatch e
  · cases o
    · exact gives_any fun _ => gives_map fun _ => ⟨rfl, fun R e => ⟨R, e, rfl⟩⟩
    · exact gives_pure ⟨rfl, u⟩
end Rime.Estimates.Repair.Costs
