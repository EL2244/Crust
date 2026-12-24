import Rime.Mldsa87.Proof.Costs.AskBase
import Rime.Mldsa87.Proof.Costs.AskUp
open Rime.Mldsa87.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Mldsa87.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shape
variable {G : Setting} {T : Signer G} {α : Type} {a : Keygen.Op T → Bool} {g k : ℕ} {C' : PieceSet G} {ld : Party G} {p : Description G} {i : Party G} {m : ℕ}
def stage : Option (Run G) → ℕ | none => 0 | some (.four ..) => 1 | some (.three ..) => 2 | some (.two ..) => 3 | some (.one ..) => 4
def spend (G : Setting) (g k : ℕ) : Run G → ℕ | .two .. => G.n * g | .three .. => G.n * g + (G.n - 1) * k | _ => 0
theorem few_on (h : Quiet a) (hg : Ids a g) (ht : ∀ j V ct, (a (.take i j V ct)).toNat ≤ k) (R x r) :
    Shape.Few a (spend G g k x) (onRun (T := T) C' ld p i m R x r) := by
  cases x <;> cases r <;> first | exact few_fail | exact few_onTwo h hg .. | exact few_onThree h hg ht .. | exact zero_onFour h ..
theorem step_forms (s : Up T) (x r) (P : W T (Message G × Option (Run G) × Option (Keygen.Run G)) → Prop)
    (one : ∀ u v mine e (b : Prop), x = .one u v mine → P (do
      keep b; let x ← replyOne p i m s mine e; pure (.two (x.1, x.2.1), some (.two 0 0 x.2.2.1 e (x.1, x.2.1)), x.2.2.2)))
    (ours : ∀ R ∈ s.run, R.ms i = m → P ((fun x => (x.1, x.2.1, some x.2.2)) <$> onRun C' ld p i m R x r))
    (three : ∀ u v w V₂ e₁ rho sid k mine e parcel, x = .three u v w V₂ e₁ rho sid k mine →
      P ((fun x => (x.1, x.2, s.run)) <$> replyThree p i m V₂ e₁ rho sid k mine e parcel))
    (off : P ((fun x => (x.1, x.2, s.run)) <$> text i m (x.step p 0 i r))) (other : ∀ q, P q → P (q <|> quit)) :
    P (Keygen.step C' ld p i m s x r) := by
  unfold Keygen.step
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
theorem few_step' (h : Quiet a) (hg : Ids a g) (hd : ∀ ct, (a (.dec m ct)).toNat ≤ k) (s : Up T)
    (ht : ∀ R ∈ s.run, R.ms i = m → ∀ j V ct, (a (.take i j V ct)).toNat ≤ k) (x r) :
    Shape.Few a (spend G g k x) (Keygen.step C' ld p i m s x r) :=
  step_forms s x r _ (fun _ _ _ _ _ _ => few_then (zero_keep h _) fun _ => few_then (zero_one h ..) fun _ => trivial)
    (fun R e e' => few_map (few_on h hg (ht R e e') ..))
    (fun _ _ _ _ _ _ _ _ _ _ _ e => few_map ((few_three h hd ..).mono (by rw [e]; exact Nat.le_add_left ..)))
    (few_map ((zero_text h).mono (Nat.zero_le _))) fun _ u => few_else u (zero_quit h)
theorem gives_text {P : α → Prop} {q : Y T α} (h : Gives P q) : Gives P (text i m q) := leaves_through h _
theorem gives_quit {P : α → Prop} : Gives P (quit : W T α) := fun _ _ e => nomatch e
theorem gives_else {P : α → Prop} {q : W T α} (h : Gives P q) : Gives P (q <|> quit) :=
  Hop.leaves_bind (p := q.run) h fun | some _, u => u | none, _ => gives_quit
theorem next_text (x : Run G) (r) : Gives (fun o => stage o.2 < stage (some x)) (Run.step (T := T) p 0 i x r) := by
  cases x <;> cases r <;> simp only [Run.step]
  all_goals
    repeat' first
      | with_reducible first
        | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
      | dsimp only | split
  all_goals simp [stage]
theorem next_on (R : Keygen.Run G) (x : Run G) (r) :
    Gives (fun o => stage o.2.1 < stage (some x) ∧ o.2.2.ms = R.ms) (onRun (T := T) C' ld p i m R x r) := by
  cases x <;> cases r <;> simp only [onRun]
  all_goals
    repeat' first
      | with_reducible first
        | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
      | dsimp only | split
  all_goals simp [stage]
theorem next_three (b c d e f x y z) : Gives (fun o => stage o.2 < 2) (replyThree (T := T) p i m b c d e f x y z) := by
  unfold replyThree
  refine gives_any fun _ => gives_any fun _ => gives_any fun _ => gives_text ?_
  repeat' first
    | with_reducible first
      | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
    | dsimp only | split
  all_goals simp [stage]
theorem step_cases (s : Up T) (x r) (P : W T (Message G × Option (Run G) × Option (Keygen.Run G)) → Prop)
    (one : ∀ mine e (b : Prop), stage (some x) = 4 → P (do
      keep b; let x ← replyOne p i m s mine e; pure (.two (x.1, x.2.1), some (.two 0 0 x.2.2.1 e (x.1, x.2.1)), x.2.2.2)))
    (rest : ∀ q, Gives (fun o => stage o.2.1 < stage (some x) ∧ ∀ R' ∈ o.2.2, ∃ R ∈ s.run, R'.ms = R.ms) q → P q)
    (other : ∀ q, P q → P (q <|> quit)) : P (Keygen.step C' ld p i m s x r) :=
  step_forms s x r P (fun _ _ _ _ _ e => one _ _ _ (by rw [e]; rfl))
    (fun R e _ => rest _ (gives_over (next_on R x r) fun o u => ⟨u.1, fun R' e' => ⟨R, e, by cases e'; exact u.2⟩⟩))
    (fun _ _ _ _ _ _ _ _ _ _ _ e => rest _ (gives_over (next_three _ _ _ _ _ _ _ _) fun o u => ⟨by rw [e]; exact u, fun R' e' => ⟨R', e', rfl⟩⟩))
    (rest _ (gives_over (gives_text (next_text x r)) fun o u => ⟨u, fun R' e' => ⟨R', e', rfl⟩⟩)) other
theorem next_step (s : Up T) (x r) : Gives (fun o => stage o.2.1 < stage (some x)) (Keygen.step C' ld p i m s x r) :=
  step_cases s x r _ (fun _ _ _ e => gives_any fun _ => gives_any fun _ => gives_pure (by rw [e]; simp [stage]))
    (fun _ u => leaves_imp u fun _ v o e => (v o e).1) fun _ => gives_else
theorem next_recover (s : Up T) (r) : Gives (fun s' => s'.insts = s.insts ∧ ∀ R' ∈ s'.run, ∃ R ∈ s.run, R'.ms = R.ms)
    (Keygen.recover p i s r) := by
  refine gives_any fun b => gives_bind (P := fun o => ∀ R' ∈ o, ∃ R ∈ s.run, R'.ms = R.ms) ?_ fun o u => ?_
  · unfold claim; split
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
end Rime.Mldsa87.Costs
