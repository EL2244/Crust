import MoulinMajority.Sealed.Identify.Proof.SureLate
import MoulinMajority.Sealed.Identify.Ends
/-! # The points that a process holds after the commit point never change -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
theorem send_own {O Q : Type} {R : Q → Type} (g : (x : Need G) → x.Ans) (t late) (a : Run G O O Q R β) (p) : (eval g (Sessions.send t late a p)).2.own = a.own := by
  cases p
  case send => unfold Sessions.send; dsimp only; split <;> simp only [eval_bind, eval_pure]
  all_goals rfl
/-- The load of the memory a holds the points o. -/
def Has (o : OutputShares) (a : Memory G) : Prop := ∃ b, a.phases 0 = some b ∧ b.own = o
theorem step_has (g : (x : Need G) → x.Ans) (level i l cn) {a : Memory G} {o} (same : Has o a) (k x) : Has o (eval g (Sessions.step (V := V) level i l cn a k x)).2 := by
  obtain ⟨b, hb, rfl⟩ := id same
  unfold Sessions.step
  split
  · unfold Sessions.begin
    refine iteInduction (motive := fun p => Has b.own (eval g p : Out G × Memory G).2) (fun _ => ?_) fun _ => same
    simp only [eval_bind, eval_pure]; exact same
  · rw [hb]
    dsimp only [Option.elim]; unfold Sessions.sign
    split
    · split
      · simp only [eval_bind, eval_pure]
        unfold Has; dsimp only; rw [update_of_ne (Nat.succ_ne_zero _).symm, update_self]; exact ⟨_, rfl, rfl⟩
      · exact same
    · exact same
  · rename_i k _ _ _ _ _ _ _ _
    split
    · exact same
    split
    · rename_i b' e
      unfold Sessions.replyAfter; rw [eval_bind]
      split
      swap
      · exact same
      rename_i y _
      simp only [eval_bind, eval_pure]
      by_cases k0 : k = 0
      · subst k0
        cases hb.symm.trans e
        unfold Has; dsimp only; rw [update_self]
        refine ⟨_, rfl, ?_⟩
        rcases y with y | y
        · rfl
        · dsimp only [Sum.elim]; rw [eval_proceed, send_own]
      · exact ⟨b, (update_of_ne (Ne.symm k0) ..).trans hb, rfl⟩
    split
    · rename_i e k0; subst k0; rw [hb] at e; cases e
    · exact same
  · exact same
  · exact same
theorem take_has (g : (x : Want G) → x.Ans) {l armed x y o} {a b : Proc G} (same : Has o a.memory) (e : eval g (a.take j D l armed x) = some (y, b)) : Has o b.memory := by
  have inner (a' : Proc G) (u : Has o a'.memory) (cn old new k x) : Has o (eval g (a'.inner j D l cn old new k x)).2 := by
    unfold Proc.inner; rw [eval_via]; exact step_has _ _ _ _ _ u _ _
  unfold Proc.take at e
  split at e
  · cases e
  cases x <;> dsimp only at e
  · split at e
    swap; · cases e
    unfold Proc.begin at e; rw [eval_bind] at e
    split at e
    · cases e; exact same
    · simp only [eval_bind, eval_pure] at e; cases e; exact inner _ (by exact same) ..
  · split at e
    swap; · cases e
    unfold Proc.reply at e; dsimp only at e; rw [eval_bind] at e
    split at e
    · cases e; exact same
    have tail (q : Steps G Bool) (f : Bool → Steps G (Option (Word G × Proc G))) (hf : ∀ v, eval g (f v) = some (y, b) → Has o b.memory) :
        eval g (q >>= f) = some (y, b) → Has o b.memory := fun v => hf _ (eval_bind .. ▸ v)
    split at e <;> refine tail _ _ (fun v e => ?_) e <;> split at e
    any_goals (cases e; exact same)
    all_goals
      simp only [eval_bind] at e
      split at e
      · simp only [eval_bind, eval_pure] at e; cases e; exact inner _ same ..
      · cases e; exact inner _ same ..
      · split at e <;> cases e <;> exact inner _ same ..
  · split at e
    swap; · cases e
    unfold Proc.handed at e; dsimp only at e; rw [eval_bind] at e; cases e; exact same
  · split at e
    swap; · cases e
    unfold Proc.stop at e; split at e
    · cases e
    · simp only [eval_bind] at e; cases e; exact same
  · split at e
    swap; · cases e
    unfold Proc.sign at e; split at e
    swap; · cases e
    simp only [eval_bind, eval_pure] at e
    split at e <;> cases e
    exact inner _ same ..
  · unfold Proc.online at e; split at e
    swap; · cases e
    split at e
    swap; · cases e
    simp only [eval_bind, eval_pure] at e; cases e
    exact inner _ same ..
/-- The processes c of the honest signers hold the points o. -/
def Owns (t : Task G) (c : Party G → ℕ) (o : Party G → OutputShares) (z : St D) : Prop := ∀ j ∈ t.signers \ G.corrupt, ∃ a, proc z j (c j) = some a ∧ Has (o j) a.memory
theorem owns_steady {g : Table G} {o} : Steady g (Owns (D := D) t c o) := by
  refine ⟨fun x z b j hj => ?_, fun _ _ b => b⟩
  obtain ⟨a, ha, u⟩ := b j hj
  by_cases n : ∀ run y, x ≠ .step j run (.inr (.give (c j) y))
  · exact ⟨a, does_keeps ha n, u⟩
  obtain e | ⟨i, run, y, rfl, -, e⟩ := does_cases (o := g) x z <;> rw [e]
  · exact ⟨a, ha, u⟩
  push Not at n
  obtain ⟨run', y', n⟩ := n
  cases n
  unfold proc at ha ⊢
  simp only [update_self, stepAt, Desk.step, ha, eval_bind]
  cases e' : eval (wants g j (z.1.state j).1) (a.take j D (z.1.state j).1.1 (z.1.state j).2.armed y') with
  | none => exact ⟨a, ha, u⟩
  | some r => exact ⟨_, update_self .., take_has (b := r.2) _ u e'⟩
theorem Owns.whole {o} (u : Owns t c o z) : whole (fun i => (z.1.state i).2) t c = secretOf t.afterCommit.parties t.afterCommit.f o := by
  rw [Task.after_old, Task.after_f]
  refine funext fun x => total_congr fun j hj => ?_
  obtain ⟨a, ha, b, hb, e⟩ := u j hj
  rw [show (z.1.state j).2.procs (c j) = some a from ha, Option.bind_some, hb, Option.elim_some, e]
end MoulinMajority.Sealed.Identify.Sure
