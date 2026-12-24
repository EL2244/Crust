import MoulinHelped.Witness.Controls.RunFitWalk
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def Alike {G : Setup} {β : Type} : PreCommit G β → PreCommit G β → Prop
  | .done a, .done a' => a = a'
  | .fail, .fail => True
  | .send m k, .send m' k' => m.echo = m'.echo ∧ m.spread = false ∧ m'.spread = false ∧ m.step = m'.step ∧
      ∀ r l, Alike (k r l) (k' r l)
  | _, _ => False

section
variable {G : Setup} {α β : Type}

theorem alike_bind {p p' : PreCommit G α} {f f' : α → PreCommit G β} (hp : Alike p p') (hf : ∀ a, Alike (f a) (f' a)) :
    Alike (p >>= f) (p' >>= f') := by
  induction p generalizing p' with
  | done a => cases p' with
    | done a' => rw [Alike] at hp; subst hp; exact hf a
    | _ => exact absurd hp (by simp [Alike])
  | fail => cases p' with
    | fail => exact trivial
    | _ => exact absurd hp (by simp [Alike])
  | send m k ih => cases p' with
    | send m' k' =>
      show Alike (PartySteps.send m fun r l => (k r l).bind f) (PartySteps.send m' fun r l => (k' r l).bind f')
      rw [Alike] at hp ⊢
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun r l => ih r l (hp.2.2.2.2 r l)⟩
    | _ => exact absurd hp (by simp [Alike])
  | ask x k ih => exact x.elim

theorem alike_pure (a : α) : Alike (pure a : PreCommit G α) (pure a) := rfl
theorem alike_flight (m m' : Outgoing G (PartyState G)) (he : m.echo = m'.echo) (hs : m.spread = false) (hs' : m'.spread = false)
    (ht : m.step = m'.step) : Alike (exchange m : PreCommit G _) (exchange m') := by
  unfold exchange; rw [Alike]; exact ⟨he, hs, hs', ht, fun _ _ => rfl⟩
theorem alike_require (p : Prop) : Alike (require p : PreCommit G Unit) (require p) := by
  unfold require; split_ifs <;> first | exact rfl | exact trivial
theorem alike_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : Alike (fitted s f l : PreCommit G _) (fitted s f l) := by
  unfold fitted; cases fit G.point s f l <;> first | exact rfl | exact trivial
end

theorem alike_checkF {G : Setup} (fit : Bool) (P : Plan) (t : Task G) (i i' : Party G) (l : List OpenedRelation) (n : ℕ) :
    Alike (checkF fit P t i l n) (checkF fit P t i' l n) := by
  cases fit <;>
  · unfold checkF openCoin foldRound listing
    dsimp only
    repeat' first
      | exact alike_pure _
      | exact alike_require _
      | exact alike_fitted _ _ _
      | (apply alike_flight <;> rfl)
      | apply alike_bind
      | intro _
      | (simp only [Bool.false_eq_true, if_false, if_true])

theorem alike_member (j j' : Party G3) : Alike (noFit P0 t3 j) (noFit P0 t3 j') := by
  unfold noFit memberC engineC
  dsimp only
  repeat' first
    | exact alike_pure _
    | exact alike_require _
    | exact alike_checkF _ _ _ _ _ _ _
    | (apply alike_flight <;> rfl)
    | exact rfl
    | apply alike_bind
    | intro _
    | (simp only [if_true, if_false, t3, Task.receivers, if_pos])

theorem alike_feed {f f' : PreCommit G3 (PrepResult G3)} (h : Alike f f') (r : Broadcast G3) (l : Party G3 → Vals) :
    Alike (feed f r l) (feed f' r l) := by
  cases f <;> cases f' <;> first | exact h.2.2.2.2 r l | exact h | exact absurd h (by simp [Alike])

theorem alike_walk (T : Table G3) : ∀ n (j j' : Party G3), Alike (walkFlows T n j) (walkFlows T n j')
  | 0, j, j' => alike_member j j'
  | n + 1, j, j' => alike_feed (alike_walk T n j j') _ _

theorem echo_same' (T : Table G3) {n : ℕ} {j j' : Party G3} {s s' : Outgoing G3 (PartyState G3)} {k k'}
    (h : walkFlows T n j = .send s k) (h' : walkFlows T n j' = .send s' k') : s.echo = s'.echo ∧ s.spread = false := by
  have ha := alike_walk T n j j'
  rw [h, h'] at ha
  exact ⟨ha.1, ha.2.1⟩
end MoulinHelped.Ablation.Game.Fit
