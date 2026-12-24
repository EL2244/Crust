import Refine.MoulinHelped.Join.LinkedOpen
import Refine.MoulinHelped.Join.SettleReply
open MoulinHelped
noncomputable section
namespace Refine.Helped.Cored
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg
variable {G : Setup} {k : Kit G} {X : Tables} {ch : Pick}

theorem reply_lets (l : Link G) {e} (he : l.runBelow = .inl e) (c common private') : Lets k X ch (l.reply k c common private') := by
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have rest (w x bad) : Lets k X ch (wRest k l common (replyOwe c) w x bad) := by
    have post (l₁ : Link G) (r) (h : l₁.runBelow = l.runBelow) : Lets k X ch (replyPost c l.task l₁ x r bad) := by
      unfold replyPost
      refine lt_bind (lt_down _) fun _ => lt_bind (lt_down _ fun ⟨_, u⟩ => by rw [h, he] at u; cases u) fun _ =>
        lt_bind (lt_down _) fun _ => ?_
      dsimp only
      split
      exacts [lt_bind lt_modify fun _ => lt_put _ _ _, lt_bind (lv_pure trivial) fun _ => lt_put _ _ _]
    have owe (l₁ : Link G) (r) (h : l₁.runBelow = l.runBelow) : Lets k X ch (replyOwe c l.task l₁ x r bad) := fun w b f => by
      obtain ⟨_, _, _, u⟩ := owe_run k X ch w b f c l.task l₁ x r bad
      rw [u]; exact post _ r (by exact h) w b f
    rw [wRest_eq]
    exact lt_bind (by split; exacts [lt_hash _ _, lv_pure trivial]) fun _ => lt_bind (lt_facts _ _ _ _) fun _ => lt_bind (lt_hash _ _) fun _ =>
      lv_bind (V := fun l₁ => l₁.runBelow = l.runBelow) (by split; exacts [lv_keyed _ _ _, lv_pure rfl]) fun _ h =>
        lt_bind (by split; exacts [lt_down _ id, lv_pure trivial]) fun _ => owe _ _ h
  refine lt_bind lt_get fun _ => lt_bind (lt_need _) fun _ => lt_bind lt_modify fun _ => ?_
  split
  · split
    · exact lt_bind (lt_entry _ _ _) fun _ => lt_bind (lt_need _) fun _ => lt_bind (lt_spoiled _ _) fun _ => rest _ _ _
    · exact lt_bind (lt_spoiled _ _) fun _ => rest _ _ _
  · exact lv_fail
theorem act_lets (x : ByteMove G) (hx : ¬ x matches .reply ..) : Lets k X ch (act k x) := by
  cases x
  case reply => exact absurd rfl hx
  case start => exact opening_lets _ _
  case outside h ct y i j lo hi =>
    cases y <;> simp only [act, Sum.elim] <;> repeat' first
      | with_reducible refine lt_bind ?_ fun _ => ?_ | with_reducible refine lt_mapM fun _ => ?_
      | with_reducible exact lv_fail | with_reducible exact lv_pure trivial | with_reducible exact lt_put _ _ _
      | with_reducible exact lt_hash _ _ | with_reducible exact lt_need _ | with_reducible exact lt_keyHash _
      | with_reducible refine lt_down _ ?_ | with_reducible exact lt_get | with_reducible exact lt_set _
      | with_reducible exact lt_modify | with_reducible refine lt_map _ ?_ | split | exact id
  all_goals
    simp only [act]
    repeat' first
      | with_reducible refine lt_bind ?_ fun _ => ?_ | with_reducible refine lt_mapM fun _ => ?_
      | with_reducible exact lv_fail | with_reducible exact lv_pure trivial | with_reducible exact lt_put _ _ _
      | with_reducible exact lt_hash _ _ | with_reducible exact lt_need _ | with_reducible exact lt_keyHash _
      | with_reducible refine lt_down _ ?_ | with_reducible exact lt_get | with_reducible exact lt_set _
      | with_reducible exact lt_modify | with_reducible refine lt_map _ ?_ | split | exact id

theorem wire_same (s : OnState G) (x : ByteMove G) (f : Feed) (h : ¬ LateReply s x) :
    (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1.2.1.2.stored = s.1.2.2.2.stored := by
  have keep {α} {p : Prog (Vault G) Vault.Reply α} (hp : Asks (¬ LateStep ·) p) :
      (runC ch (vaultAt k X ch) p (s.1.2.2, s.2) f).2.1.1.2.stored = s.1.2.2.2.stored :=
    hp.keeps (I := fun b : Under G => b.1.2.stored = s.1.2.2.2.stored) (ans := vaultAt k X ch)
      (fun v b f a i => ((lt_down (k := k) (X := X) (ch := ch) v a s.1.1 b f).1).trans i) _ f rfl
  cases x
  case ora => exact keep (.ask id fun _ => .ret)
  case fn g =>
    refine keep (Asks.map ?_ _)
    cases g
    case g => exact .ask id fun _ => by split; exacts [.ask id fun _ => .ret, .ret]
    all_goals exact .ask id fun _ => .ret
  case reply c common private' =>
    rcases hl : s.1.1.links[c]? with _ | l
    · show (runW k X ch (act k (.reply c common private')) s.1.1 _ f).2.1.1.2.stored = _
      simp only [act]
      rw [runW_bind, runW_get]; simp only [hl]; rfl
    · rw [wire_reply k X ch c common private' s.1.1 _ f l hl]
      rcases e : l.runBelow with e' | e'
      · exact (reply_lets l e c common private' _ _ _).1
      · exact absurd ⟨l, e', hl, e⟩ h
  all_goals exact (act_lets _ (by simp) s.1.1 (s.1.2.2, s.2) f).1
end Refine.Helped.Cored
