import Refine.MoulinMajority.Join.SettleHelp
import Refine.MoulinMajority.Join.SettlePost
import Refine.MoulinMajority.Join.SettleReply
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

theorem replyTail_other (c : ℕ) (t : MoulinMajority.Task G) (l : Link G) (r : Broadcast G) (said : Response G) (hs : ∀ B, said ≠ .sent B)
    (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    (Msg.runW k X ch (replyTail c t l r (b.1.2.runs.map (·.log.head?.elim .other (·.1.step)), b.1.2.stored.map fun y => (y.1, y.2.1))
      said) w b f).1.1 = some (match said with | .complaint j => le 1 (l.task.number j) | _ => []) := by
  unfold replyTail
  simp only [Msg.runW_bind]
  rw [runW_down, vaultAt_look]
  simp only [lt_self_iff_false, if_false, ↓reduceIte]
  rw [runW_put_other k X ch _ c said hs]
  rfl

/-- After a step that sends nothing, the wire closes the link. -/
theorem replyTail_other_closed (c : ℕ) (t : MoulinMajority.Task G) (l : Link G) (r : Broadcast G) (said : Response G) (hs : ∀ B, said ≠ .sent B)
    (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    ShutAt c (Msg.runW k X ch (replyTail c t l r (b.1.2.runs.map (·.log.head?.elim .other (·.1.step)), b.1.2.stored.map fun y => (y.1, y.2.1))
      said) w b f).1.2 := by
  unfold replyTail
  simp only [Msg.runW_bind]
  rw [runW_down, vaultAt_look]
  simp only [lt_self_iff_false, if_false, ↓reduceIte]
  rw [runW_put_other k X ch _ c said hs]
  exact closed_of_set _ _ _ _ rfl rfl
end Refine.Moulin
