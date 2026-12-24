import MoulinMajority.Proof.KeyConsistency.AboveLost
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
variable {G : Setup}
namespace Key.SW

theorem settle_sinks_up0 (g : Oracles) (w : World G) (c a) (F : PreCommit G (PrepResult G)) :
    Sinks (w.settle (mode' Task.plan (later G g) true World.ideal0 G.maxRuns) c a F) := by
  cases F with
  | done κ =>
    rw [settle_done]
    rcases hI : a.transcript.sid with _ | I
    · rw [pass_none _ _ (by exact hI)]; exact .pure _
    rw [pass_eq _ _ (by exact hI)]
    refine .bind (.ite (.pure _) (.map _ (.ite (fun s _ r hr => ?_) (.ite (.pick _) (.pure _))))) fun w' =>
      .map _ (enter_sinks g _)
    rw [show r = (0, (later G g).lose s) from (PMF.mem_support_pure_iff _ _).1 hr]
    rfl
  | ask x _ => exact x.elim
  | _ => exact .pure _
theorem answer_sinks_up0 (g : Oracles) (x : Move G) (w : World G) :
    Sinks (answer Task.plan (mode' Task.plan (later G g) true World.ideal0 G.maxRuns) x w) := by
  cases x
  case online y => exact .map _ (after_sinks g y)
  case look => exact .pure _
  case abort c => rw [answer_stop]; exact .pure _
  case start j t =>
    rw [answer_start]
    refine .bind (fun s h r hr => ?_) fun _ => .pure _
    rw [show r = ((later G g).takes t j s, s) from (PMF.mem_support_pure_iff _ _).1 hr]
    exact h
  case reply c r p =>
    rcases hh : w.hears c r p with _ | y | F
    · rw [answer_reply_none _ _ _ hh]; exact .pure _
    · obtain ⟨b, hb⟩ := hears_inl hh
      rw [answer_reply_word _ _ _ hb hh]; exact .pure _
    obtain ⟨b, hb, -⟩ := hears_inr.1 hh
    rw [answer_reply _ _ _ hb hh]
    refine .bind ?_ fun w₁ => .bind (.ite (.pick _) (.pure _)) fun _ => settle_sinks_up0 g _ _ _ _
    unfold World.drawn
    split
    · exact .ite (.pure _) (.map _ (.pick _))
    · exact .pure _
theorem upLost0 (g : Oracles) (x : Move G) (z : Upst G) (hz : z.2.2 = true) : ∀ r ∈ (upStep0 g x z).support, r.2.2.2 = true :=
  fun r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact answer_sinks_up0 g x z.1 z.2 hz y hy

end Key.SW
end MoulinMajority
