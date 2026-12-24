import MoulinMajority.Proof.Invariants.Take
import MoulinMajority.Proof.KeyConsistency.AboveFam
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
variable {G : Setup}
namespace Key
variable {U : Above G} {β γ : Type}

def Sinks (x : Laws U β) : Prop := ∀ s, U.Lost s → ∀ r ∈ (x.run s).support, U.Lost r.2
theorem Sinks.pure (b : β) : Sinks (Pure.pure b : Laws U β) := fun s h r hr => by
  rw [show (Pure.pure b : Laws U β).run s = PMF.pure (b, s) from rfl, PMF.mem_support_pure_iff] at hr
  rwa [hr]
theorem Sinks.bind {x : Laws U β} {f : β → Laws U γ} (hx : Sinks x) (hf : ∀ b, Sinks (f b)) : Sinks (x >>= f) :=
  fun s h r hr => by
    rw [StateT.run_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact hf y.1 y.2 (hx s h y hy) r hr
theorem Sinks.map {x : Laws U β} (f : β → γ) (hx : Sinks x) : Sinks (f <$> x) := by
  rw [← bind_pure_comp]; exact hx.bind fun _ => .pure _
theorem Sinks.ite {c : Prop} [Decidable c] {x y : Laws U β} (hx : Sinks x) (hy : Sinks y) : Sinks (if c then x else y) := by
  split_ifs; exacts [hx, hy]
theorem Sinks.pick (q : PMF β) : Sinks (U.pick q) := fun s h r hr => by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h

theorem enter_sinks (g : Oracles) (e : Entry G) : Sinks (U := later G g) ((later G g).enter e) := fun s h r hr => by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h
theorem after_sinks (g : Oracles) (x : OnlineMove G) : Sinks (U := later G g) ((later G g).after x) := fun s h r hr => by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h

theorem settle_sinks_up (g : Oracles) (aim : Aim G) (w : World G) (c a) (F : PreCommit G (PrepResult G)) :
    Sinks (w.settle (mode' Task.plan (later G g) true aim G.maxRuns) c a F) := by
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

theorem answer_sinks_up (g : Oracles) (aim : Aim G) (x : Move G) (w : World G) :
    Sinks (answer Task.plan (mode' Task.plan (later G g) true aim G.maxRuns) x w) := by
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
    refine .bind ?_ fun w₁ => .bind (.ite (.pick _) (.pure _)) fun _ => settle_sinks_up g aim _ _ _ _
    unfold World.drawn
    split
    · exact .ite (.pure _) (.map _ (.pick _))
    · exact .pure _

end Key

theorem upLost (g : Oracles) : UpLost G g := fun x z hz r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact Key.answer_sinks_up g World.ideal x z.1 z.2 hz y hy
end MoulinMajority
