-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.AfterLost`.
import MoulinMajority.Adaptive.Static.Proof.Redraw.AfterTurn
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Later
open Classical Finset Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {α β γ : Type} {pay : Pay U α} {n k : ℕ} {ω : Draw G}

def Sinks (x : Laws U β) : Prop := ∀ s, U.Lost s → ∀ r ∈ (x.run s).support, U.Lost r.2
theorem Sinks.pure (b : β) : Sinks (Pure.pure b : Laws U β) := fun s h r hr => by
  rw [show (Pure.pure b : Laws U β).run s = PMF.pure (b, s) from rfl, PMF.mem_support_pure_iff] at hr
  rwa [hr]
theorem Sinks.bind {x : Laws U β} {f : β → Laws U γ} (hx : Sinks x) (hf : ∀ b, Sinks (f b)) : Sinks (x >>= f) := fun s h r hr => by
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
variable (hU : U.Ok pay)
include hU
theorem settle_sinks (w : World G) (c a) (F : PreCommit G (PrepResult G)) : Sinks (w.settle (on ρ U n k ω) c a F) := by
  cases F with
  | done κ =>
    rw [settle_done]
    rcases hI : a.transcript.sid with _ | I
    · rw [pass_none _ _ (by exact hI)]; exact .pure _
    rw [pass_eq _ _ (by exact hI)]
    refine .bind (.ite (.pure _) (.map _ (.ite (fun s _ r hr => ?_) (.ite (.pick _) (.pure _))))) fun w' =>
      .map _ fun s h r hr => hU.lost.2.2.1 _ s h r hr
    rw [show r = (0, U.lose s) from (PMF.mem_support_pure_iff _ _).1 hr]
    exact hU.lost.1 s
  | ask x _ => exact x.elim
  | _ => exact .pure _
theorem answer_sinks (x : Move G) (w : World G) : Sinks (answer ρ (on ρ U n k ω) x w) := by
  cases x
  case online y => exact .map _ fun s h r hr => hU.lost.2.2.2 y s h r hr
  case look => exact .pure _
  case abort c => rw [answer_stop]; exact .pure _
  case start j t =>
    rw [answer_start]
    refine .bind (fun s h r hr => ?_) fun _ => .pure _
    rw [show r = (U.takes t j s, s) from (PMF.mem_support_pure_iff _ _).1 hr]
    exact h
  case reply c r p =>
    rcases hh : w.hears c r p with _ | y | F
    · rw [answer_reply_none _ _ _ hh]; exact .pure _
    · obtain ⟨b, hb⟩ := hears_inl hh
      rw [answer_reply_word _ _ _ hb hh]; exact .pure _
    obtain ⟨b, hb, -⟩ := hears_inr.1 hh
    rw [answer_reply _ _ _ hb hh]
    refine .bind ?_ fun w₁ => .bind (.ite (.ite (.pure _) (.pick _)) (.pure _)) fun _ => settle_sinks hU _ _ _ _
    unfold World.drawn
    split
    · exact .ite (.pure _) (.map _ (.ite (.pure _) (.pick _)))
    · exact .pure _
theorem valOn_lost (A : Prog (Move G) Move.Reply α) : ∀ (w : World G) s, U.Lost s → valOn ρ k pay (firstOf ρ U n) ω A (w, s) = 0 := by
  unfold valOn
  induction A with
  | ret a => exact fun w s h => (val_ret ..).trans (hU.lost.2.1 a s h)
  | draw q f ih => exact fun w s h => by rw [val_draw]; simp [ih _ w s h, avg]
  | ask x f ih =>
    intro w s h; rw [val_ask]
    refine le_antisymm ((avg_le_avg fun r hr => ?_).trans (avg_const _ 0).le) zero_le
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (ih _ _ _ (answer_sinks hU x w s h y hy)).le
end MoulinMajority.Adaptive.Later
