import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreCaps
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreMoves
/-! # On each path of the game over the tables, the runs name the attempts that the log of openings counts -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Adaptive.Approvals (Does early late)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Approvals.Core (μ₀ Idle RunOk Entered view at_next at_wave at_settleE ok_set)
variable {G : Setup} {α β γ : Type} {g : Fix G}

theorem at_down {P : α → Prop} {p : X α} (h : Linking.Mch.At (ora g) P p) : Linking.Mch.At g P (down p) := fun r m => h r (by let _ := Bad.of (G := G) ∅; rwa [fixed_down] at m)
theorem then_low {p : StateT (State G) (Low G) β} {f : β → StateT (State G) (Low G) γ} {s} {P : β × State G → Prop} {U : γ × State G → Prop}
    (h : Linking.Mch.At g P (p s)) (h' : ∀ a s', P (a, s') → Linking.Mch.At g U (f a s')) : Linking.Mch.At g U ((p >>= f) s) := at_bind h fun r u => h' r.1 r.2 u
theorem openedBy_append (F : Finset (Party G)) (l l' : Entries G) : openedBy F (l ++ l') = openedBy F l + openedBy F l' := by
  simp only [openedBy, List.filter_append, List.map_append, List.sum_append]
section
variable [Bad]
theorem open_low (c ts m) (s : State G) : State.open (lowHooks G) c ts m s = down (State.open realHooks c ts m s) := by
  rcases ha : s.runs[c]? with _ | a
  · simp only [State.open, ha]; rfl
  rcases hr : a.result with _ | _ | pool <;> simp only [State.open, ha, hr]
  · rfl
  · rfl
  split_ifs
  exacts [by rw [down_map, low_settle], rfl]
/-- The runs of fallen parties have ended, and the steps that wait open no session. -/
def Orderly (z : GameState G) : Prop := (∀ a ∈ z.1.runs, Idle a) ∧ ∀ a ∈ z.2.runs, RunOk a
theorem spent_entered {s s' : State G} {a} (h : Entered s a s') (F) : spentBy F s' = spentBy F s + cost F a := by
  rw [spentBy_eq, spentBy_eq]
  exact (congrArg (fun l => (l.map (cost F)).sum) h.view).trans (by rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton])
theorem fed_reply {w : World G} {s : State G} (h : Orderly (w, s)) (late u o e r p) :
    Linking.Mch.At g (fun y => Orderly (y.1.2, y.2) ∧ ∀ F, spentBy F s ≤ spentBy F y.2) (Adaptive.answer Task.plan (fed late u o) (.reply e r p) w s) := by
  rcases hh : w.hears e r p with _ | y
  · rw [answer_reply_none _ _ _ hh]; exact at_pure ⟨h, fun _ => le_rfl⟩
  obtain ⟨a, ha, wt⟩ := Approvals.Core.hears_some hh
  have st : a.party ∉ G.corrupt := fun c => wt (h.1 a (List.mem_of_getElem? ha) c)
  rcases y with x | k
  · rw [answer_reply_word _ _ _ ha hh]; exact at_pure ⟨⟨ok_set h.1 fun _ => rfl, h.2⟩, fun _ => le_rfl⟩
  rw [answer_reply _ _ _ ha hh]
  refine then_low (P := fun y => y.1.runs = w.runs ∧ y.2 = s) ?_ fun w₁ s₁ u => ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure ⟨rfl, rfl⟩
    dsimp only; split_ifs
    · exact at_pure ⟨rfl, rfl⟩
    refine at_map (U := fun y : World G × State G => y.1.runs = w.runs ∧ y.2 = s) (Linking.Mch.At.mono (P := (·.2 = s)) ?_ fun _ v => ⟨rfl, v⟩)
    simp only [fed]
    cases o.filter fun o => (u.listed.lookup o.1.rid).isSome <;> exact at_map (at_any fun _ => rfl)
  obtain ⟨e₁, rfl⟩ := u
  refine then_low (P := fun y => y.2 = s₁) ?_ fun v s₂ u => ?_
  · split_ifs
    swap; · exact at_pure rfl
    simp only [fed]
    cases o.filter fun o => (u.sown.lookup o.1).isSome <;> exact at_map (at_any fun _ => rfl)
  obtain rfl : s₂ = s₁ := u
  rw [fed_settle]
  refine at_down ((at_settleE _ (a := heard a r p v) (e₁ ▸ h.1) h.2 st).mono fun y ⟨_, u₂, u₃⟩ => ?_)
  rcases u₃ with u₃ | u₃
  exacts [⟨⟨u₂, u₃ ▸ h.2⟩, fun _ => u₃ ▸ le_rfl⟩, ⟨⟨u₂, u₃.1.runs⟩, fun F => spent_entered u₃.1 F ▸ Nat.le_add_right ..⟩]
theorem fed_move {z : GameState G} (h : Orderly z) (late u o) (x : Move G) :
    Linking.Mch.At g (fun y => Orderly y.2 ∧ ∀ F, spentBy F z.2 + openedBy F y.1.2 ≤ spentBy F y.2.2) (moveAt (lowHooks G) (fed late u o) x z) := by
  obtain ⟨w, s⟩ := z
  rcases x with ⟨j, t⟩ | ⟨e, r, p⟩ | e | _ | (y | ⟨e, r, p⟩ | ⟨e, ts, m⟩ | _)
  · refine at_map ?_
    rw [begin_eq]
    refine then_low (at_pure (P := (·.2 = s)) rfl) fun b s' u => ?_
    cases u
    split_ifs with c
    swap; · exact at_pure ⟨h, fun _ => le_rfl⟩
    refine at_pure ⟨⟨fun a m => (List.mem_append.1 m).elim (h.1 a) fun m => ?_, h.2⟩, fun _ => le_rfl⟩
    rw [List.mem_singleton.1 m]; exact fun u => ((mem_sdiff.1 c.2.1).2 u).elim
  · exact at_map (at_map (fed_reply h _ _ _ _ _ _))
  · refine at_map (at_map ?_)
    rw [answer_stop]
    rcases ha : w.runs[e]? with _ | a
    exacts [at_pure ⟨h, fun _ => le_rfl⟩, at_pure ⟨⟨ok_set h.1 fun _ => rfl, h.2⟩, fun _ => le_rfl⟩]
  · exact at_map (at_map (at_pure ⟨h, fun _ => le_rfl⟩))
  · exact at_map (at_map (at_map (at_map (at_any fun _ => ⟨h, fun _ => le_rfl⟩))))
  · refine at_map (at_map (at_map (p := State.answer (lowHooks G) (.next e r p) s) ?_))
    rw [low_answer]
    refine at_down ((at_next _ h.2 e r p).mono fun y u => ?_)
    rcases u with u | ⟨j, d, u₁, -, u₂, u₃, -⟩
    · exact ⟨⟨h.1, u ▸ h.2⟩, fun _ => u ▸ le_rfl⟩
    refine ⟨⟨h.1, u₃⟩, fun F => ?_⟩
    have := sum_set (f := cost F) (b := (j, ⟨d.task, r :: d.past⟩)) u₁
    rw [cost_cons, ← u₂] at this
    show spentBy F s + 0 ≤ spentBy F y.2
    rw [spentBy_eq, spentBy_eq]; unfold view at this; dsimp only at this; omega
  · refine at_map ?_
    rw [open_low]
    refine at_down ((at_wave _ h.2 e ts m).mono fun y u => ?_)
    rcases u with ⟨u, u'⟩ | ⟨j, S, key, K, past, mu, -, -, -, en, -, u⟩
    · exact ⟨⟨h.1, u' ▸ h.2⟩, fun _ => by rw [u, u']; exact le_rfl⟩
    refine ⟨⟨h.1, en.runs⟩, fun F => ?_⟩
    rw [u, spent_entered en F, cost_cons (d := ⟨.batch S key K, past⟩)]
    refine Nat.add_le_add_left (le_trans ?_ (Nat.le_add_left ..)) _
    simp only [openedBy, List.filter_cons, decide_eq_true_eq, show Batched (.batch S key K : Task G) from ⟨S, key, K, rfl⟩, true_and]
    split_ifs <;> simp
  · exact at_map (at_map (at_map (at_pure ⟨h, fun _ => le_rfl⟩)))
end
/-- What holds on each path, whoever calls. -/
structure Tallied (z : Stand G) : Prop where (tally : Tally z) (runs : @Orderly G (Bad.of z.fallen) (z.w, z.s)) (once : z.falls.Nodup) (bears : G.Bears z.fallen)
theorem tallied_init : Tallied (Stand.init : Stand G) := ⟨fun _ => Nat.zero_le _, ⟨nofun, nofun⟩, orderly_init.1, orderly_init.2⟩
theorem Tallied.fall {z : Stand G} (h : Tallied z) {j} (may : z.May j) : Tallied (z.without j) := by
  have := orderly_without (z' := z) ⟨h.once, h.bears⟩ may rfl
  refine ⟨fun F => (h.tally F).trans_eq ?_, ⟨fun a m => ?_, fun a m => ?_⟩, this.1, this.2⟩
  · rw [spentBy_eq, spentBy_eq]; exact congrArg (fun l => (l.map (cost F)).sum) late_without.symm
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    intro c
    rw [corrupt_of, Stand.fallen_without, mem_insert] at c
    dsimp only at c ⊢
    split_ifs with u
    exacts [rfl, h.runs.1 b mb (by rw [corrupt_of]; exact c.resolve_left u)]
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    obtain ⟨r₁, r₂, r₃⟩ := h.runs.2 b mb
    split_ifs with u
    · exact @RunOk.mk G (Bad.of _) _ nofun nofun fun _ => ⟨rfl, rfl⟩
    · refine @RunOk.mk G (Bad.of _) _ r₁ r₂ fun c => r₃ ?_
      rw [corrupt_of, Stand.fallen_without, mem_insert] at c
      rw [corrupt_of]; exact c.resolve_left u
theorem tallied_step (late : Bool) (x : Call G) (s : Stand G × Shelf G) (h : Tallied s.1) : Linking.Mch.At g (fun r => Tallied r.2.1) (lazyHost late x s) := by
  rcases x with ⟨x | j, o⟩ | x
  · let _ := Bad.of s.1.fallen
    refine at_map ?_
    rw [move_at]
    exact at_map ((fed_move h.runs late s.2 o x).mono fun y u => ⟨fun F => by
      have := h.tally F; have := u.2 F; show openedBy F (_ ++ _) ≤ spentBy F y.2.2; rw [openedBy_append]; dsimp only at *; omega, u.1, h.once, h.bears⟩)
  · refine at_map (at_down (at_pure ?_))
    split_ifs with may
    exacts [h.fall may, h]
  · exact at_map (at_any fun _ => h)
theorem tallied_serve (late : Bool) (p : Calls G α) (s : Stand G × Shelf G) (h : Tallied s.1) : Linking.Mch.At g (fun r => Tallied r.2.1) (p.serve (lazyHost late) s) := by
  induction p generalizing s with
  | ret a => exact at_pure h
  | draw q k ih => exact at_draw fun b => ih b s h
  | ask x k ih => exact at_bind (tallied_step late x s h) fun r u => ih r.1 r.2 u
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
