import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreJoinStart
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreTally
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Orderly Tallied spentBy openedBy spent_entered spentBy_eq cost cost_cons sum_set openedBy_append)
open MoulinMajority.Adaptive.Approvals.Core (RunOk Idle Entered view ok_set at_next at_wave at_new Fin')
open MoulinMajority.Linking.Mch (at_bind at_pure at_map at_any at_draw)
variable {g : Fix G} {γ : Type}
/-! # On each path of the game over the tables, the runs name the attempts that the log of openings counts -/
namespace Tally
theorem at_down {P : α → Prop} {p : X α} (h : Linking.Mch.At (ora g) P p) : Linking.Mch.At g P (down p) := fun r m => h r (by rwa [fixed_down_top] at m)
theorem then_low {p : StateT (State G) (Low G) β} {f : β → StateT (State G) (Low G) γ} {s} {P : β × State G → Prop} {U : γ × State G → Prop}
    (h : Linking.Mch.At g P (p s)) (h' : ∀ a s', P (a, s') → Linking.Mch.At g U (f a s')) : Linking.Mch.At g U ((p >>= f) s) := at_bind h fun r u => h' r.1 r.2 u
theorem down_bind (p : X α) (f : α → X β) : (down (p >>= f) : Low G β) = down p >>= fun a => down (f a) := Hop.via_bind ..
theorem down_map (f : α → β) (p : X α) : (down (f <$> p) : Low G β) = f <$> down p := Hop.via_map ..
abbrev hooksOn (w : Low G Vals) : Hooks G (Low G) := ⟨down, fun _ => w, fun _ _ => pure⟩
section
variable [Bad]
theorem low_settle (w : Low G Vals) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle (hooksOn w) c p s = down (State.settle realHooks c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    rw [State.settle, State.settle]; cases s.runs[c]?
    · rfl
    rename_i a
    refine Eq.trans ?_ (down_bind (s.serve a x) fun r => State.settle realHooks c (k r.1) r.2).symm
    exact congrArg (down (s.serve a x) >>= ·) (funext fun r : x.Ans × State G => ih r.1 r.2)
  | send f k => rw [State.settle, State.settle]; cases s.runs[c]? <;> rfl
  | done | fail => rfl
theorem low_next (w : Low G Vals) (c r p) (s : State G) : State.answer (hooksOn w) (.next c r p) s = down (State.answer realHooks (.next c r p) s) := by
  rcases ha : s.runs[c]? with _ | a
  · simp only [State.answer, ha]; rfl
  rcases hy : a.take s.tags (fun _ => False) r p with _ | y | y <;> simp only [State.answer, ha, hy]
  exacts [rfl, rfl, low_settle ..]
theorem low_open (w : Low G Vals) (c ts m) (s : State G) : State.open (hooksOn w) c ts m s = down (State.open realHooks c ts m s) := by
  rcases ha : s.runs[c]? with _ | a
  · simp only [State.open, ha]; rfl
  rcases hr : a.result with _ | _ | pool <;> simp only [State.open, ha, hr]
  · rfl
  · rfl
  split_ifs
  exacts [by rw [down_map, low_settle], rfl]
theorem low_enter (w : Low G Vals) (e : Entry G) {s : State G} (ok : ∀ a ∈ s.runs, RunOk a) (st : e.party ∉ G.corrupt) :
    Linking.Mch.At g (fun r => Approvals.Core.Entered s (e.party, e.transcript) r.2) (State.enter (hooksOn w) e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  unfold State.enter
  cases t with
  | keygen ρ =>
    refine at_bind (at_map (U := fun r : OutputShares × PostCommit G (Option ReadyBatch) => Approvals.Core.Calm (Fin' (.keygen ρ : Task G)) r.2)
      (at_any fun _ => Approvals.Core.calm_keying)) fun r u => ?_
    obtain ⟨own, p⟩ := r
    dsimp only; rw [low_settle]; exact at_down ((at_new _ (d := ⟨_, past⟩) ok st u).mono fun _ v => v.1)
  | batch S key K =>
    refine at_bind (at_pure (P := (· = _)) rfl) fun _ u => u ▸ ?_
    dsimp only; rw [low_settle]; exact at_down ((at_new _ (d := ⟨_, past⟩) ok st Approvals.Core.calm_loading).mono fun _ v => v.1)
  | reshare S key ρ =>
    refine at_bind (at_pure (P := (· = _)) rfl) fun _ u => u ▸ ?_
    dsimp only; rw [low_settle]; exact at_down ((at_new _ (d := ⟨_, past⟩) ok st Approvals.Core.calm_handing).mono fun _ v => v.1)
theorem coded_settle {w : World G} {s : State G} (h : Orderly (w, s)) (u o c q) {a : PrepRun G} (st : a.party ∉ G.corrupt) :
    Linking.Mch.At g (fun y => Orderly (y.1.2, y.2) ∧ ∀ F, spentBy F s ≤ spentBy F y.2) (w.settle (coded (fed false u o)) c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ⟨⟨ok_set h.1 fun u => (st u).elim, h.2⟩, fun _ => le_rfl⟩
  | send m k => exact at_pure ⟨⟨ok_set h.1 fun u => (st u).elim, h.2⟩, fun _ => le_rfl⟩
  | done κ =>
    rw [settle_done]
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]
      exact at_pure ⟨⟨ok_set h.1 fun u => (st u).elim, h.2⟩, fun _ => le_rfl⟩
    rw [pass_eq (h := hI)]
    refine then_low (P := fun y => y.1.runs = w.runs.set c { a with result := some κ } ∧ y.2 = s) ?_ fun w' s' v => ?_
    · unfold World.firstAt; split_ifs
      exacts [at_pure ⟨rfl, rfl⟩, at_map (at_map (at_pure ⟨rfl, rfl⟩))]
    · obtain ⟨e₁, rfl⟩ := v
      refine at_map ((low_enter (g := g) _ _ h.2 (by exact st)).mono fun y v => ?_)
      exact ⟨⟨e₁ ▸ ok_set h.1 fun u => (st u).elim, v.runs⟩, fun F => spent_entered v F ▸ Nat.le_add_right ..⟩
theorem coded_reply {w : World G} {s : State G} (h : Orderly (w, s)) (u o e r p) :
    Linking.Mch.At g (fun y => Orderly (y.1.2, y.2) ∧ ∀ F, spentBy F s ≤ spentBy F y.2) (Adaptive.answer Task.plan (coded (fed false u o)) (.reply e r p) w s) := by
  rcases hh : w.hears e r p with _ | y
  · rw [answer_reply_none _ _ _ hh]; exact at_pure ⟨h, fun _ => le_rfl⟩
  obtain ⟨a, ha, wt⟩ := Approvals.Core.hears_some hh
  have st : a.party ∉ G.corrupt := fun c => wt (h.1 a (List.mem_of_getElem? ha) c)
  rcases y with x | k
  · rw [answer_reply_word _ _ _ ha hh]; exact at_pure ⟨⟨ok_set h.1 fun _ => rfl, h.2⟩, fun _ => le_rfl⟩
  rw [answer_reply _ _ _ ha hh]
  refine then_low (P := fun y => y.1.runs = w.runs ∧ y.2 = s) ?_ fun w₁ s₁ v => ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure ⟨rfl, rfl⟩
    dsimp only; split_ifs
    · exact at_pure ⟨rfl, rfl⟩
    refine at_map (U := fun y : World G × State G => y.1.runs = w.runs ∧ y.2 = s) (Linking.Mch.At.mono (P := (·.2 = s)) ?_ fun _ v => ⟨rfl, v⟩)
    simp only [coded, fed]
    cases o.filter fun o => (u.1.listed.lookup o.1.rid).isSome <;> exact at_map (at_any fun _ => rfl)
  obtain ⟨e₁, rfl⟩ := v
  refine then_low (P := fun y => y.2 = s₁) ?_ fun v s₂ e => ?_
  · split_ifs
    swap; · exact at_pure rfl
    simp only [coded, fed]
    cases o.filter fun o => ¬ o.2.2 ∧ (u.1.sown.lookup o.1).isSome <;> exact at_map (at_any fun _ => rfl)
  obtain rfl : s₂ = s₁ := e
  exact coded_settle (w := w₁) ⟨e₁ ▸ h.1, h.2⟩ u o e k (a := heard a r p v) st
theorem late_orderly {z : GameState G} (h : Orderly z) (x : Move G) : Orderly (z.1.late Task.plan x, z.2) := by
  refine ⟨fun a m => ?_, h.2⟩
  cases x with
  | reply c r p =>
    obtain ⟨n, e⟩ := List.getElem?_of_mem m
    simp only [World.late, List.getElem?_modify] at e
    obtain ⟨b, eb, rfl⟩ := Option.map_eq_some_iff.1 e
    have := h.1 b (List.mem_of_getElem? eb)
    split_ifs
    · unfold PrepRun.rename; dsimp only; split_ifs <;> exact this
    · exact this
  | _ => exact h.1 a m
theorem coded_move {z : GameState G} (h : Orderly z) (u o) (x : Move G) :
    Linking.Mch.At g (fun y => Orderly y.2 ∧ ∀ F, spentBy F z.2 + openedBy F y.1.2 ≤ spentBy F y.2.2) (moveAt (plainHooks G) (coded (fed false u o)) x z) := by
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
  · exact at_map (at_map (coded_reply h _ _ _ _ _))
  · refine at_map (at_map ?_)
    rw [answer_stop]
    rcases ha : w.runs[e]? with _ | a
    exacts [at_pure ⟨h, fun _ => le_rfl⟩, at_pure ⟨⟨ok_set h.1 fun _ => rfl, h.2⟩, fun _ => le_rfl⟩]
  · exact at_map (at_map (at_pure ⟨h, fun _ => le_rfl⟩))
  · exact at_map (at_map (at_map (at_map (at_any fun _ => ⟨h, fun _ => le_rfl⟩))))
  · refine at_map (at_map (at_map (p := State.answer (hooksOn _) (.next e r p) s) ?_))
    rw [low_next]
    refine at_down ((at_next _ h.2 e r p).mono fun y u => ?_)
    rcases u with u | ⟨j, d, u₁, -, u₂, u₃, -⟩
    · exact ⟨⟨h.1, u ▸ h.2⟩, fun _ => u ▸ le_rfl⟩
    refine ⟨⟨h.1, u₃⟩, fun F => ?_⟩
    have := sum_set (f := cost F) (b := (j, ⟨d.task, r :: d.past⟩)) u₁
    rw [cost_cons, ← u₂] at this
    show spentBy F s + 0 ≤ spentBy F y.2
    rw [spentBy_eq, spentBy_eq]; unfold view at this; dsimp only at this; omega
  · refine at_map (p := State.open (hooksOn _) e ts m s) ?_
    rw [low_open]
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
theorem tallied_step (x : Call G) (s : Stand G × Shelf G × Used G) (h : Tallied s.1) : Linking.Mch.At g (fun r => Tallied r.2.1) (codedStand x s) := by
  rcases x with ⟨x | j, o⟩ | x | c
  · let _ := Bad.of s.1.fallen
    refine at_map ?_
    rw [move_at]
    exact at_map ((coded_move (late_orderly h.runs x) s.2 o x).mono fun y u => ⟨fun F => by
      have := h.tally F; have := u.2 F; show openedBy F (s.1.opened ++ _) ≤ spentBy F y.2.2; rw [openedBy_append]; dsimp only at *; omega, u.1, h.once, h.bears⟩)
  · refine at_map (at_down (at_pure ?_))
    split_ifs with may
    exacts [h.fall may, h]
  · exact at_map (at_any fun _ => h)
  · cases c <;> exact at_map (at_any fun _ => h)
theorem tallied_serve (p : Calls G α) (s : Stand G × Shelf G × Used G) (h : Tallied s.1) : Linking.Mch.At g (fun r => Tallied r.2.1) (p.serve codedStand s) := by
  induction p generalizing s with
  | ret a => exact at_pure h
  | draw q k ih => exact at_draw fun b => ih b s h
  | ask x k ih => exact at_bind (tallied_step x s h) fun r u => ih r.1 r.2 u
end Tally
theorem tallied_lazies (p : Deeds G α) (σ : Standing G) (h : Tallied σ.2.1) : ∀ r ∈ (lazies g p σ).support, Tallied r.2.2.1 := fun r m =>
  Tally.tallied_serve (g := g) (p.serve (translate true) σ.1) σ.2 h ((r.1, r.2.1), r.2.2) (by
    rw [serve_nest, fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨r, m, rfl⟩)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
