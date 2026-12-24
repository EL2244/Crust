import MoulinHelped.Adaptive.Static.Proof.FlowMove
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepRun
/-! # When the runs after the commit point grow -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep.Late
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {α β Z : Type} {V : Z → Type} {g : Fix'}

theorem of_leaves (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ r ∈ (fixed g p).support, P r := by
  induction p with
  | ret a => intro r hr; rw [fixed, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  | draw q k ih => intro r hr; rw [fixed, PMF.mem_support_bind_iff] at hr; obtain ⟨b, -, hb⟩ := hr; exact ih b (h b) r hb
  | ask z k ih => exact ih _ (h _)
theorem leaves_map' {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → β} (h : Leaves P p) (u : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := leaves_bind h u
theorem serve_runs (s : State G) (a : OnlineRun G) (x : Ask) : Leaves (fun r => r.2.runs = s.runs) (s.serve a x) := by
  cases x <;> first | exact rfl | exact leaves_map' (leaves_true _) fun _ _ => rfl
section
variable [Bad]
abbrev hooks (wide : Bool → X Vals) : Hooks G X := ⟨id, wide, fun _ _ => pure, State.padded⟩
theorem settle_len (wide : Bool → X Vals) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) :
    ∀ s : State G, Leaves (fun r => r.2.runs.length = s.runs.length) (State.settle (hooks wide) c p s) := by
  induction p with
  | done b => exact fun s => List.length_modify ..
  | fail => exact fun s => rfl
  | send m k ih =>
    intro s; rw [State.settle]
    rcases s.runs[c]? with _ | a
    exacts [rfl, List.length_set ..]
  | ask x k ih =>
    intro s; rw [State.settle]
    rcases s.runs[c]? with _ | a
    · exact rfl
    · exact leaves_bind (serve_runs s a x) fun r e => by have := ih r.1 r.2; rwa [e] at this
theorem enter_len (wide : Bool → X Vals) (e : Entry G) (s : State G) :
    Leaves (fun r => r.2.runs.length = s.runs.length + 1) (State.enter (hooks wide) e s) := by
  have u (y : OutputShares × PostCommit G (Option ReadyBatch)) : Leaves (fun r => r.2.runs.length = s.runs.length + 1) (State.settle (hooks wide) s.runs.length y.2
      { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, y.1), [], none, none⟩] }) := by
    have := settle_len wide s.runs.length y.2 { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, y.1), [], none, none⟩] }
    rwa [List.length_append] at this
  unfold State.enter
  dsimp only
  split <;> exact leaves_bind (leaves_true _) fun y _ => u y
theorem late_len (c : ℕ) (r : Broadcast G) (p : Private G) (s : State G) : Leaves (fun y => y.2.runs.length = s.runs.length) (replyLate c r p s) := by
  unfold replyLate
  rcases s.runs[c]? with _ | a
  · exact rfl
  dsimp only
  rcases a.heard r p with _ | y | y
  · exact rfl
  · exact List.length_set ..
  · have := settle_len (G := G) (fun _ => drawWideMask) c y
      { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }
    rwa [List.length_set] at this
theorem early_len (c : ℕ) (r : Broadcast G) (p : Private G) (d v) (w : World G) (s : State G) :
    Leaves (fun y => y.2.2.runs.length = s.runs.length + if ∃ a ∈ w.runs[c]?, ∃ κ, a.heard r p = some (.inr (.done κ)) then 1 else 0)
      (replyEarly c r p d v w s) := by
  unfold replyEarly
  rcases w.runs[c]? with _ | a
  · show s.runs.length = _; simp
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  rcases a.heard r p with _ | y | y
  · show s.runs.length = _; simp
  · show s.runs.length = _; simp
  cases y with
  | fail => show s.runs.length = _; simp
  | ask x k => exact x.elim
  | send m k => show s.runs.length = _; simp
  | done κ =>
    rw [if_pos ⟨κ, rfl⟩]
    obtain ⟨I, hI⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I := by
      simp only [Transcript.sid]
      exact ⟨_, by rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; rfl⟩
    dsimp only
    rw [settle_done, pass_eq _ _ (I := I) hI, World.firstAt]
    refine leaves_map' (P := fun y => y.2.runs.length = s.runs.length + 1) ?_ fun _ h => h
    split_ifs
    all_goals exact leaves_bind (p := State.enter (hooks fun _ => pure v) _ s) (enter_len _ _ s) fun _ h => h
theorem open_ne (c ts msg) (s : State G) : Leaves (fun y => ∀ b, y.1.1 = .sent b → ts ≠ []) (State.open realHooks c ts msg s) := by
  unfold State.open
  rcases s.runs[c]? with _ | a
  · exact nofun
  dsimp only
  rcases a.result with _ | _ | pool
  · exact nofun
  · exact nofun
  dsimp only
  split_ifs with h
  exacts [leaves_map' (leaves_true _) fun _ _ _ _ => h.1, nofun]
end
theorem next_len {e r p} {z z' : Stand G} {y} (h : Moves g (.next e r p) z y z') : z'.s.runs.length = z.s.runs.length :=
  of_leaves _ (P := fun y : _ × Stand G => y.2.s.runs.length = z.s.runs.length) (leaves_map' (@late_len G (Bad.of z.fallen) e r p z.s) fun _ h => h) _ h
theorem reply_goes {e r} {p : Private G} {named d v} {z z' : Stand G} {y} (h : Moves g (.reply e r { p with named := named } d v) z y z') :
    (if z.s.runs.length < z'.s.runs.length then .inr z.s.runs.length else .inl e) = goesOn z e r p := by
  have := of_leaves _ (P := fun y : _ × Stand G => y.2.s.runs.length = z.s.runs.length +
      if ∃ a ∈ z.w.runs[e]?, ∃ κ, @Run.heard G _ _ _ _ _ (Bad.of z.fallen) a r p = some (.inr (.done κ)) then 1 else 0)
    (leaves_map' (@early_len G (Bad.of z.fallen) e r { p with named := named } d v z.w z.s) fun _ h => h) _ h
  unfold goesOn
  dsimp only at this ⊢
  split_ifs at this ⊢ <;> first | rfl | omega
theorem sign_ne {e ts msg b} {z z' : Stand G} (h : Moves g (.move (.online (.sign e ts msg))) z (.sent b) z') : ts ≠ [] :=
  of_leaves _ (P := fun y : Response G × Stand G => ∀ b, y.1 = .sent b → ts ≠ []) (leaves_map' (@open_ne G (Bad.of z.fallen) e ts msg z.s) fun _ h => h) _ h b rfl
end MoulinHelped.Adaptive.OnBytes.Linking.Keep.Late
