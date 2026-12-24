import MoulinMajority.Adaptive.Counted.Witness.WholeLate
import MoulinMajority.Adaptive.OnBytes.Witness.Always
/-! # No message is spent before a signing session opens -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open MoulinMajority.Adaptive.OnBytes.Witness
open MoulinMajority.Adaptive.Counted.Witness (take_fine)
variable {G : Setup} {β γ : Type} {s : State G}

/-- The steps spend no attempt on a message. -/
def Free : PostCommit G β → Prop
  | .done _ | .fail => True | .send _ k => ∀ r l, Free (k r l) | .ask x k => (∀ key A m, x ≠ .spend key A m) ∧ ∀ y, Free (k y)
theorem Free.bind {f : β → PostCommit G γ} : ∀ {p : PostCommit G β}, Free p → (∀ a, Free (f a)) → Free (p >>= f)
  | .done a, _, h => h a
  | .fail, _, _ => trivial
  | .send .., u, h => fun r l => (u r l).bind h
  | .ask .., u, h => ⟨u.1, fun y => (u.2 y).bind h⟩
theorem Free.map {p : PostCommit G β} (u : Free p) (f : β → γ) : Free (f <$> p) := u.bind (f := fun a => .done (f a)) fun _ => trivial
theorem free_require (p : Prop) : Free (require p : PostCommit G _) := by unfold require; split_ifs <;> trivial
theorem free_fitted (S f l) : Free (fitted S f l : PostCommit G _) := by unfold fitted; cases fit G.point S f l <;> trivial
theorem free_exchange (m) : Free (exchange m : PostCommit G _) := fun _ _ => trivial
theorem free_listing (i S e x y) : Free (listing i S e x y : PostCommit G _) := fun _ _ => trivial
theorem free_ask {x} (h : ∀ key A m, x ≠ .spend key A m := by exact nofun) : Free (ask x : PostCommit G _) := ⟨h, fun _ => trivial⟩
theorem free_late (t : Task G) (i : Party G) : (∀ sid no of, Free (keygenFinish t i sid no of)) ∧ (∀ key word told, Free (openMaskedKey t i key word told)) ∧
    ∀ key ρ no, Free (resharing t i key ρ no) := by
  unfold keygenFinish openMaskedKey resharing openBatched openChecked storing
  refine ⟨fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩
  all_goals repeat' first
    | exact free_exchange _ | exact free_listing .. | exact free_fitted .. | exact free_require _ | exact free_ask | exact trivial | refine .bind ?_ fun _ => ?_

/-- No session is listed, and no waiting run can list one. -/
def Unspent (s : State G) : Prop := s.sessions = [] ∧ ∀ a ∈ s.runs, ∀ k ∈ a.wait, ∀ r l, Free (k r l)
theorem Unspent.set (u : Unspent s) (c) {a : OnlineRun G} (h : ∀ k ∈ a.wait, ∀ r l, Free (k r l)) : Unspent { s with runs := s.runs.set c a } :=
  ⟨u.1, fun b m => (List.mem_or_eq_of_mem_set m).elim (u.2 b) (· ▸ h)⟩
abbrev masked (w : Bool → X Vals) : Hooks G X := { realHooks with wideMask := w }
variable (w : Bool → X Vals)
theorem settle_free (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (hp : Free p) (u : Unspent s) :
    Leaves (fun r => Unspent r.2) (State.settle (masked w) c p s) := by
  induction p generalizing s with
  | done b =>
    refine ⟨u.1, fun a ha => ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    rw [List.getElem?_modify] at hi
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 hi
    split at e <;> exact e ▸ u.2 b (List.mem_of_getElem? hb)
  | fail => exact u
  | send f k =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact u
    | some a => exact u.set c fun _ e => Option.some.inj e ▸ hp
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact u
    | some a =>
      refine Leaves.bind (P := fun r : _ × State G => Unspent r.2) ?_ fun r h => ih _ (hp.2 _) h
      cases x with
      | spend => exact (hp.1 _ _ _ rfl).elim
      | store | report => exact u
      | _ => exact Leaves.map _ (Leaves.of_forall (fun _ => u) _)
theorem take_free {a : OnlineRun G} {c tags apart r p y d} [Bad] (m : s.runs[c]? = some a) (u : Unspent s) (e : a.take tags apart r p = some y) :
    let s' := { s with runs := s.runs.set c { a with wait := none, transcript := d } }
    Leaves (fun r => Unspent r.2) (y.elim (fun x => pure (x, s')) (State.settle (masked w) c · s')) := by
  cases y with
  | inl => exact u.set c nofun
  | inr y =>
    obtain ⟨k, hk, l, rfl⟩ := (take_fine (t := a.transcript.task) e).2 _ rfl
    exact settle_free w _ _ (u.2 a (List.mem_of_getElem? m) k hk r l) (u.set c nofun)
/-- The code keeps Unspent. -/
def Spares (p : StateT (State G) X β) : Prop := ∀ s, Unspent s → Leaves (fun r => Unspent r.2) (p s)
theorem Spares.bind {p : StateT (State G) X β} {f : β → StateT (State G) X γ} (u : Spares p) (v : ∀ b, Spares (f b)) : Spares (p >>= f) :=
  fun s h => Leaves.bind (u s h) fun r => v r.1 r.2
theorem spares_pure (b : β) : Spares (pure b : StateT (State G) X β) := fun _ h => h
theorem Spares.map {p : StateT (State G) X β} (f : β → γ) (u : Spares p) : Spares (f <$> p) := by
  rw [map_eq_pure_bind]; exact u.bind fun _ => spares_pure _
theorem spares_lift (p : X β) : Spares fun s : State G => (·, s) <$> p := fun _ h => Leaves.map _ (Leaves.of_forall (fun _ => h) _)
variable [Bad]
theorem spares_enter (e : Entry G) : Spares (State.enter (masked w) e) := fun s u => by
  have add (a : OnlineRun G) (h : a.wait = none) : Unspent { s with runs := s.runs ++ [a] } :=
    ⟨u.1, fun b m => (List.mem_append.1 m).elim (u.2 b) fun e => by simp [List.mem_singleton.1 e, h]⟩
  simp only [State.enter]
  split
  exacts [Leaves.bind (P := fun y : _ × _ => Free y.2)
      (Leaves.map _ (Leaves.of_forall (fun _ => by exact ((free_late _ _).1 _ _ _).map _) _)) fun y h => settle_free w _ y.2 h (add _ rfl),
    settle_free w _ _ (((free_late _ _).2.1 _ _ _).map _) (add _ rfl), settle_free w _ _ (((free_late _ _).2.2 _ _ _).map _) (add _ rfl)]
theorem spares_settle (W : World G) (c a p) : Spares (W.settle (mode (masked w) fun _ _ _ => pure 0) c a p) := by
  cases p with
  | done κ =>
    show Spares (World.commit ..)
    unfold World.commit
    cases a.transcript.sid with
    | none => exact spares_pure _
    | some I =>
      simp only [Option.elim]
      split
      exacts [(spares_pure _).bind fun _ => .map _ (spares_enter w _), Spares.bind (.map _ (spares_lift _)) fun _ => .map _ (spares_enter w _)]
  | _ => exact spares_pure _
theorem spares_answer (W : World G) : ∀ x : Move G, (∀ c ts m, x ≠ .online (.sign c ts m)) →
    Spares (answer Task.plan (mode realHooks fun _ _ _ => pure 0) x W)
  | .online (.sign ..), h => (h _ _ _ rfl).elim
  | .online (.ora _), _ => .map _ (spares_lift _)
  | .online .look, _ | .look, _ => fun _ u => u
  | .online (.next ..), _ => .map _ fun s u => by
    unfold mode State.answer
    dsimp only
    repeat' split
    all_goals first | exact u | exact take_free _ ‹_› u ‹_›
  | .start .., _ | .reply .., _ | .abort _, _ => by
    simp only [answer]
    repeat' first
      | exact spares_pure _ | exact spares_settle _ _ _ _ _ | exact spares_lift _ | exact fun _ u => u | exact .map _ (spares_lift _)
      | exact fun _ u => Leaves.map _ (Leaves.of_forall (fun _ => u) _) | split | refine .bind ?_ fun _ => ?_
omit [Bad]
/-- While no signing session has opened, no message is spent. -/
def Quiet (z : Stand G) : Prop := z.opened = [] → Unspent z.s
theorem step_quiet (x : StepCall G) (z : Stand G) (u : Quiet z) : Leaves (fun r => Quiet r.2) (x.answer z) := by
  let _ := Bad.of z.fallen
  by_cases o : z.opened = []
  swap
  · cases x with
    | fall => show Quiet (ite _ _ _ : _ × Stand G).2; split_ifs <;> exact fun e => absurd e o
    | move x =>
      rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> refine Leaves.map _ (Leaves.of_forall (fun _ e => absurd ?_ o) _) <;>
        first | exact e | exact (List.append_eq_nil_iff.1 e).1
    | _ => exact Leaves.map _ (Leaves.of_forall (fun _ e => absurd e o) _)
  replace u := u o
  cases x with
  | fall j =>
    show Quiet (ite _ _ _ : _ × Stand G).2
    split_ifs
    · refine fun _ => ⟨u.1, fun a m => ?_⟩
      obtain ⟨b, m', rfl⟩ := List.mem_map.1 m
      split_ifs
      exacts [nofun, u.2 b m']
    · exact fun _ => u
  | next c r p =>
    refine Leaves.map _ (Leaves.mono (P := fun r : _ × State G => Unspent r.2) ?_ fun _ h _ => h)
    unfold replyLate
    split
    · split
      exacts [take_free _ ‹_› u ‹_›, u]
    · exact u
  | reply c r p d v =>
    refine Leaves.map _ (Leaves.mono (P := fun r : _ × GameState G => Unspent r.2.2) ?_ fun _ h _ => h)
    unfold replyEarly
    split
    · split
      exacts [Leaves.map _ (spares_settle _ _ _ _ _ _ u), u]
    · exact u
  | move x =>
    rcases x with _ | _ | _ | _ | (_ | _ | _ | _)
    case start j t =>
      refine Leaves.map _ (Leaves.mono ((?_ : Spares (begin _ j t z.w)) _ u) fun _ h _ => h)
      refine .bind (fun _ u => u) fun _ => ?_
      split
      exacts [spares_settle _ _ _ _ _, spares_pure _]
    case online.sign =>
      refine Leaves.map _ ?_
      unfold State.open
      repeat' split
      all_goals first | exact fun _ => u | exact Leaves.map _ (Leaves.of_forall (fun _ e => by simp at e) _)
    all_goals exact Leaves.map _ (Leaves.map _ (Leaves.mono (spares_answer _ _ (by nofun) _ u) fun _ h _ => h))
theorem host_quiet (k : Kit G) (x : ByteMove G) (s : (Γ k).σ) (u : Quiet s.1.2.2) : Leaves (fun r => Quiet r.2.1.2.2) ((Γ k).host x s) := by
  rw [host_serve]
  refine Leaves.map _ (lv_snd (B := fun m : (Mid G).σ × (Lows k).σ => Quiet m.1.2) _ (fun q m h => ?_) _ _ u)
  refine (hand_vault k q m.1.2 m.2).symm ▸ Leaves.map _ (lv_snd (B := fun t : Stand G × (Lows k).σ => Quiet t.1) _ ?_ _ _ h)
  rintro (y | y) ⟨z, lo⟩ b
  exacts [Leaves.map _ (lv_via _ (step_quiet y z b)), Leaves.map _ (Leaves.bind (lv_any _) fun _ _ => b)]
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
