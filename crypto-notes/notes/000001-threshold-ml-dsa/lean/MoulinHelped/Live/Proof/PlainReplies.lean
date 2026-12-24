import MoulinHelped.Live.Proof.Completes.Top
/-! # Liveness of helped Moulin: no reply of the network names a session -/
open MoulinMajority
open Common
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-- The move is no reply that names a session, and it asks no session for its next step. -/
def Plain : Move G → Prop
  | .online (.peek ..) => False | .reply _ r _ | .online (.next _ r _) | .online (.fastNext _ r _) => r.request.1 = [] | _ => True
section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop} {ok' : Q' → Prop} {p : Prog Q R α} {P : α → Prop}
def Only (ok : Q → Prop) : Prog Q R α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw p k, P => ∀ b ∈ p.support, Only ok (k b) P
  | .ask x k, P => ok x ∧ ∀ r, Only ok (k r) P
theorem Only.bind {f : α → Prog Q R β} {P' : β → Prop} (h : Only ok p P) (hf : ∀ a, P a → Only ok (f a) P') : Only ok (p.bind f) P' := by
  induction p with
  | ret a => exact hf a h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.of_bind {f : α → Prog Q R β} {P' : β → Prop} (h : Only ok (p.bind f) P') : Only ok p fun _ => True := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.via {f : (x : Q) → Prog Q' R' (R x)} (hf : ∀ x, Only ok' (f x) fun _ => True) (p : Prog Q R α) : Only ok' (p.via f) fun _ => True := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact (hf x).bind fun r _ => ih r
theorem Only.serve {H : (x : Q) → σ → Prog Q' R' (R x × σ)} (hH : ∀ x s, ok x → Only ok' (H x s) fun _ => True) (h : Only ok p P) (s : σ) :
    Only ok' (p.serve H s) fun _ => True := by
  induction p generalizing s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih => exact (hH x s h.1).bind fun r _ => ih _ (h.2 _) _
theorem Only.calls (h : Only ok p P) : Law.Calls (fun x => decide ¬ ok x) p 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨by simp [h.1], fun r => by simpa using ih r (h.2 r)⟩
end
def Bare (p : Coordinator G α) (P : α → Prop := fun _ => True) : Prop := ∀ m, Only (Sum.elim Plain fun _ => True) (p m) fun r => P r.1
namespace Bare
variable {p p' : Coordinator G α} {P : α → Prop} {t : Task G}
theorem pure {a : α} (h : P a := by trivial) : Bare (Pure.pure a : Coordinator G α) P := fun _ => h
theorem bind' {f : α → Coordinator G β} {P' : β → Prop} (h : Bare p P) (hf : ∀ a, P a → Bare (f a) P') : Bare (p >>= f) P' := fun m =>
  (h m).bind fun a ha => hf a.1 ha a.2
theorem bind {f : α → Coordinator G β} {P' : β → Prop} (h : Bare p) (hf : ∀ a, Bare (f a) P') : Bare (p >>= f) P' := h.bind' fun a _ => hf a
theorem map {f : α → β} {P' : β → Prop} (h : Bare p) (hf : ∀ a, P' (f a)) : Bare (f <$> p) P' := fun m => (h m).bind fun a _ => hf a.1
theorem of_map {f : α → β} {P' : β → Prop} (h : Bare (f <$> p) P') : Bare p := fun m => (h m).of_bind
theorem ite {c : Prop} [Decidable c] (h : Bare p P) (h' : Bare p' P) : Bare (if c then p else p') P := by split_ifs; exacts [h, h']
theorem move (x : Move G) (h : Plain x) : Bare (MoulinHelped.move x) := fun _ => ⟨h, fun _ => trivial⟩
theorem hear (v : View G) : Bare (askCorrupt v) := fun _ => ⟨trivial, fun _ => trivial⟩
theorem oracles (p : X α) : Bare (MoulinHelped.oracles p : Coordinator G α) := fun _ =>
  (Only.via (R' := Two Move.Reply fun _ : CoordRuns G × View G => CorruptReply G) (f := fun z => call (Sum.inl (Move.online (.ora z))))
    (fun _ => And.intro trivial fun _ => trivial) p).bind fun _ _ => trivial
theorem each {n : ℕ} {f : Fin n → Coordinator G α} (h : ∀ j, Bare (f j)) : Bare (Common.each n f) := by
  induction n with
  | zero => exact pure
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => pure
theorem visit {x : Coordinator G (Response G)} (h : Bare x) : Bare (MoulinHelped.visit x) :=
  (move .look trivial).bind fun _ => (move (.online .look) trivial).bind fun _ => h.bind fun _ => (move .look trivial).bind fun _ =>
    (move (.online .look) trivial).bind fun _ =>
    bind (fun _ => trivial) fun _ => pure
theorem gather {v opens} {x : Party G → Coordinator G (Response G)} (h : ∀ j, Bare (x j)) : Bare (MoulinHelped.gather t v opens x) :=
  bind (p := visits t x) (each fun j => ite (h j).visit pure) fun _ => (hear _).bind fun _ => bind (fun _ => trivial) fun _ => pure
theorem ending (h : RoundLog G) (c) : Bare (h.discloseAndReplay t c) := by rw [ending_eq]; exact (gather fun _ => move (.abort _) trivial).bind fun _ => pure
theorem further (h : RoundLog G) (key v c b n) : Bare (h.further t key v c b n) fun r => r.request.1 = [] := by
  unfold RoundLog.further
  refine ite ((oracles _).map fun _ => rfl) (ite (pure rfl) ?_)
  rcases n with _ | _ | _ | _ | n
  · exact pure rfl
  · exact pure rfl
  · intro m r hr
    obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨g, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    rfl
  · exact (oracles _).map fun _ => rfl
  · exact pure rfl
theorem early (key) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) v c, v.broadcast.request.1 = [] → h.last.broadcast.request.1 = [] →
    Bare (coordBeforeCommit t key p h v c) fun y => ∀ κ h' c', y = .inr (κ, h', c') → h'.last.broadcast.request.1 = [] := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ _ e => pure fun _ _ _ e' => by cases e'; exact e
  | fail => exact fun h _ c _ _ => (ending h c).map fun _ => nofun
  | send f k ih =>
    intro h v c e _
    rw [early_fly_eq]
    refine (gather fun _ => ite (move (.start ..) trivial) (move (.reply ..) e)).bind fun y => ite (pure nofun) (bind (ite (fun _ _ _ => trivial) pure) fun h₁ =>
      (further _ _ _ _ _ _).bind' fun r hr => ite (pure nofun) (ite ((ending _ _).map fun _ => nofun) (ih _ _ _ _ _ ?_ ?_)))
    · rw [reply_r]; exact hr
    · simp only [RoundLog.last, RoundLog.push, List.getLast?_concat, Option.elim, reply_r]; exact hr
theorem lateD (keep i S) (p : PostCommit G β) : ∀ v x new opens c due, (∀ j, Bare (x j)) → Bare (coordAfterCommitWith keep t i S p v x new opens c due) := by
  induction p with
  | ask y k ih => intro v x new opens c due h; rw [coordAfterCommitWith]; exact (oracles _).bind fun _ => ih _ _ _ _ _ _ _ h
  | done b => intro v x new opens c due h; rw [lateD_done]; exact (gather h).bind fun _ => pure
  | fail => intro v x new opens c due h; rw [lateD_fail]; exact (gather h).bind fun _ => pure
  | send f k ih =>
    intro v x new opens c due h
    rw [lateD_fly]
    refine (gather h).bind fun y => ite pure (ite pure ?_)
    cases tested t f (bodies y.2.1)
    · exact pure
    · exact ite pure (ih _ _ _ _ _ _ _ _ fun _ => move (.online (.next ..)) rfl)
theorem fast (i S) (p : PostCommit G β) : ∀ v x new c, (∀ j, Bare (x j)) → Bare (fastSession t i S p v x new c) := by
  induction p with
  | ask y k ih => intro v x new c h; rw [fastSession]; exact (oracles _).bind fun _ => ih _ _ _ _ _ h
  | done b => intro v x new c h; simp only [fastSession]; exact (gather h).bind fun _ => pure
  | fail => intro v x new c h; simp only [fastSession]; exact (gather h).bind fun _ => pure
  | send f k ih =>
    intro v x new c h
    simp only [fastSession]
    exact (gather h).bind fun y => ite pure (ite pure (ih _ _ _ _ _ _ fun _ => move (.online (.fastNext ..)) rfl))
theorem lateS {i S} {p : PostCommit G β} {v cmd x new opens c due} {x' : Party G → Coordinator G (Response G)} (hx : ∀ j, forgetCommands (x j) = x' j) (h : ∀ j, Bare (x' j)) :
    Bare (forgetCommands (Recording.afterCommit t i S p v cmd x new opens c due)) :=
  of_map (drop_late t i S p v cmd x new opens c due x' hx ▸ late_eq_lateD t i S p _ _ _ _ _ _ ▸ lateD true i S p _ _ _ _ _ _ h)
theorem waves (br i S c) (n : ℕ) : ∀ p signed, Bare (forgetCommands (Recording.sessions t br i S c n p signed)) := by
  induction n with
  | zero => exact fun _ _ => pure
  | succ n ih =>
    intro p signed
    rw [Recording.sessions, drop_bind, drop_hearS]
    refine (hear _).bind fun a => ?_
    split
    · rw [drop_bind]
      refine (of_map (P' := fun _ => True) (drop_either t i S _ _ _ _ _ _ ▸ ite ((fast _ _ _ _ _ _ _ fun _ => move (.online (.fastSign ..)) trivial).map fun _ => trivial)
        (late_eq_lateD t i S _ _ _ _ _ _ _ ▸ lateD true i S _ _ _ _ _ _ _ fun _ => move (.online (.sign ..)) trivial))).bind fun y => ?_
      cases y
      · exact pure
      · dsimp only
        rw [drop_bind, drop_hearS]
        exact (hear _).bind fun _ => by rw [drop_bind]; exact (ih _ _).bind fun _ => pure
    · exact pure
theorem batch (S : List (Party G)) (i key K n) : Bare (forgetCommands (Recording.batch S i key K n)) := by
  rw [Recording.batch, drop_bind, drop_early]
  refine (early _ _ _ _ _ rfl rfl).bind' fun y hy => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure
  dsimp only
  rw [drop_bind]
  refine (lateS (fun j => drop_reply' _ _ _) fun _ => move (.reply ..) (hy _ _ _ rfl)).bind fun y => ?_
  rcases y with y | ⟨_ | p, c⟩
  exacts [pure, pure, waves _ _ _ _ _ _ _]
theorem life (key : KeyInfo) (K n : ℕ) : ∀ p : Selector G, Bare (forgetCommands (firstBatches key K n p)) := by
  induction n with
  | zero => exact fun _ => pure
  | succ n ih =>
    intro p
    rw [firstBatches, drop_bind, drop_hearS]
    refine (hear _).bind fun a => ?_
    split
    · rw [drop_bind]
      exact (batch _ _ _ _ _).bind fun _ => by rw [drop_bind]; exact (ih _).bind fun _ => pure
    · exact pure
theorem making (D : Driver G) (i) : Bare (coordKeygen D i) := by
  rw [coordKeygen]
  refine (early _ _ _ _ _ rfl rfl).bind' fun y hy => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure
  refine (gather fun _ => move (.reply ..) (hy _ _ _ rfl)).bind fun y => ite pure (bind (lateD _ _ _ _ _ _ _ _ _ _ fun _ _ => And.intro rfl fun _ => trivial) fun y => ?_)
  rcases y with y | ⟨_ | b, c⟩
  exacts [pure, pure, (move (.online .look) trivial).bind fun _ => bind (gather fun _ _ => And.intro rfl fun _ => trivial) fun _ => pure]
end Bare
variable (D : Driver G)
theorem only_ora (p : X α) : Only Plain (p.via fun z => call (R := Move.Reply) (Move.online (G := G) (.ora z))) fun _ => True :=
  Only.via (ok' := Plain) (f := fun z => call (R := Move.Reply) (Move.online (G := G) (.ora z))) (fun _ => And.intro trivial fun _ => trivial) p
theorem only_keyed (i) (n : ℕ) : ∀ s : FaithfulState G, Only Plain (FaithfulState.keygenRuns D i n s) fun _ => True := by
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
    intro s
    rw [FaithfulState.keygenRuns]
    refine (Only.serve (fun x s h => ?_) (Bare.making D i {}) _).bind fun y _ => ?_
    · rcases x with x | x
      exacts [⟨h, fun _ => trivial⟩, only_ora _]
    · cases y.1.1
      exacts [ih _, trivial]
/-- No reply of the network names a session. -/
theorem plain_moves (n : ℕ) : Law.Calls (fun x => decide ¬ Plain x) (network D n ()) 0 := by
  refine Only.calls (P := fun _ => True) (Only.bind (P := fun _ => True) ?_ fun ⟨tale, ws⟩ _ => Only.bind (P := fun _ => True) ?_ fun _ _ => trivial)
  · rw [besideT_drop]
    refine (Only.serve (ok := Sum.elim Plain fun _ => True) (P := fun _ => True) (fun x s h => ?_) ?_ _).bind fun _ _ => trivial
    · rcases x with x | x
      · exact ⟨h, fun _ => trivial⟩
      dsimp only [faithful]
      split_ifs
      · refine Only.bind (P := fun _ => True) ?_ fun _ _ => trivial
        cases ((G.members D.committee).sort (· ≤ ·)).head?
        exacts [trivial, only_keyed D _ _ _]
      · exact only_ora _
    · rw [drop_bind, drop_hearS]
      refine Bare.bind (P' := fun _ => True) (Bare.hear _) (fun a => ?_) {}
      rw [drop_bind]
      exact (Bare.life _ _ _ _).bind fun _ => .pure
  · induction ws with
    | nil => trivial
    | cons w l ih => rw [List.mapM_cons]; exact (only_ora _).bind fun _ _ => ih.bind fun _ _ => trivial
end MoulinHelped.Live
