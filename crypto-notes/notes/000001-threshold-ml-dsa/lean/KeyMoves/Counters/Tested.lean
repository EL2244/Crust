import KeyMoves.Proof.StepsPlace
import KeyMoves.Proof.StepsLogs
import KeyMoves.Bytes.Statement.Worlds

/-! # The steps of a set-up run on forests that pass their tests

Send and Roots form tops and keys of nodes in the forest of a run past its task, and Accept keeps the keys with the set-up and in the record of the past. In
each state of both worlds, in the table game and on bytes, these forests pass their tests, so the theorems of `Forest.lean` hold for them. The coordinator
`lead` tests its forest itself before it forms a key. -/
noncomputable section
namespace KeyMoves.Counters
open Finset Function Common
variable {T : Sorts}

/-- A run of a set-up past its task stands on a forest that passes its tests. -/
def Passes (D : Design T) (r : Run T) : Prop := 2 ≤ r.step → ∀ K kind I, r.invite = .setup K kind I → (D.forest K kind r.sets.1).Fits D r.sets.1 K kind
/-- This holds for all runs and all set-ups that a place holds. -/
def Firm (D : Design T) (x : Local T) : Prop :=
  (∀ n r, x.runs n = some r → Passes D r) ∧ ∀ su s, x.setups su = some s → (D.forest s.K s.kind s.L).Fits D s.L s.K s.kind
/-- It holds at all places, and for all set-ups that were written at Accept. -/
def Tested (D : Design T) (st : State T) : Prop :=
  (∀ p, Firm D (st.place p)) ∧ ∀ su j s, st.past.accepted su j = some s → (D.forest s.K s.kind s.L).Fits D s.L s.K s.kind

section Logic
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} {A : α → Prop} {B : β → Prop} (h : Leaves A p) (g : ∀ a, A a → Leaves B (f a)) :
    Leaves B (p >>= f) := by
  induction p with
  | ret a => exact g a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun v => ih v (h v)
theorem leaves_map {p : Prog Q R α} {f : α → β} {A : α → Prop} {B : β → Prop} (h : Leaves A p) (g : ∀ a, A a → B (f a)) : Leaves B (f <$> p) := by
  rw [← bind_pure_comp]; exact leaves_bind h g
theorem leaves_any (p : Prog Q R α) : Leaves (fun _ => True) p := by induction p <;> trivial
theorem leaves_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → Leaves (I ·.2) (h x s)) (A : Prog Q R α) {s} (hs : I s) :
    Leaves (I ·.2) (A.serve h s) := by
  induction A generalizing s with
  | ret a => exact hs
  | draw _ _ ih => exact fun b => ih b hs
  | ask x _ ih => exact leaves_bind (hh x s hs) fun r e => ih _ e
/-- On all answers, each result of the code has the property. -/
def Gives (c : OptionT (Prog Q R) α) (P : α → Prop) : Prop := Leaves (fun o => ∀ a, o = some a → P a) c.run
variable {c d : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} {A : α → Prop} {B : β → Prop}
theorem Gives.pure {a} (h : A a) : Gives (pure a : OptionT (Prog Q R) α) A := fun _ e => Option.some.inj e ▸ h
theorem Gives.failure : Gives (failure : OptionT (Prog Q R) α) A := fun _ e => nomatch e
theorem Gives.bind (h : Gives c A) (g : ∀ a, A a → Gives (f a) B) : Gives (c >>= f) B :=
  leaves_bind h fun | none, _ => fun _ e => nomatch e | some a, e => g a (e a rfl)
theorem Gives.skip (g : ∀ a, Gives (f a) B) : Gives (c >>= f) B :=
  leaves_bind (leaves_any c.run) fun | none, _ => fun _ e => nomatch e | some a, _ => g a
theorem Gives.map {g : α → β} (h : Gives c A) (e : ∀ a, A a → B (g a)) : Gives (g <$> c) B := by
  rw [← bind_pure_comp]; exact h.bind fun a x => .pure (e a x)
theorem Gives.mono {A' : α → Prop} (h : Gives c A) (e : ∀ a, A a → A' a) : Gives c A' := by simpa using h.map (g := id) e
theorem Gives.orElse (h : Gives c A) (h' : Gives d A) : Gives (c <|> d) A := leaves_bind h fun | none, _ => h' | some _, e => e
theorem Gives.guard (p : Prop) [Decidable p] : Gives (guard p : OptionT (Prog Q R) Unit) fun _ => p := by
  unfold _root_.guard; split
  exacts [.pure ‹_›, .failure]
end Logic

variable {D : Design T} {st : State T} {p n : ℕ}
theorem Tested.start : Tested D {} := ⟨fun _ => ⟨nofun, nofun⟩, nofun⟩
theorem Tested.put (h : Tested D st) {y} (g : Firm D y) : Tested D (st.put p y) := ⟨fun q => by
  rw [State.put_place]; split
  exacts [g, h.1 q], h.2⟩
theorem Tested.putRun (h : Tested D st) {r} (g : Passes D r) : Tested D (st.putRun p n (some r)) :=
  h.put ⟨fun _ _ e => (update_some e).elim (fun e => Option.some.inj e.2 ▸ g) ((h.1 p).1 _ _ ·.2), (h.1 p).2⟩
theorem Tested.dropRun (h : Tested D st) : Tested D (st.putRun p n none) :=
  h.put ⟨fun _ _ e => (update_some e).elim (fun e => nomatch e.2) ((h.1 p).1 _ _ ·.2), (h.1 p).2⟩
theorem Tested.putSetup (h : Tested D st) {su} {s : Setup T} (g : (D.forest s.K s.kind s.L).Fits D s.L s.K s.kind) :
    Tested D (st.put p { st.place p with setups := update (st.place p).setups su (some s) }) :=
  h.put ⟨(h.1 p).1, fun _ _ e => (update_some e).elim (fun e => Option.some.inj e.2 ▸ g) ((h.1 p).2 _ _ ·.2)⟩
theorem Tested.of {s : State T} (h : Tested D st) (e : s.place = st.place) (e' : s.past.accepted = st.past.accepted) : Tested D s :=
  ⟨fun q => e ▸ h.1 q, e' ▸ h.2⟩
theorem Tested.wrote {s : State T} (h : Tested D st) (e : s.place = st.place) {su j} {x : Setup T}
    (e' : s.past.accepted = update st.past.accepted su (update (st.past.accepted su) j (some x))) (g : (D.forest x.K x.kind x.L).Fits D x.L x.K x.kind) :
    Tested D s := ⟨fun q => e ▸ h.1 q, fun su' j' y a => by
  rw [e', update_apply] at a; split at a
  exacts [(update_some a).elim (fun a => Option.some.inj a.2 ▸ g) (h.2 _ _ _ ·.2), h.2 _ _ _ a]⟩

/-! ## The table game -/
theorem tested_step (C k x) (h : Tested D st) : Gives (step D C k x st) (Tested D ·.2) := by
  refine (leaves_iff ..).2 ?_
  rintro _ c ⟨o, st'⟩ rfl
  have d := Can.did c
  refine ⟨fun q => ⟨fun m r' e => ?_, fun su s e => ?_⟩, fun su j s e => ?_⟩
  · rcases d.run_step e with a | ⟨-, -, -, b⟩ | ⟨r, a, b⟩
    · exact (h.1 q).1 _ _ a
    · rw [b.run]; exact nofun
    · have f := (h.1 q).1 _ _ a.run
      cases b
      case hear => exact nofun
      case openCoins => exact f
      case takeTask t _ _ takes _ _ _ =>
        intro _ K kind I i
        unfold Invite.Takes at takes
        dsimp only at i
        cases t <;> simp only [i] at takes
        exact takes.2.2
      all_goals exact fun _ => f (by omega)
  · rcases d.setups e with a | ⟨_, _, r, K, kind, I, -, a, b, i, -, rfl, -⟩ | ⟨_, _, _, _, _, _, s₀, -, -, -, a, rfl, -⟩
    · exact (h.1 q).2 _ _ a
    · exact (h.1 q).1 _ _ a.run (by omega) K kind I i
    · exact (h.1 q).2 _ s₀ a
  · rcases d.accepted e with a | ⟨q, _, _, r, K, kind, I, -, a, b, i, -, -, rfl, -⟩
    · exact h.2 _ _ _ a
    · exact (h.1 q).1 _ _ a.run (by omega) K kind I i
attribute [local irreducible] Gives in
theorem tested_idealStep (C k x) {z : State T × Named T} (h : Tested D z.1) : Gives (idealStep D C k x z) (Tested D ·.2.1) := by
  unfold idealStep; dsimp only; split
  all_goals first | exact (tested_step C 0 _ h).map fun _ e => e | skip
  all_goals repeat' first | exact .pure h | with_reducible refine .skip fun _ => ?_ | split
theorem tested_keyed {σ : Type} {logs : σ → Logs T} {f : (ℕ → T.V) → Act T → σ → Code T (List (Val T) × σ)} {I : σ → Prop}
    (hf : ∀ k x s, I s → Gives (f k x s) (I ·.2)) (x z) (h : I z.1) : Leaves (I ·.2.1) (keyed (fun k => host logs (f k)) x z) :=
  leaves_map (A := (I ·.2)) (leaves_map (hf _ x _ h) fun | none, _ => h | some r, e => e r rfl) fun _ e => e
/-- **The table game.** After any acts and on any answers of the table, in the real world and in the ideal world. -/
theorem tested_table (D : Design T) (C : Picks T) : Always D C (fun _ => Tested D) ∧
    ∀ A : Environment T Unit, Leaves (Tested D ·.2.1.1) (A.serve (keyed (ideal D C)) (({}, {}), 0)) :=
  ⟨fun A => leaves_serve (I := fun z : State T × (ℕ → T.V) => Tested D z.1) (tested_keyed fun k x _ => tested_step C k x) A Tested.start,
    fun A => leaves_serve (I := fun z : (State T × Named T) × (ℕ → T.V) => Tested D z.1.1)
      (tested_keyed (I := fun z : State T × Named T => Tested D z.1) fun k x _ => tested_idealStep C k x) A Tested.start⟩

/-! ## Bytes -/
section
open Bytes
variable {F : Frame T} {st : State (On T)} {s : ℕ} (h : Tested F.design st)
theorem gives_need {X : Type} (x : Option X) : Gives (need x : Bytes.Code F X) (x = some ·) := fun _ e => e
theorem gives_rowsRun : Gives (rowsRun (F := F) st p n s) fun z => ∀ K kind I, z.1.invite ≠ .setup K kind I := .skip fun r => by
  split
  exacts [.pure (by simp [*]), .failure]
include h
theorem gives_run : Gives (run (F := F) st p n s) fun r => Passes F.design r ∧ r.step = s :=
  .skip fun _ => (gives_need _).bind fun _ a => (Gives.guard _).bind fun _ b => .pure ⟨(h.1 p).1 _ _ a, b⟩
theorem gives_setupRun (l : 2 ≤ s) : Gives (setupRun (F := F) st p n s) fun z =>
    (∀ K kind I, z.1.invite = .setup K kind I → (F.design.forest K kind z.1.sets.1).Fits F.design z.1.sets.1 K kind) ∧
      (F.design.forest z.2.1 z.2.2.1 z.1.sets.1).Fits F.design z.1.sets.1 z.2.1 z.2.2.1 := (gives_run h).bind fun r a => by
  have f := a.1 (a.2 ▸ l)
  split
  exacts [.pure ⟨f, f _ _ _ ‹_›⟩, .failure]
theorem gives_keepRow (K j row t) : Gives (keepRow (F := F) st p K j row t) (Tested F.design ·.2.2) :=
  .skip fun _ => .skip fun _ => .pure (by refine (h.put ?_).of rfl rfl; exact h.1 p)
theorem gives_hold (ev K d Q w) : Gives (hold (F := F) st ev p K d Q w) (Tested F.design ·.2.2) := .skip fun _ => .pure (h.put (h.1 p))
theorem gives_same (C k x) : Gives (same (F := F) (KeyMoves.step F.design C k x st)) (Tested F.design ·.2.2) :=
  (gives_need _).map fun r e => (leaves_iff ..).1 (tested_step C k x h) _ (Can.of_val e) r rfl
theorem gives_takeTask (t) : Gives (Bytes.takeTask (F := F) st p n t) (Tested F.design ·.2.2) := .skip fun r => by
  dsimp only; split
  next e =>
    refine (Gives.guard _).bind fun _ g => .skip fun _ => .skip fun _ => .skip fun _ => .pure (h.putRun fun _ K kind I i => ?_)
    cases i.symm.trans e
    exact g.2.2
  next e => exact .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .pure (h.putRun fun _ K kind I i => nomatch i.symm.trans e)
  · exact Gives.failure.bind (A := fun _ => False) fun _ e => e.elim
attribute [local irreducible] Gives in
theorem tested_bytesStep (P C k x ev) : Gives (Bytes.step (F := F) P C k x ev st) (Tested F.design ·.2.2) := by
  cases x
  all_goals
    simp only [Bytes.step, Bytes.enter, Bytes.keepFirst, Bytes.badPoint, Bytes.publish, Bytes.invite, Bytes.hear, Bytes.openCoins, Bytes.disclose, Bytes.complain,
      Bytes.send, Bytes.roots, Bytes.accept, Bytes.admit, Bytes.deal, Bytes.bind, Bytes.openCoin, Bytes.combine, Bytes.commit, Bytes.openShare,
      Bytes.echoShare, Bytes.passOffset, Bytes.confirm, Bytes.store, askLine, Bytes.answer, Bytes.file, Bytes.testCell, Bytes.mend, Bytes.bare, Bytes.vouch,
      Bytes.holdBare, Bytes.drawSalt, Bytes.sendTerm, Bytes.sendVerdict, Bytes.testVerdict, Bytes.holdPadded]
    repeat' first
      | with_reducible first
        | refine (gives_setupRun h (by decide)).bind fun _ _ => ?_
        | refine gives_rowsRun.bind fun _ _ => ?_
        | refine (gives_rowsRun.orElse gives_rowsRun).bind fun _ _ => ?_
        | refine (((gives_run h).mono fun _ e => e.1).orElse ((gives_run h).mono fun _ e => e.1)).bind fun _ _ => ?_
        | refine (gives_need _).bind fun _ _ => ?_
        | refine .skip fun _ => ?_
        | exact gives_same h ..
        | exact gives_takeTask h _
        | exact gives_keepRow h ..
        | exact gives_keepRow h.dropRun ..
        | exact gives_hold h ..
        | exact .failure
        | refine .pure ?_
      | split
  case hear => exact h.putRun fun l => absurd l (Nat.not_succ_le_self 1)
  case openCoins => refine (h.put ?_).putRun ‹_›; exact h.1 _
  case accept => refine (h.dropRun.putSetup ?_).wrote rfl rfl ?_ <;> exact ‹_ ∧ _›.2
  case admit _ _ s a _ => refine (h.putSetup ?_).of rfl rfl; exact (h.1 _).2 _ s a
  case send | roots => exact h.putRun fun _ => ‹_ ∧ _›.1
  all_goals first
    | exact h
    | exact h.put (h.1 _)
    | exact h.dropRun.of rfl rfl
    | (refine (h.putRun fun _ K kind I i => ?_).of rfl rfl; exact (‹∀ _ _ _, _ ≠ _› K kind I i).elim)
    | (refine (h.put ?_).putRun fun l => absurd l (Nat.not_succ_le_zero 1); exact h.1 _)
attribute [local irreducible] Gives in
omit h in
theorem tested_bytesIdeal (P C k x ev) {z : State (On T) × Named (On T)} (h : Tested F.design z.1) :
    Gives (Bytes.idealStep (F := F) P C k x ev z) (Tested F.design ·.2.2.1) := by
  unfold Bytes.idealStep; dsimp only; split
  all_goals first | exact (tested_bytesStep h P C 0 _ ev).map fun _ e => e | skip
  all_goals repeat' first | exact .pure h | with_reducible refine .skip fun _ => ?_ | split
omit h in
theorem tested_world {σ : Type} {f : (ℕ → T.V) → Act (On T) → Proofs → σ → Bytes.Code F (List (Val (On T)) × List ℕ × σ)} {I : σ → Prop}
    (hf : ∀ k x ev s, I s → Gives (f k x ev s) (I ·.2.2)) (m z) (h : I z.1) : Leaves (I ·.2.1) (world f m z) := by
  unfold world; split
  · dsimp only; split
    exacts [leaves_map (hf _ _ _ _ h) fun | none, _ => h | some r, e => e r rfl, h]
  · exact h
  all_goals exact leaves_map (leaves_any _) fun _ _ => h
end
open Bytes in
/-- **Bytes.** After any moves and on any answers to the calls of honest code, in the real world and in the ideal world. -/
theorem tested_bytes (F : Frame T) (P : Public) (C : Picks (On T)) (α : Type) (A : @Network T α) :
    Leaves (Tested F.design ·.2.1) ((A P).serve (world (Bytes.step (F := F) P C)) ({}, 0)) ∧
    Leaves (Tested F.design ·.2.1.1) ((A P).serve (world (Bytes.idealStep (F := F) P C)) (({}, {}), 0)) :=
  ⟨leaves_serve (I := fun z : State (On T) × (ℕ → T.V) => Tested F.design z.1) (tested_world fun k x ev _ h => tested_bytesStep h P C k x ev) _ Tested.start,
    leaves_serve (I := fun z : (State (On T) × Named (On T)) × (ℕ → T.V) => Tested F.design z.1.1)
      (tested_world (I := fun z : State (On T) × Named (On T) => Tested F.design z.1) fun k x ev _ => tested_bytesIdeal P C k x ev) _ Tested.start⟩

end KeyMoves.Counters
