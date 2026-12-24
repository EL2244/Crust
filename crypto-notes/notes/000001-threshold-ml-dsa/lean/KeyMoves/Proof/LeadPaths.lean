import KeyMoves.Proof.SetupFacts
import KeyMoves.Proof.Born

/-! # Paths of programs, and courses that go on under keys that are handed in -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k k' : ℕ → T.V} {st st' : State T} {tr : List (State T)} {x : Act T} {α β σ : Type}
  {ok : Pos T → Val T → Prop} {t : Pos T → Val T}

/-- Some draws, and answers of the table that `ok` allows, lead to this result. -/
def Leads (ok : Pos T → Val T → Prop) : Tab T α → α → Prop
  | .ret a, b => a = b
  | .draw _ k, b => ∃ x, Leads ok (k x) b
  | .ask z k, b => ∃ v, ok z v ∧ Leads ok (k v) b
/-- The answers of one table. -/
abbrev On (t : Pos T → Val T) : Pos T → Val T → Prop := fun z v => t z = v
theorem leads_bind (p : Tab T α) (f : α → Tab T β) (b : β) : Leads ok (p >>= f) b ↔ ∃ a, Leads ok p a ∧ Leads ok (f a) b := by
  show Leads ok (p.bind f) b ↔ _
  induction p with
  | ret a => simp [Prog.bind, Leads]
  | draw p k ih => simp only [Prog.bind, Leads, ih]; exact ⟨fun ⟨x, a, h, h'⟩ => ⟨a, ⟨x, h⟩, h'⟩, fun ⟨a, ⟨x, h⟩, h'⟩ => ⟨x, a, h, h'⟩⟩
  | ask z k ih =>
    simp only [Prog.bind, Leads, ih]; exact ⟨fun ⟨x, o, a, h, h'⟩ => ⟨a, ⟨x, o, h⟩, h'⟩, fun ⟨a, ⟨x, o, h⟩, h'⟩ => ⟨x, o, a, h, h'⟩⟩
theorem leads_pure (a b : α) : Leads ok (pure a) b ↔ a = b := Iff.rfl
theorem leads_map (f : α → β) (p : Tab T α) (b : β) : Leads ok (f <$> p) b ↔ ∃ a, Leads ok p a ∧ f a = b := leads_bind p (fun a => pure (f a)) b
theorem Leads.can {p : Tab T α} {a} (h : Leads ok p a) : TabCan p a := by
  induction p with
  | ret => exact h
  | draw p k ih => obtain ⟨x, h⟩ := h; exact ⟨x, ih x h⟩
  | ask z k ih => obtain ⟨x, -, h⟩ := h; exact ⟨x, ih x h⟩
theorem TabCan.leads {p : Tab T α} {a} (h : TabCan p a) : Leads (fun _ _ => True) p a := by
  induction p with
  | ret => exact h
  | draw p k ih => obtain ⟨x, h⟩ := h; exact ⟨x, ih x h⟩
  | ask z k ih => obtain ⟨x, h⟩ := h; exact ⟨x, trivial, ih x h⟩
theorem leads_on {p : Tab T α} (hp : NoDraw p) {a} : Leads (On t) p a ↔ tabVal t p = some a := by
  induction p with
  | ret => simp [Leads, tabVal]
  | draw => exact hp.elim
  | ask z k ih => simp only [Leads, tabVal, exists_eq_left', ih _ (hp _)]
theorem Plain.leads_on {c : Code T α} (h : Plain c) {o} : Leads (On t) c.run o ↔ val t c = o := by
  rw [KeyMoves.leads_on h, h.tabVal_run, Option.some.injEq]
/-- What each call of the host keeps, a run of an environment keeps. -/
theorem leads_serve {h : Act T → σ → Tab T (Reply T × σ)} {P : σ → Prop} (keep : ∀ x s r, P s → Leads ok (h x s) r → P r.2) {A : Environment T α} {s b}
    (hs : P s) (e : Leads ok (A.serve h s) b) : P b.2 := by
  induction A generalizing s with
  | ret a => cases e; exact hs
  | draw p f ih => obtain ⟨y, e⟩ := e; exact ih y hs e
  | ask y f ih => obtain ⟨r, a, e⟩ := (leads_bind ..).1 e; exact ih _ (keep _ _ _ hs a) e

/-- The code refuses on no answers of the table. -/
def Sure (c : Code T α) : Prop := ¬ TabCan c.run none
theorem Sure.pure (a : α) : Sure (pure a : Code T α) := nofun
theorem Sure.bind {c : Code T α} {f : α → Code T β} (h : Sure c) (hf : ∀ a, Can c a → Sure (f a)) : Sure (c >>= f) := fun e => by
  rw [run_bind, tabCan_bind] at e
  obtain ⟨_ | a, e, e'⟩ := e
  exacts [h e, hf a e e']
theorem Sure.guard {P : Prop} [Decidable P] {f : Unit → Code T β} (h : P) (hf : Sure (f ())) : Sure (guard P >>= f) :=
  .bind (by rw [_root_.guard, if_pos h]; exact .pure _) fun _ _ => hf
theorem Sure.some {o : Option α} {a} {f : α → Code T β} (h : o = some a) (hf : Sure (f a)) : Sure (some? o >>= f) :=
  .bind (by subst h; exact .pure _) fun b e => by cases h.symm.trans e; exact hf
theorem Sure.read (key : Key T) (w : Word T) : Sure (read D key w) := fun ⟨_, e⟩ => nomatch e
theorem Sure.mapM {X : Type} {l : List X} {g : X → Code T α} (h : ∀ y ∈ l, Sure (g y)) : Sure (l.mapM g) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact .bind (h a (by simp)) fun _ _ => .bind (ih fun y hy => h y (by simp [hy])) fun _ _ => .pure _
theorem State.Sits.code {p K j} (h : st.Sits D p K j) : st.seat D p = pure (K, j) := by
  simp only [State.seat, h.named, h.gone, h.seat, and_self, guard, if_true]; rfl
theorem State.Member.code {p K j G} (h : st.Member D p K j G) : st.member D p = pure (K, j, G) := by
  simp only [State.member, h.toSits.code, h.gen]; rfl
theorem State.Live.code {p n r} (h : st.Live D p n r) : st.run D p n r.step = pure r := by
  obtain ⟨K, j, a⟩ := h.sits
  simp only [State.run, a.code, h.run]
  show (guard (r.step = r.step) >>= fun _ => pure r : Code T _) = _
  rw [guard, if_pos rfl]; rfl

theorem Agree.back {s : State T} (e : Agree st.births k k') (h : Before s st) : Agree s.births k k' := fun g hg => e g (isSome_keeps h hg)
theorem Trace.rekey (h : Trace D C k (st :: tr)) : Agree st.births k k' → Trace D C k' (st :: tr) :=
  h.onHead (fun _ => .start) (fun _ _ ih e => .stay (ih e)) fun _ _ _ _ _ _ ih c e =>
    .step (ih (e.back c.did.before)) (step_keys (.inr (e.back c.did.before)) ▸ c)
theorem TraceOn.rekey (h : TraceOn D C k t (st :: tr)) (e : Agree st.births k k') : TraceOn D C k' t (st :: tr) := by
  generalize f : st :: tr = l at h
  induction h generalizing st tr with
  | start => exact .start
  | stay _ ih => cases f; exact .stay (ih e rfl)
  | step _ c ih => cases f; have b := e.back (Did.of_val c).before; exact .step (ih b rfl) (step_keys (.inr b) ▸ c)
/-- One act in the world with keys that are handed in. -/
theorem leads_keyed {r} (e : Leads ok (keyed (real D C) x (st, k)) r) : (r = (none, st, k) ∧ Leads ok (step D C (x.handed k) x st).run none) ∨
    ∃ out, r.1 = some (out, r.2.1.logs) ∧ r.2.2 = x.handed k ∧ Agree st.births k r.2.2 ∧ Leads ok (step D C r.2.2 x st).run (some (out, r.2.1)) := by
  rw [keyed_eq, leads_map] at e
  obtain ⟨b, e, rfl⟩ := e
  rw [real, host, leads_map] at e
  obtain ⟨_ | ⟨o, s⟩, e, rfl⟩ := e
  · exact .inl ⟨rfl, e⟩
  · refine .inr ⟨o, rfl, rfl, fun g hg => ?_, e⟩
    have := enrol_keeps (D := D) (st.births, k) x hg
    rw [← (step_enrol k).1 _ e.can] at this
    exact this.2.symm
/-- The real world can reach this state with these keys. -/
def Reached (D : Design T) (C : Picks T) (z : State T × (ℕ → T.V)) : Prop := ∃ tr, Trace D C z.2 (z.1 :: tr)
theorem Reached.keyed {z r} (h : Reached D C z) (e : Leads ok (keyed (real D C) x z) r) :
    Reached D C r.2 ∧ (r.2 = z ∨ ∃ tr, Trace D C r.2.2 (z.1 :: tr) ∧ Did D C r.2.2 z.1 x r.2.1) := by
  obtain ⟨tr, h⟩ := h
  rcases leads_keyed e with ⟨rfl, -⟩ | ⟨o, -, -, a, e⟩
  · exact ⟨⟨tr, h⟩, .inl rfl⟩
  · exact ⟨⟨_, .step (h.rekey a) e.can⟩, .inr ⟨tr, h.rekey a, Can.did e.can⟩⟩

end KeyMoves
