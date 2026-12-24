import Refine.Nunatak.Proof.WholeLink.Grows
import Refine.Nunatak.Proof.Link.Forged
import Refine.Nunatak.Proof.Dealer.Bits
/-! # One program of Statement.Batch in the run with drawn keys and in the forger's run -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 PairKey hiddenKey RState RandState Seed RAsk Bad Hook engine)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Sim LinkAsk Holder holder away leaves_bind leaves_true leaves_map leaves_mono)
open nunatak (Abort)
open Refine.Nunatak.Code (Rel Pairs)

abbrev Tag32 := Fin 32 → Fin 256
abbrev Drawn := Party × Sid → Option Tag32
def relink (B : Books) (l : Bytes → Bytes) : Books := { B with notes := { B.notes with link := l } }
def lifted {α : Type} (q : Above α) : Prog (Asking ⊕ LinkAsk) (Two Answering LinkAsk.Reply) α :=
  q.via fun y => call (R := Two Answering LinkAsk.Reply) (.inl y)
def inner {α : Type} (q : world.Prog α) : Prog (world.Q ⊕ Party × Sid) (Two world.R fun _ => Tag32) α := q.via fun e => e.elim
/-- Code.Sim, which also says where the first program ends once the second ends bad. -/
inductive Pace {α β : Type} (R : α → β → Prop) (P : α → Prop) (Bd : β → Prop) : world.Prog α → world.Prog β → Prop
  | ret {a b} : R a b → Pace R P Bd (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ x, Pace R P Bd (k x) (k' x)) → Pace R P Bd (.draw p k) (.draw p k')
  | bad {p q} : Leaves P p → Leaves Bd q → Pace R P Bd p q
section
variable {α β α' β' : Type} {R : α → β → Prop} {P : α → Prop} {Bd : β → Prop} {p : world.Prog α} {q : world.Prog β}
theorem Pace.bind (h : Pace R P Bd p q) {R' : α' → β' → Prop} {P' Bd'} {f : α → world.Prog α'} {g : β → world.Prog β'}
    (ok : ∀ a b, R a b → Pace R' P' Bd' (f a) (g b)) (s : ∀ a, P a → Leaves P' (f a)) (s' : ∀ b, Bd b → Leaves Bd' (g b)) :
    Pace R' P' Bd' (p >>= f) (q >>= g) := by
  induction h with
  | ret r => exact ok _ _ r
  | draw l _ ih => exact .draw l ih
  | bad a b => exact .bad (leaves_bind a s) (leaves_bind b s')
theorem Pace.weak (h : Pace R P Bd p q) {R' : α → β → Prop} {P' : α → Prop} (i : ∀ a b, R a b → R' a b) (j : ∀ a, P a → P' a) :
    Pace R' P' Bd p q := by
  induction h with
  | ret r => exact .ret (i _ _ r)
  | draw l _ ih => exact .draw l ih
  | bad a b => exact .bad (leaves_mono a j) b
theorem Pace.sim (h : Pace R P Bd p q) : Sim R Bd p q := by
  induction h with
  | ret r => exact .ret r
  | draw l _ ih => exact .draw l ih
  | bad _ b => exact .bad b
theorem Pace.first (h : Pace R P Bd p q) : Leaves (fun a => P a ∨ ∃ b, R a b) p := by
  induction h with
  | ret r => exact .inr ⟨_, r⟩
  | draw l _ ih => exact ih
  | bad a => exact leaves_mono a fun _ => .inl
theorem Pace.after (h : Sim (fun b a => R a b) (fun _ => False) q p) {R' : α' → β' → Prop} {P' Bd'} {f : α → world.Prog α'}
    {g : β → world.Prog β'} (ok : ∀ a b, R a b → Pace R' P' Bd' (f a) (g b)) : Pace R' P' Bd' (p >>= f) (q >>= g) := by
  induction h with
  | ret r => exact ok _ _ r
  | draw l _ ih => exact .draw l ih
  | bad b => exact absurd b (Code.never _)
theorem Pace.both {L : α → Prop} (h : Leaves L p) {R' : α' → β' → Prop} {P' Bd'} {f : α → world.Prog α'} {g : α → world.Prog β'}
    (ok : ∀ a, L a → Pace R' P' Bd' (f a) (g a)) : Pace R' P' Bd' (p >>= f) (p >>= g) :=
  Pace.after (R := fun a b => b = a ∧ L b) (Code.Sim.refl h) fun _ _ r => r.1 ▸ ok _ r.2
end
/-- The board, the records and the MAC. -/
structure Play extends Board where (ρ : Records) (mac : Mac)
namespace Play
variable (Y : Play) {α β : Type}
abbrev parties := Y.toBoard.host Y.ρ
/-- The parties, which show a key of their own drawing for a batch of two honest signers. -/
def keyed (x : Asking) (u : Engines) : Prog (world.Q ⊕ Party × Sid) (Two world.R fun _ => Tag32) (Answering x × Engines) :=
  (shows Y.c x u).elim (inner (Y.parties x u)) fun y => call (R := Two world.R fun _ => Tag32) (.inr y) >>= fun k =>
    (fun r => (swap Y.c (fun _ => toB32 (.ofFn k)) x u r.1, r.2)) <$> inner (Y.parties x u)
def left (q : Above α) (u : Engines) (D : Drawn) : world.Prog ((α × Engines) × Drawn) :=
  (q.serve Y.keyed u).serve (keeps fun _ => unif Tag32) D
def right (q : Prog (Asking ⊕ LinkAsk) (Two Answering LinkAsk.Reply) α) (u : Engines) (S : Holder) :
    world.Prog ((α × Engines) × Holder) :=
  (q.serve (keeping Y.c (fun x u => Code.closed (Y.parties x u)) fun y => call y) u).serve (holder Y.mac) S
theorem left_bind (q : Above α) (f : α → Above β) (u D) :
    Y.left (q >>= f) u D = Y.left q u D >>= fun r => Y.left (f r.1.1) r.1.2 r.2 := by unfold left; rw [serve_seq, serve_seq]
theorem right_bind (q) (f : α → Prog _ _ β) (u S) :
    Y.right (q >>= f) u S = Y.right q u S >>= fun r => Y.right (f r.1.1) r.1.2 r.2 := by unfold right; rw [serve_seq, serve_seq]
theorem left_map (q : Above α) (f : α → β) (u D) : Y.left (f <$> q) u D = (fun r => ((f r.1.1, r.1.2), r.2)) <$> Y.left q u D := by
  unfold left; rw [serve_map, serve_map]
theorem right_map (q) (f : α → β) (u S) : Y.right (f <$> q) u S = (fun r => ((f r.1.1, r.1.2), r.2)) <$> Y.right q u S := by
  unfold right; rw [serve_map, serve_map]
theorem serve_inner (x : world.Prog α) (D : Drawn) : (inner x).serve (keeps fun _ => unif Tag32) D = (·, D) <$> x := by
  induction x with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask e => exact e.elim
theorem left_call {x u} (e : shows Y.c x u = none) (D) : Y.left (call x) u D = (·, D) <$> Y.parties x u := by
  unfold left; rw [serve_call, keyed, e]; exact serve_inner ..
theorem right_call {x u} (e : shows Y.c x u = none) (S) : Y.right (lifted (call x)) u S = (·, S) <$> Y.parties x u := by
  unfold right lifted; rw [via_call, serve_call, keeping, e, Option.elim, ite_self]; exact Code.serve_closed ..
theorem off_left (q : Above α) {u} (h : Off u) (D) : Leaves (fun r => Off r.1.2) (Y.left q u D) := by
  have a (x u) (h : Off u) : Leaves (fun r => Off r.2) (inner (Y.parties x u)) := by
    have : Leaves (fun r => Off r.2) (Y.parties x u) := off_host _ _ _ _ _ _ _ x (v := u) h
    generalize Y.parties x u = p at this
    induction p with
    | ret => exact this
    | draw l k ih => exact fun b => ih b (this b)
    | ask e => exact e.elim
  refine Code.leaves_serve (P := fun r : α × Engines => Off r.2) (Code.leaves_serve_inv (fun x u h => ?_) q h) _ D
  unfold keyed
  cases shows Y.c x u
  exacts [a x u h, leaves_bind (leaves_true _) fun _ _ => leaves_map (a x u h)]
/-- The forger's run is past a slip, after at most n tests and d keys. -/
def Dead (n d : ℕ) (a : (α × Engines) × Holder) : Prop := Off a.1.2 ∧ a.2.keys.length ≤ d ∧ a.2.tests ≤ n
theorem dead_right (q : Prog (Asking ⊕ LinkAsk) (Two Answering LinkAsk.Reply) α) {n d u S} (h : Off u) (a : S.keys.length ≤ d)
    (b : S.tests ≤ n) : Leaves (Dead n d) (Y.right q u S) := by
  induction q generalizing u with
  | ret => exact ⟨h, a, b⟩
  | draw l k ih => exact fun x => ih x h
  | ask x k ih =>
    rw [show Prog.ask x k = call x >>= k from rfl, right_bind]
    refine leaves_bind (P := fun r => Off r.1.2 ∧ r.2 = S) ?_ fun r w => w.2 ▸ ih _ w.1
    unfold right
    rw [serve_call]
    rcases x with x | y <;> rw [keeping, if_pos (show Bad u.1.1 ∨ u.2 from h)]
    · rw [Code.serve_closed]
      exact leaves_map (leaves_mono (off_host _ _ _ _ _ _ _ x (v := u) h) fun _ o => ⟨o, rfl⟩)
    · exact ⟨h, rfl⟩

/-- The run has this request and name. -/
def Named (z : Z) (run : ℕ) (plan : nunatak.engine.Plan) (rq : Request) (sid : Sid) : Prop :=
  IsPlan plan rq.plan ∧ (rq, sid) ∈ z.names ∧ ∃ r ∈ z.runs[run]?, r.request = some rq ∧ r.sid = some sid
def Fits (z : Z) : Batch.Stage → Prop
  | .begun run plan m n₁ => IsPlan plan m ∧ ∃ r ∈ z.runs[run]?, r.plan = m ∧ r.own = n₁
  | .asked run plan rq | .joined run plan rq => Named z run plan rq (Y.T.1 (.sid rq))
  | .running run plan rq sid => Named z run plan rq sid
theorem Named.grow {z z' run plan rq sid} (g : Grows z z') (h : Named z run plan rq sid) : Named z' run plan rq sid := by
  obtain ⟨a, b, r, e, q, s⟩ := h
  obtain ⟨r', e', m, p, o, k⟩ := g.runs run r e
  have k := k (by unfold Nunatak.Engine.Run.request at q; cases w : r.other <;> simp_all)
  exact ⟨a, g.names b, r', e', by unfold Nunatak.Engine.Run.request at q ⊢; rw [m, p, o, k.1]; exact q, k.2.trans s⟩
theorem Fits.grow {z z' s} (g : Grows z z') (h : Y.Fits z s) : Y.Fits z' s := by
  cases s with
  | begun =>
    obtain ⟨a, r, e, p, o⟩ := h
    obtain ⟨r', e', -, p', o', -⟩ := g.runs _ r e
    exact ⟨a, r', e', p'.trans p, o'.trans o⟩
  | _ => exact Named.grow g h
/-- The two runs after n tests and d batches, with δ runs that the books have not counted yet. -/
structure Good (δ n d : ℕ) (B : Books) (u : Engines) (D : Drawn) (l : Bytes → Bytes) (S : Holder) : Prop where
  rel : Rel Y.c B.notes.names n B.notes (masked Y.c { B.notes with link := l }) S
  stages : ∀ p, ∀ s ∈ B.stage p, Y.Fits u.1.1 s
  runs : B.runs + δ = u.1.1.runs.length
  one : One u.1.1
  origin : ∀ sid, ∀ y ∈ B.notes.names.plans[B.notes.names.batch sid]?, IsRoles y.2.roles y.1 ∧
    ∃ rq sd, (rq, sd) ∈ u.1.1.names ∧ sid = b64Bytes sd ∧ y.1 = rq.plan.roles
  fresh : ∀ y, b64Bytes y.2 ∉ B.notes.names.batches → D y = none
  count : B.notes.names.batches.length ≤ d
def Out (δ n d : ℕ) (G : α → Z → Prop) (a : ((Except (Option Abort) α × Books) × Engines) × Holder)
    (b : ((Except (Option Abort) α × Books) × Engines) × Drawn) : Prop :=
  ∃ l, a.1 = ((b.1.1.1, relink b.1.1.2 l), b.1.2) ∧ match b.1.1.1 with
    | .ok v => Y.Good δ n d b.1.1.2 b.1.2 b.2 l a.2 ∧ G v b.1.2.1.1
    | .error _ => Y.Good 0 n d b.1.1.2 b.1.2 b.2 l a.2
def Duo (δ δ' k : ℕ) (F : Z → Prop) (x : Act α) (G : α → Z → Prop) : Prop := ∀ n d B u D l S, Y.Good δ n d B u D l S → F u.1.1 →
  Pace (Y.Out δ' n (d + k) G) (Dead n (d + k)) (fun b => Off b.1.2) (Y.right (lifted (x.run.run (relink B l))) u S)
    (Y.left (x.run.run B) u D)
variable {Y} {δ δ' δ'' n d k j : ℕ} {B : Books} {u : Engines} {D : Drawn} {l : Bytes → Bytes} {S : Holder} {F F' : Z → Prop}
  {G G' : α → Z → Prop} {H : β → Z → Prop}
theorem Good.more (g : Y.Good δ n d B u D l S) {n' d'} (a : n ≤ n') (b : d ≤ d') : Y.Good δ n' d' B u D l S :=
  ⟨g.rel.more a, g.stages, g.runs, g.one, g.origin, g.fresh, g.count.trans b⟩
theorem Good.grow (g : Y.Good δ n d B u D l S) {u' : Engines} (a : Grows u.1.1 u'.1.1) (e : B.runs + δ' = u'.1.1.runs.length) :
    Y.Good δ' n d B u' D l S := ⟨g.rel, fun p s h => (g.stages p s h).grow Y a, e, a.one g.one,
  fun s y h => ⟨(g.origin s y h).1, by obtain ⟨rq, sd, x, w⟩ := (g.origin s y h).2; exact ⟨rq, sd, a.names x, w⟩⟩, g.fresh, g.count⟩
theorem Good.stop (g : Y.Good δ n d B u D l S) (o : Off u) {γ : Type} {R n' d'} (a : n ≤ n') (b : d ≤ d') (q) (q' : Above γ) :
    Pace R (Dead (α := γ) n' d') (fun b => Off b.1.2) (Y.right q u S) (Y.left q' u D) :=
  .bad (Y.dead_right q o (g.rel.fresh.2.trans (g.count.trans b)) (g.rel.tests.trans a)) (Y.off_left _ o _)
theorem Duo.mono {x : Act α} (h : Y.Duo δ δ' k F x G) (f : ∀ z, F' z → F z) (g : ∀ a z, G a z → G' a z) (e : k ≤ j) :
    Y.Duo δ δ' j F' x G' := fun n d B u D l S i p => (h n d B u D l S i (f _ p)).weak (fun a b ⟨l', x, y⟩ => ⟨l', x, by
  revert y; cases b.1.1.1
  exacts [fun y => y.more le_rfl (by omega), fun y => ⟨y.1.more le_rfl (by omega), g _ _ y.2⟩]⟩)
  fun _ x => ⟨x.1, x.2.1.trans (by omega), x.2.2⟩
theorem seq {x : Act α} (h : Y.Duo δ δ' k F x G) {f : Except (Option Abort) α × Books → Above (Except (Option Abort) β × Books)}
    {m} (i : Y.Good δ n d B u D l S) (p : F u.1.1) (hm : d + k ≤ m) (ok : ∀ a b, Y.Out δ' n (d + k) G a b →
      Pace (Y.Out δ'' n m H) (Dead n m) (fun b => Off b.1.2) (Y.right (lifted (f a.1.1)) a.1.2 a.2) (Y.left (f b.1.1) b.1.2 b.2)) :
    Pace (Y.Out δ'' n m H) (Dead n m) (fun b => Off b.1.2)
      (Y.right (lifted (x.run.run (relink B l) >>= f)) u S) (Y.left (x.run.run B >>= f) u D) := by
  rw [lifted, via_bind, right_bind, left_bind]
  exact (h n d B u D l S i p).bind ok (fun a o => Y.dead_right _ o.1 (o.2.1.trans hm) o.2.2) fun b o => Y.off_left _ o _
theorem Duo.bind {x : Act α} {f : α → Act β} (h : Y.Duo δ δ' k F x G) (hf : ∀ a, Y.Duo δ' δ'' j (G a) (f a) H) :
    Y.Duo δ δ'' (k + j) F (x >>= f) H := fun n d B u D l S i p => by
  rw [ex_bind, ex_bind]
  refine seq h i p (by omega) fun a b ⟨l', e, o⟩ => ?_
  rcases b with ⟨⟨⟨v | v, B'⟩, u'⟩, D'⟩ <;> rw [e]
  · exact .ret ⟨l', rfl, Good.more o le_rfl (by omega)⟩
  · exact Nat.add_assoc .. ▸ hf v n _ B' u' D' l' a.2 o.1 o.2
theorem Duo.tryCatch {x : Act α} {f : Option Abort → Act α} (h : Y.Duo δ δ' k F x G)
    (hf : ∀ e, Y.Duo 0 δ' 0 (fun _ => True) (f e) G) : Y.Duo δ δ' k F (tryCatch x f) G := fun n d B u D l S i p => by
  show Pace _ _ _ (Y.right (lifted (x.run.run (relink B l) >>= _)) u S) (Y.left (x.run.run B >>= _) u D)
  refine seq h i p (by omega) fun a b ⟨l', e, o⟩ => ?_
  rcases b with ⟨⟨⟨v | v, B'⟩, u'⟩, D'⟩ <;> rw [e]
  · exact hf v n _ B' u' D' l' a.2 o trivial
  · exact .ret ⟨l', rfl, o⟩
/-- A program that asks nothing. -/
theorem Duo.quiet {x : Act α} (h : ∀ n d B u D l S, Y.Good δ n d B u D l S → F u.1.1 → ∃ e B', x.run.run B = pure (e, B') ∧
    (Off u ∨ ∃ l', x.run.run (relink B l) = pure (e, relink B' l') ∧ Y.Out δ' n (d + k) G (((e, relink B' l'), u), S) (((e, B'), u), D))) :
    Y.Duo δ δ' k F x G := fun n d B u D l S i p => by
  obtain ⟨e, B', a, o | ⟨l', b, o⟩⟩ := h n d B u D l S i p
  · exact i.stop o le_rfl (by omega) _ _
  · rw [a, b]; exact .ret o
theorem Duo.pure (a : α) : Y.Duo δ δ 0 F (pure a) fun v z => v = a ∧ F z :=
  .quiet fun _ _ B _ _ l _ i p => ⟨_, B, rfl, .inr ⟨l, rfl, l, rfl, i, rfl, p⟩⟩
theorem Duo.throw (e) : Y.Duo 0 δ' k F (throw e : Act α) G :=
  .quiet fun _ _ B _ _ l _ i _ => ⟨_, B, rfl, .inr ⟨l, rfl, l, rfl, Good.more i le_rfl (by omega)⟩⟩
theorem Duo.throw_bind (e) (f : α → Act β) : Y.Duo 0 δ' k F (MonadExcept.throw e >>= f) H := .throw e
theorem Duo.ite (c : Prop) [Decidable c] {x y : Act α} (a : Y.Duo δ δ' k F x G) (b : Y.Duo δ δ' k F y G) :
    Y.Duo δ δ' k F (if c then x else y) G := by split; exacts [a, b]
/-- A read of the books that does not look at the links. -/
theorem Duo.get {f : Books → Act α} (e : ∀ B l, f (relink B l) = f B)
    (h : ∀ B, Y.Duo δ δ' k (fun z => F z ∧ ∀ p, ∀ s ∈ B.stage p, Y.Fits z s) (f B) G) : Y.Duo δ δ' k F (get >>= f) G :=
  fun n d B u D l S i p => by
    have := h B n d B u D l S i ⟨p, i.stages⟩
    rw [← e B l] at this
    rw [e B l] at this
    show Pace _ _ _ (Y.right (lifted ((f (relink B l)).run.run (relink B l))) u S) (Y.left ((f B).run.run B) u D)
    rw [e B l]; exact this
theorem Duo.change {f : Books → Books} (e : ∀ B l, f (relink B l) = relink (f B) l)
    (h : ∀ n d B u D l S, Y.Good δ n d B u D l S → F u.1.1 → Y.Good δ n d (f B) u D l S) :
    Y.Duo δ δ 0 F (modify f) fun _ => F :=
  .quiet fun n d B u D l S i p => ⟨.ok (), f B, rfl, .inr ⟨l, by rw [← e]; rfl, l, rfl, h n d B u D l S i p, p⟩⟩
theorem Duo.note (p) {f : Note → Note} (h : ∀ n, (f n).batches ⊆ n.batches) : Y.Duo δ δ 0 F (note p f) fun _ => F :=
  .change (fun _ _ => rfl) fun _ _ _ _ _ _ _ i _ =>
    ⟨i.rel.upd p fun b x => i.rel.held p b (h _ x), i.stages, i.runs, i.one, i.origin, i.fresh, i.count⟩
theorem Duo.enter (p) {s : Option Batch.Stage} (h : ∀ z, F z → ∀ x ∈ s, Y.Fits z x) : Y.Duo δ δ 0 F (enter p s) fun _ => F :=
  (Duo.change (f := fun B => { B with stage := update B.stage p s }) (fun _ _ => rfl) fun _ _ B _ _ _ _ i a => ⟨i.rel, fun q x e => by
    by_cases w : q = p
    · subst w; exact h _ a x (by simpa using e)
    · exact i.stages q x (by simpa [update_of_ne w] using e), i.runs, i.one, i.origin, i.fresh, i.count⟩).bind
    fun _ => .note p (f := ({ · with working := s.map Batch.Stage.work })) fun _ => List.Subset.refl _
theorem Duo.see (p sid) : Y.Duo δ δ 0 F (see p sid) fun _ => F :=
  .change (fun _ _ => rfl) fun _ _ _ _ _ _ _ i _ => ⟨i.rel, i.stages, i.runs, i.one, i.origin, i.fresh, i.count⟩
theorem Duo.newRun : Y.Duo 1 0 0 F newRun fun v z => v + 1 = z.runs.length ∧ F z :=
  .quiet fun _ _ B _ _ l _ i p => ⟨.ok B.runs, { B with runs := B.runs + 1 }, rfl, .inr ⟨l, rfl, l, rfl,
    ⟨i.rel, i.stages, i.runs, i.one, i.origin, i.fresh, i.count⟩, i.runs, p⟩⟩
/-- A call of the parties that shows no key. -/
theorem Duo.call (x : Asking) (k : ∀ u, shows Y.c x u = none) {f : Answering x → Except (Option Abort) α}
    (h : ∀ u : Engines, F u.1.1 → Leaves (fun r => Grows u.1.1 r.2.1.1 ∧ match f r.1 with
      | .ok v => r.2.1.1.runs.length = u.1.1.runs.length + δ' ∧ G v r.2.1.1
      | .error _ => r.2.1.1.runs.length = u.1.1.runs.length) (Y.parties x u)) {y : Act α}
    (e : ∀ B, y.run.run B = (fun a => (f a, B)) <$> call x) : Y.Duo 0 δ' 0 F y G := fun n d B u D l S i p => by
  rw [e, e, lifted, via_map, right_map, left_map, Y.left_call (k u), ← lifted, Y.right_call (k u), Functor.map_map, Functor.map_map,
    ← bind_pure_comp, ← bind_pure_comp]
  refine Pace.both (h u p) fun a ⟨g, w⟩ => ?_
  refine .ret ⟨l, rfl, ?_⟩
  have := i.runs
  revert w; dsimp only; cases f a.1
  exacts [fun w => i.grow g (by omega), fun w => ⟨i.grow g (by omega), w.2⟩]
end Play

end Refine.Nunatak.Whole
