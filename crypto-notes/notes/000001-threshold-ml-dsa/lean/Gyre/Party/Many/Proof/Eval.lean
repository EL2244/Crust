import Gyre.Party.Many.Proof.Couple
/-! # The law of the translator's code beside the parties with typed inputs, on fixed tables -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public)
open Gyre.Records.Typed (In Node Code)
open Gyre.Records.Typed.Linking (seatsOf seatsOf_own)
open Gyre.Party.Bridge (Width wd su Seed32 bitsOf bytesOf digestOf digestBytes mat Sizes overlay)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} (H : Bytes → Out) (E : Rho → Mat) (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table)
  (z : Ring p (primitives p κ K)) (h : (x : Service p.N (primitives p κ K)) → TBook p κ K → PMF (x.Reply × TBook p κ K))

/-- Typed code and the translator's code, on the service `h`. -/
def rc (c : Code p (primitives p κ K) α) (b : TBook p κ K) : PMF (α × TBook p κ K) := lawWith (fixedN gt h) c b
def rt (c : Tr p κ K α) (d : Desk p) (s : TState p κ K) (b : TBook p κ K) : PMF (((α × Desk p) × TState p κ K) × TBook p κ K) :=
  rc gt h (((c.run d).via (onTable κ gp)).serve (Records.Typed.answer enc (mat E) su H E z.public) s) b
variable {H E gt gp z h} {d : Desk p} {s : TState p κ K} {b : TBook p κ K}
theorem rightMove_eq (Ends mv) : rightMove κ H E Ends gt gp z mv d s b =
    rt H E gt gp { z with drawn := s.seeds, seat := seatsOf s.procs } (tabSvc { z with drawn := s.seeds, seat := seatsOf s.procs })
      (answerM κ K wd H E Ends z.public mv) d s b := rfl
theorem rc_pure (a : α) : rc gt h (pure a) b = .pure (a, b) := rfl
theorem rc_bind (c : Code p (primitives p κ K) α) (f : α → Code p (primitives p κ K) β) : rc gt h (c >>= f) b = (rc gt h c b).bind fun r => rc gt h (f r.1) r.2 :=
  lawWith_seq ..
theorem rc_map (c : Code p (primitives p κ K) α) (f : α → β) : rc gt h (f <$> c) b = (rc gt h c b).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, rc_bind]; rfl
theorem rc_hash (x : Node p (primitives p κ K)) : rc gt h (Records.Typed.hash x) b = .pure (gt (.hash x), b) := lawWith_call ..
theorem rc_use (x : Service p.N (primitives p κ K)) : rc gt h (Records.Typed.use x) b = h x b := lawWith_call ..
theorem rc_nonce (n i t e) : rc gt h (Records.Typed.ask (.nonce n i t e)) b = (unif Digest).map fun v => (v, b) := lawWith_call ..
theorem real_sign {i} (hi : i ∉ p.C) (m) : tabSvc z (.sign i m) b = (unif Seed32).map fun r =>
    (some (κ.sign (z.id i).2 m (List.ofFn r)), { b with signed := (i, m) :: b.signed }) := by
  simp only [tabSvc, realSvc, Records.service, Records.serveWith, hi, if_false]
  show (unif Seed32).bind _ = _; rfl
theorem real_key (a) : tabSvc z (.key a) b = .pure ((z.kem a).1, { b with shown := a :: b.shown }) := rfl
theorem rt_pure (a : α) : rt H E gt gp z h (pure a) d s b = .pure (((a, d), s), b) := rfl
theorem rt_bind (c : Tr p κ K α) (f : α → Tr p κ K β) : rt H E gt gp z h (c >>= f) d s b =
    (rt H E gt gp z h c d s b).bind fun r => rt H E gt gp z h (f r.1.1.1) r.1.1.2 r.1.2 r.2 := by
  show rc gt h (Prog.serve _ (Prog.via _ (c.run d >>= fun y => (f y.1).run y.2)) s) b = _
  rw [via_bind, serve_seq, rc_bind]; rfl
theorem rt_map (c : Tr p κ K α) (f : α → β) : rt H E gt gp z h (f <$> c) d s b =
    (rt H E gt gp z h c d s b).map fun r => (((f r.1.1.1, r.1.1.2), r.1.2), r.2) := by rw [map_eq_pure_bind, rt_bind]; rfl
theorem rt_get (f : Desk p → Tr p κ K β) : rt H E gt gp z h (get >>= f) d s b = rt H E gt gp z h (f d) d s b := rfl
theorem rt_modify (g : Desk p → Desk p) (f : Unit → Tr p κ K β) : rt H E gt gp z h (modify g >>= f) d s b = rt H E gt gp z h (f ()) (g d) s b := rfl
theorem rt_draw {γ : Type} [Fintype γ] [Nonempty γ] (f : γ → Tr p κ K β) :
    rt H E gt gp z h (drawT κ K >>= f) d s b = (unif γ).bind fun a => rt H E gt gp z h (f a) d s b := rfl
theorem rt_move (mv) (f : _ → Tr p κ K β) : rt H E gt gp z h (moveT κ K mv >>= f) d s b =
    (rc gt h (Records.Typed.drive enc (mat E) su H E z.public mv s) b).bind fun r => rt H E gt gp z h (f r.1.1) d r.1.2 r.2 := rc_bind ..
/-- The code has the value `a` and changes nothing. -/
def Val (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) (d : Desk p) (c : Tr p κ K α) (a : α) : Prop :=
  ∀ H E z h s b, rt H E gt gp z h c d s b = .pure (((a, d), s), b)
theorem Val.step {c : Tr p κ K α} {a} (v : Val gt gp d c a) (f : α → Tr p κ K β) :
    rt H E gt gp z h (c >>= f) d s b = rt H E gt gp z h (f a) d s b := by rw [rt_bind, v, PMF.pure_bind]
theorem Val.pure (a : α) : Val gt gp d (pure a) a := fun _ _ _ _ _ _ => rfl
theorem Val.bind {c : Tr p κ K α} {f : α → Tr p κ K β} {a e} (v : Val gt gp d c a) (w : Val gt gp d (f a) e) : Val gt gp d (c >>= f) e :=
  fun _ _ _ _ _ _ => (v.step f).trans (w ..)
theorem Val.map {c : Tr p κ K α} {a} (f : α → β) (v : Val gt gp d c a) : Val gt gp d (f <$> c) (f a) := by
  rw [map_eq_pure_bind]; exact v.bind (.pure _)
theorem Val.mapM {f : β → Tr p κ K α} {φ : β → α} (l : List β) (v : ∀ e ∈ l, Val gt gp d (f e) (φ e)) : Val gt gp d (l.mapM f) (l.map φ) := by
  induction l with
  | nil => simp only [List.mapM_nil]; exact .pure _
  | cons e l ih => simp only [List.mapM_cons]; exact (v e (.head _)).bind ((ih fun e h => v e (.tail _ h)).bind (.pure _))
theorem val_fresh (x : Label × Bytes) : Val gt gp d (fresh κ K x) (gp.at x.1 x.2) := by
  unfold fresh Table.at; split <;> exact fun _ _ _ _ _ _ => rfl
theorem val_ask {y : In p (primitives p κ K)} {x} (e : encode κ K wd y = some x) : Val gt gp d (askT κ K y) (gt y) := fun _ _ _ _ _ _ => by
  cases y
  case nonce => cases e
  all_goals exact PMF.pure_bind _ _
theorem val_hashB (x : Label × Bytes) : Val gt gp d (hashB κ K wd x)
    ((disclosed d x.1 x.2).elim ((glued κ wd gt gp).at x.1 x.2) fun k => overlay x.1 k (gp.at x.1 x.2)) := by
  refine (val_fresh x).bind fun _ _ _ _ _ _ => (rt_get _).trans ?_
  cases disclosed d x.1 x.2 with
  | some k => rfl
  | none =>
    have e : (glued κ wd gt gp).at x.1 x.2 = match decode κ K wd x with | some y => lift κ K y x.1 (gt y) (gp.at x.1 x.2) | none => gp.at x.1 x.2 := by
      unfold Table.at; split
      · rfl
      · cases e : decode (p := p) κ K wd x with
        | none => rfl
        | some y =>
          have := decode_some e; simp only [encode, Option.filter_eq_some_iff, decide_eq_true_eq] at this; exact absurd this.2.2 ‹_›
    rw [Option.elim, e]
    cases e' : decode (p := p) κ K wd x with
    | none => rfl
    | some y => exact Val.map _ (val_ask (decode_some e')) _ _ _ _ _ _
theorem val_dig (k : ℕ) (u : Bytes) : Val gt gp d (dig κ K wd k u) ((seen κ gt gp).digest k u) := by
  have := (val_hashB (gt := gt) (gp := gp) (d := d) (.digest, byte k :: u)).map fun v => List.ofFn fun i => v i
  rwa [show disclosed d .digest (byte k :: u) = none by simp [disclosed]] at this
theorem val_viewT (V : Bytes) (k : ℕ) (u : Bytes) : Val gt gp d (viewT κ K wd V k u) ((seen κ gt gp).view V k u) := by
  have := (val_hashB (gt := gt) (gp := gp) (d := d) (.view, V ++ byte k :: u)).map fun v => List.ofFn fun i => v i
  rwa [show disclosed d .view (V ++ byte k :: u) = none by simp [disclosed]] at this
theorem val_keyName (rho t) : Val gt gp d (keyNameT κ K wd rho t) (keyName (seen κ gt gp) rho t) := val_dig _ _
/-- The desk after a signed text is noted. -/
def noted (d : Desk p) (t y : Bytes) : Desk p := if t.length < 2 ^ 64 then
  { d with signed := (t, y) :: d.signed, twin := d.twin || decide (∃ e ∈ d.signed, e.1 ≠ t ∧ e.2 = y) } else d
theorem rt_note (k u) (f : Bytes → Tr p κ K β) : rt H E gt gp z h (noteSig κ K wd k u >>= f) d s b =
    rt H E gt gp z h (f ((seen κ gt gp).digest k u)) (noted d (byte k :: u) ((seen κ gt gp).digest k u)) s b := by
  unfold noteSig; rw [LawfulMonad.bind_assoc, (val_dig k u).step]; rfl
/-- The desk after a text is kept. -/
def filedAt (d : Desk p) (t y : Bytes) : Desk p := if t.length < 2 ^ 64 then
  { d with kept := (t, y) :: d.kept, twin := d.twin || decide (∃ e ∈ d.kept, e.2 = y ∧ e.1 ≠ t) } else d
theorem rt_kept (k u) (f : Bytes → Tr p κ K β) : rt H E gt gp z h (noteKept κ K wd k u >>= f) d s b =
    rt H E gt gp z h (f ((seen κ gt gp).digest k u)) (filedAt d (byte k :: u) ((seen κ gt gp).digest k u)) s b := by
  unfold noteKept; rw [LawfulMonad.bind_assoc, (val_dig k u).step]; rfl
/-- A move is its body between the two marks. -/
theorem rt_answerM (Ends pub mv) : rt H E gt gp z h (answerM κ K wd H E Ends pub mv) d s b =
    (rt H E gt gp z h (answerB κ K wd H E Ends pub mv) { d with signed := [] } s b).map
      fun r => (((r.1.1.1, { r.1.1.2 with twin := r.1.1.2.twin || d.twin }), r.1.2), r.2) :=
  rt_bind (d := { d with signed := [] }) (answerB κ K wd H E Ends pub mv) fun r => modify (fun s => { s with twin := s.twin || d.twin }) >>= fun _ => pure r

/-! ## Notes on the desk -/
/-- The desk `d'` differs from `d` by more notes. -/
structure Grown (d d' : Desk p) : Prop where
  same : d' = { d with signed := d'.signed, twin := d'.twin, kept := d'.kept }
  twin : d.twin = true → d'.twin = true
  kept : ∀ e ∈ d.kept, e ∈ d'.kept
  apart : d'.twin = false → Distinct d.kept → Distinct d'.kept
theorem Grown.refl (d : Desk p) : Grown d d := ⟨rfl, id, fun _ h => h, fun _ h => h⟩
theorem Grown.calm {d d' : Desk p} (g : Grown d d') (h : d'.twin = false) : d.twin = false := by
  cases c : d.twin; rfl; rw [g.twin c] at h; cases h
theorem Grown.trans {d d' d'' : Desk p} (g : Grown d d') (g' : Grown d' d'') : Grown d d'' :=
  ⟨by rw [g'.same, g.same], fun h => g'.twin (g.twin h), fun e h => g'.kept e (g.kept e h), fun q h => g'.apart q (g.apart (g'.calm q) h)⟩
theorem grown_noted (d : Desk p) (t y) : Grown d (noted d t y) := by
  unfold noted; split
  exacts [⟨rfl, fun e => by simp [e], fun _ h => h, fun _ h => h⟩, .refl d]
theorem grown_filed (d : Desk p) (t y) : Grown d (filedAt d t y) := by
  unfold filedAt; split
  swap; · exact .refl d
  refine ⟨rfl, fun e => by simp [e], fun _ h => .tail _ h, fun q h => ?_⟩
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and, not_not] at q
  intro e he e' he' k
  rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
  exacts [rfl, (q.2 _ he' k.symm).symm, q.2 _ he k, h _ he _ he' k]
theorem mem_filed (d : Desk p) {t : Bytes} (y) (h : t.length < 2 ^ 64) : (t, y) ∈ (filedAt d t y).kept := by
  rw [filedAt, if_pos h]; exact .head _
variable {Ends : Rho → Prop} {v : Locks p K} {zs : Seeds p.N (primitives p κ K)} {x : Drawn.State p}
/-- The relation reads the notes only for what they hold. -/
theorem Mirror.grown (m : Mirror H E Ends gt gp v zs x d s b) {d'} (g : Grown d d') : Mirror H E Ends gt gp v zs x d' s b := by
  rw [g.same]
  exact { m with
    kept := ⟨fun a ha => (m.kept.1 a ha).imp (g.kept _) fun q => q.imp fun _ q => q.imp_right (g.kept _), fun q => g.apart q (m.kept.2 (g.calm q))⟩
    filed := ⟨fun k hk => (m.filed.1 k hk).imp (g.kept _) (g.kept _), fun q hq => (m.filed.2 q hq).imp (.imp (g.kept _) (g.kept _))
      fun u c hc i hi => g.kept _ (u c hc i hi)⟩ }
theorem Mirror.marks (m : Mirror H E Ends gt gp v zs x d s b) (l) {t : Bool} (ht : d.twin = true → t = true) :
    Mirror H E Ends gt gp v zs x { d with signed := l, twin := t } s b := m.grown ⟨rfl, ht, fun _ h => h, fun _ h => h⟩
theorem Mirror.noted (m : Mirror H E Ends gt gp v zs x d s b) (t y) : Mirror H E Ends gt gp v zs x (noted d t y) s b := m.grown (grown_noted ..)
theorem Mirror.signed (m : Mirror H E Ends gt gp v zs x d s b) (l) : Mirror H E Ends gt gp v zs x d s { b with signed := l } := { m with }
/-- A move couples if its body does, on a service that reads the present link keys and seats. -/
theorem moves_placed {dec} {mv : Move p} (h : ∀ (gt : (x : In p (primitives p κ K)) → x.Out) gp v (z : Ring p (primitives p κ K)) x d s b,
    Ground gt gp z v s.seeds → (∀ t ∈ s.procs, Placing z t) → Mirror H E Ends gt gp v z.toSeeds x d s b → (¬ ∃ a, Early κ v.kem a mv x) → d.twin = false → d.signed = [] → ¬ Twin κ s →
    Coupled (fun l r => (r.1.1.2.twin ∨ Twin κ r.1.2) ∨ (l.1 = r.1.1.1 ∧ Mirror H E Ends gt gp v z.toSeeds l.2 r.1.1.2 r.1.2 r.2)) 1 0
      (fixed (fun _ => ()) (Drawn.answer κ K v.ids (glued κ wd gt gp) H E Ends dec wd v.toVault mv x))
      (rt H E gt gp z (tabSvc z) (answerB κ K wd H E Ends z.public mv) d s b)) : MoveMirrors κ K H E Ends dec mv := by
  intro gt gp v z x d s b r m ne tw nt
  rw [rightMove_eq, rt_answerM, Env.closed, Env.law_fixed, ← PMF.map_id (fixed _ _)]
  refine Coupled.map ((h gt gp v { z with drawn := s.seeds, seat := seatsOf s.procs } x _ s b ⟨{ r with }, rfl, m.slots⟩
    (fun t ht => seatsOf_own ht fun y hy => (m.good tw).one y hy t ht) (m.marks [] id) ne tw rfl nt).mono ?_ le_rfl le_rfl)
  rintro l r ((h | h) | h)
  · exact .inl (.inl (by simp [h]))
  · exact .inl (.inr h)
  · exact .inr ⟨h.1, h.2.marks _ fun e => by simp [e]⟩
/-- The same for a body that does not read the seats. -/
theorem moves_of {dec} {mv : Move p} (h : ∀ (gt : (x : In p (primitives p κ K)) → x.Out) gp v (z : Ring p (primitives p κ K)) x d s b,
    Ground gt gp z v s.seeds → Mirror H E Ends gt gp v z.toSeeds x d s b → (¬ ∃ a, Early κ v.kem a mv x) → d.twin = false → d.signed = [] → ¬ Twin κ s →
    Coupled (fun l r => (r.1.1.2.twin ∨ Twin κ r.1.2) ∨ (l.1 = r.1.1.1 ∧ Mirror H E Ends gt gp v z.toSeeds l.2 r.1.1.2 r.1.2 r.2)) 1 0
      (fixed (fun _ => ()) (Drawn.answer κ K v.ids (glued κ wd gt gp) H E Ends dec wd v.toVault mv x))
      (rt H E gt gp z (tabSvc z) (answerB κ K wd H E Ends z.public mv) d s b)) : MoveMirrors κ K H E Ends dec mv :=
  moves_placed fun gt gp v z x d s b g _ => h gt gp v z x d s b g
end Gyre.Party.Many
