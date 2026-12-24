import Gyre.Party.Bridge.Proof.Couple
/-! # The law of the translator's code beside the parties with typed inputs, on fixed tables -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code)
variable {p : Setup} {κ : Fixed} {α β : Type} (H : Bytes → Out) (E : Rho → Mat) (gt : (x : In p (prims κ)) → x.Out) (gp : Table)
  (z : Seeds p.N (prims κ)) (h : (x : Service p.N (prims κ)) → TBook p κ → PMF (x.Reply × TBook p κ))

/-- Typed code and the translator's code, on the service `h`. -/
def rc (c : Code p (prims κ) α) (b : TBook p κ) : PMF (α × TBook p κ) := lawWith (fixedN gt h) c b
def rt (c : Tr p κ α) (d : Desk p) (s : TState p κ) (b : TBook p κ) : PMF (((α × Desk p) × TState p κ) × TBook p κ) :=
  rc gt h (((c.run d).via (onTable κ gp)).serve (Gyre.Keyed.Typed.answer enc (mat E) su H E z.public) s) b
variable {H E gt gp z h} {d : Desk p} {s : TState p κ} {b : TBook p κ}
theorem rightMove_eq (Ends mv) : rightMove κ H E Ends gt gp z mv d s b = rt H E gt gp z (realSvc z) (answerM κ wd H E Ends z.public mv) d s b := rfl
theorem rc_pure (a : α) : rc gt h (pure a) b = .pure (a, b) := rfl
theorem rc_bind (c : Code p (prims κ) α) (f : α → Code p (prims κ) β) : rc gt h (c >>= f) b = (rc gt h c b).bind fun r => rc gt h (f r.1) r.2 :=
  lawWith_seq ..
theorem rc_map (c : Code p (prims κ) α) (f : α → β) : rc gt h (f <$> c) b = (rc gt h c b).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, rc_bind]; rfl
theorem rc_hash (x : Node p (prims κ)) : rc gt h (Gyre.Keyed.Typed.hash x) b = .pure (gt (.hash x), b) := lawWith_call ..
theorem rc_use (x : Service p.N (prims κ)) : rc gt h (Gyre.Keyed.Typed.use x) b = h x b := lawWith_call ..
theorem rc_nonce (n i t e) : rc gt h (Gyre.Keyed.Typed.ask (.nonce n i t e)) b = (unif Digest).map fun v => (v, b) := lawWith_call ..
theorem real_sign {i} (hi : i ∉ p.C) (m) : realSvc z (.sign i m) b = (unif Seed32).map fun r =>
    (some (κ.sign (z.id i).2 m (List.ofFn r)), { b with signed := (i, m) :: b.signed }) := by
  simp only [realSvc, Gyre.Keyed.service, Gyre.Keyed.serveWith, hi, if_false]
  show (unif Seed32).bind _ = _; rfl
theorem rt_pure (a : α) : rt H E gt gp z h (pure a) d s b = .pure (((a, d), s), b) := rfl
theorem rt_bind (c : Tr p κ α) (f : α → Tr p κ β) : rt H E gt gp z h (c >>= f) d s b =
    (rt H E gt gp z h c d s b).bind fun r => rt H E gt gp z h (f r.1.1.1) r.1.1.2 r.1.2 r.2 := by
  show rc gt h (Prog.serve _ (Prog.via _ (c.run d >>= fun y => (f y.1).run y.2)) s) b = _
  rw [via_bind, serve_seq, rc_bind]; rfl
theorem rt_map (c : Tr p κ α) (f : α → β) : rt H E gt gp z h (f <$> c) d s b =
    (rt H E gt gp z h c d s b).map fun r => (((f r.1.1.1, r.1.1.2), r.1.2), r.2) := by rw [map_eq_pure_bind, rt_bind]; rfl
theorem rt_get (f : Desk p → Tr p κ β) : rt H E gt gp z h (get >>= f) d s b = rt H E gt gp z h (f d) d s b := rfl
theorem rt_modify (g : Desk p → Desk p) (f : Unit → Tr p κ β) : rt H E gt gp z h (modify g >>= f) d s b = rt H E gt gp z h (f ()) (g d) s b := rfl
theorem rt_draw {γ : Type} [Fintype γ] [Nonempty γ] (f : γ → Tr p κ β) :
    rt H E gt gp z h (drawT κ >>= f) d s b = (unif γ).bind fun a => rt H E gt gp z h (f a) d s b := rfl
theorem rt_move (mv) (f : _ → Tr p κ β) : rt H E gt gp z h (moveT κ mv >>= f) d s b =
    (rc gt h (Gyre.Keyed.Typed.drive enc (mat E) su H E z.public mv s) b).bind fun r => rt H E gt gp z h (f r.1.1) d r.1.2 r.2 := rc_bind ..
/-- The code has the value `a` and changes nothing. -/
def Val (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (d : Desk p) (c : Tr p κ α) (a : α) : Prop :=
  ∀ H E z h s b, rt H E gt gp z h c d s b = .pure (((a, d), s), b)
theorem Val.step {c : Tr p κ α} {a} (v : Val gt gp d c a) (f : α → Tr p κ β) :
    rt H E gt gp z h (c >>= f) d s b = rt H E gt gp z h (f a) d s b := by rw [rt_bind, v, PMF.pure_bind]
theorem Val.pure (a : α) : Val gt gp d (pure a) a := fun _ _ _ _ _ _ => rfl
theorem Val.bind {c : Tr p κ α} {f : α → Tr p κ β} {a e} (v : Val gt gp d c a) (w : Val gt gp d (f a) e) : Val gt gp d (c >>= f) e :=
  fun _ _ _ _ _ _ => (v.step f).trans (w ..)
theorem Val.map {c : Tr p κ α} {a} (f : α → β) (v : Val gt gp d c a) : Val gt gp d (f <$> c) (f a) := by
  rw [map_eq_pure_bind]; exact v.bind (.pure _)
theorem Val.mapM {f : β → Tr p κ α} {φ : β → α} (l : List β) (v : ∀ e ∈ l, Val gt gp d (f e) (φ e)) : Val gt gp d (l.mapM f) (l.map φ) := by
  induction l with
  | nil => simp only [List.mapM_nil]; exact .pure _
  | cons e l ih => simp only [List.mapM_cons]; exact (v e (.head _)).bind ((ih fun e h => v e (.tail _ h)).bind (.pure _))
theorem val_fresh (x : Label × Bytes) : Val gt gp d (fresh κ x) (gp.at x.1 x.2) := by
  unfold fresh Table.at; split <;> exact fun _ _ _ _ _ _ => rfl
theorem val_ask {y : In p (prims κ)} {x} (e : encode κ wd y = some x) : Val gt gp d (askT κ y) (gt y) := fun _ _ _ _ _ _ => by
  cases y
  case nonce => cases e
  all_goals exact PMF.pure_bind _ _
theorem val_hashB (x : Label × Bytes) : Val gt gp d (hashB κ wd x)
    ((disclosed d x.1 x.2).elim ((glued κ wd gt gp).at x.1 x.2) fun k => overlay x.1 k (gp.at x.1 x.2)) := by
  refine (val_fresh x).bind fun _ _ _ _ _ _ => (rt_get _).trans ?_
  cases disclosed d x.1 x.2 with
  | some k => rfl
  | none =>
    have e : (glued κ wd gt gp).at x.1 x.2 = match decode κ wd x with | some y => lift κ y x.1 (gt y) (gp.at x.1 x.2) | none => gp.at x.1 x.2 := by
      unfold Table.at; split
      · rfl
      · cases e : decode (p := p) κ wd x with
        | none => rfl
        | some y =>
          have := decode_some e; simp only [encode, Option.filter_eq_some_iff, decide_eq_true_eq] at this; exact absurd this.2.2 ‹_›
    rw [Option.elim, e]
    cases e' : decode (p := p) κ wd x with
    | none => rfl
    | some y => exact Val.map _ (val_ask (decode_some e')) _ _ _ _ _ _
theorem val_dig (k : ℕ) (u : Bytes) : Val gt gp d (dig κ wd k u) ((seen κ gt gp).digest k u) := by
  have := (val_hashB (gt := gt) (gp := gp) (d := d) (.digest, byte k :: u)).map fun v => List.ofFn fun i => v i
  rwa [show disclosed d .digest (byte k :: u) = none by simp [disclosed]] at this
theorem val_viewT (V : Bytes) (k : ℕ) (u : Bytes) : Val gt gp d (viewT κ wd V k u) ((seen κ gt gp).view V k u) := by
  have := (val_hashB (gt := gt) (gp := gp) (d := d) (.view, V ++ byte k :: u)).map fun v => List.ofFn fun i => v i
  rwa [show disclosed d .view (V ++ byte k :: u) = none by simp [disclosed]] at this
theorem val_purpose (c : Committee) : Val gt gp d (purposeT κ wd c) (c.purpose (seen κ gt gp)) := val_dig _ _
theorem val_record (c : Committee) : Val gt gp d (recordT κ wd c) (c.name (seen κ gt gp)) := (val_purpose c).bind (val_dig _ _)
theorem val_keyName (rho t) : Val gt gp d (keyNameT κ wd rho t) (keyName (seen κ gt gp) rho t) := val_dig _ _
/-- The desk after a signed text is noted. -/
def noted (d : Desk p) (t y : Bytes) : Desk p := if t.length < 2 ^ 64 then
  { d with signed := (t, y) :: d.signed, twin := d.twin || decide (∃ e ∈ d.signed, e.1 ≠ t ∧ e.2 = y) } else d
theorem rt_note (k u) (f : Bytes → Tr p κ β) : rt H E gt gp z h (noteSig κ wd k u >>= f) d s b =
    rt H E gt gp z h (f ((seen κ gt gp).digest k u)) (noted d (byte k :: u) ((seen κ gt gp).digest k u)) s b := by
  unfold noteSig; rw [LawfulMonad.bind_assoc, (val_dig k u).step]; rfl
/-- A move is its body between the two marks. -/
theorem rt_answerM (Ends mv) : rt H E gt gp z h (answerM κ wd H E Ends z.public mv) d s b =
    (rt H E gt gp z h (answerB κ wd H E Ends z.public mv) { d with signed := [] } s b).map
      fun r => (((r.1.1.1, { r.1.1.2 with twin := r.1.1.2.twin || d.twin }), r.1.2), r.2) :=
  rt_bind (d := { d with signed := [] }) (answerB κ wd H E Ends z.public mv) fun r => modify (fun s => { s with twin := s.twin || d.twin }) >>= fun _ => pure r
/-- The relation does not read the notes, and the mark only frees it. -/
theorem Mirror.marks {Ends x} (m : Mirror κ H E Ends gt gp z x d s b) (l) {t : Bool} (ht : d.twin = true → t = true) :
    Mirror κ H E Ends gt gp z x { d with signed := l, twin := t } s b :=
  { m with
    keys := fun e => m.keys (by cases c : d.twin; rfl; rw [ht c] at e; cases e)
    kept := ⟨m.kept.1, fun e => m.kept.2 (by cases c : d.twin; rfl; rw [ht c] at e; cases e)⟩ }
end Gyre.Party.Bridge
