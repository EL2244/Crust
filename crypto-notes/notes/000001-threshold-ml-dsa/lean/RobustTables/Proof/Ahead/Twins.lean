import RobustTables.Proof.Ahead.Fixed
import RobustTables.Proof.Ahead.Diag

/-! # Hosts of the operations with two readings -/
noncomputable section
namespace RobustTables.Ahead.Twins
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores.Wire.Locks (Reads)
open scoped ENNReal

section General
variable {Q O α β σ : Type} {R : Q → Type} {A : Q → Prop}
theorem reads_pure (a : α) : Reads A (pure a : Prog Q R α) := trivial
theorem reads_sample (l : PMF α) : Reads A (sample l : Prog Q R α) := fun _ => trivial
theorem reads_call {x : Q} (h : A x) : Reads A (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem reads_mono {A' : Q → Prop} (m : ∀ z, A z → A' z) {q : Prog Q R α} (h : Reads A q) : Reads A' q := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨m x h.1, fun y => ih y (h.2 y)⟩
theorem reads_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Reads A (f i)) : Reads A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem reads_every [Fintype O] {f : O → Prog Q R α} (h : ∀ o, Reads A (f o)) : Reads A (every f) := (reads_each fun _ => h _).map _
theorem reads_serve {Q' : Type} {R' : Q' → Type} {k : (x : Q') → σ → Prog Q R (R' x × σ)} (h : ∀ x s, Reads A (k x s)) (q : Prog Q' R' α) (s : σ) :
    Reads A (q.serve k s) := by
  induction q generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b s
  | ask x f ih => exact Reads.bind (p := k x s) (h x s) fun r => ih r.1 r.2
end General

variable {p : Profile} {X : Firm p}
abbrev Pairs (X : Firm p) := Twin (Kind X) (Spot X)
abbrev Twice (X : Firm p) := Prog (Pairs X) fun w => w.1.Val
abbrev Host (X : Firm p) := (x : Op X) → Side X → Twice X (x.Val × Side X)

/-! ## Pairs off the spots that are matched -/
section Soft
variable (Hard : Spot X → Prop)
/-- A pair that reads one cell on both sides, off the hard spots. -/
def Soft (w : Pairs X) : Prop := ∃ i, w.2 = (some i, some i) ∧ ¬ Hard i
/-- Each pair reads one cell on both sides, or names hard spots alone. -/
def Calm (S : Set (Pairs X)) : Prop := ∀ w ∈ S, (∃ i, w.2 = (some i, some i)) ∨ ∀ i, w.2.1 = some i ∨ w.2.2 = some i → Hard i
/-- Only soft pairs were added. -/
def Ext (S S' : Set (Pairs X)) : Prop := ∀ w ∈ S', w ∈ S ∨ Soft Hard w
variable {Hard} {S S' S'' : Set (Pairs X)} {P : Kind X → Prop} {g : Values X}
theorem Ext.refl (S : Set (Pairs X)) : Ext Hard S S := fun _ => .inl
theorem Ext.trans (a : Ext Hard S S') (b : Ext Hard S' S'') : Ext Hard S S'' := fun w m => (b w m).elim (a w) .inr
theorem Calm.ext (c : Calm Hard S) (e : Ext Hard S S') : Calm Hard S' := fun w m => (e w m).elim (c w) fun ⟨i, x, _⟩ => .inl ⟨i, x⟩
theorem Calm.mono {Hard' : Spot X → Prop} (c : Calm Hard S) (m : ∀ i, Hard i → Hard' i) : Calm Hard' S :=
  fun w hw => (c w hw).imp_right fun x i y => m i (x i y)
theorem Calm.fits (c : Calm Hard S) {k : Kind X} {i : Spot X} (n : ¬ Hard i) : Fits S (k, some i, some i) := fun w m _ => by
  rcases c w m with ⟨j, e⟩ | e
  · simp only [e]
  · exact ⟨fun x => absurd (e i (.inl x.1.symm)) n, fun x => absurd (e i (.inr x.1.symm)) n⟩
theorem walk_soft {α : Type} {q : Code X α} (h : Reads (fun c => ¬ Hard c.2) q) (c : Calm Hard S) : Walk P g (diag q) S fun _ S' => Ext Hard S S' :=
  Walk.diag (D := fun c => ¬ Hard c.2) (J := fun S' => Ext Hard S S')
    (fun y _ n e => ⟨(c.ext e).fits n, fun w m => m.elim (fun x => .inr ⟨y.2, by rw [x], n⟩) (e w)⟩) h (Ext.refl S)
end Soft

/-! ## Walks along callers -/
section Walks
variable {P : Kind X → Prop} {g : Values X} {k : Host X} {α β : Type}
theorem walk_seq {q : Ops X α} {f : α → Ops X β} {u S Post}
    (h : Walk P g (q.serve k u) S fun r S => Walk P g ((f r.1).serve k r.2) S Post) : Walk P g ((q >>= f).serve k u) S Post := by
  rw [serve_seq]; exact Walk.bind h
theorem walk_map {q : Ops X α} {f : α → β} {u S} {Post : β × Side X → Set (Pairs X) → Prop}
    (h : Walk P g (q.serve k u) S fun r S => Post (f r.1, r.2) S) : Walk P g ((f <$> q).serve k u) S Post := walk_seq h
theorem walk_op {x : Op X} {u S Post} (h : Walk P g (k x u) S Post) : Walk P g ((op x).serve k u) S Post := Walk.bind (q := k x u) h
/-- Code that calls the operations `A` alone keeps what each of them keeps. -/
theorem walk_reads {A : Op X → Prop} {J : Side X → Set (Pairs X) → Prop} (step : ∀ x u S, A x → J u S → Walk P g (k x u) S fun r S => J r.2 S)
    {q : Ops X α} (h : Reads A q) {u S} (i : J u S) : Walk P g (q.serve k u) S fun r S => J r.2 S := by
  induction q generalizing u S with
  | ret a => exact i
  | draw l f ih => exact fun b _ => ih b (h b) i
  | ask x f ih => exact Walk.bind (q := k x u) ((step x u S h.1 i).mono fun r S i => ih r.1 (h.2 _) i)
theorem walk_ends {q : Ops X α} {u S Post} {E : α → Prop} (h : Walk P g (q.serve k u) S Post) (e : Ends E q) :
    Walk P g (q.serve k u) S fun r S => Post r S ∧ E r.1 := h.ends (e.serve k u)

variable {τ : Type} (C C' : Finset p.Party) (Q : ℕ) (h : (x : Bytes) → τ → PMF (Out × τ))
theorem reads_rear {A : Op X → Prop} (hA : ∀ z, A (.base z)) (c : X.Rear β) (t : τ) : Reads A (rear h c t) :=
  reads_serve (fun | .inl (.inl _), _ => reads_sample _ | .inl (.inr _), _ => (reads_call (hA _)).map _ | .inr _, _ => (reads_call (hA _)).map _) c t
theorem walk_caller {mode : Mode} {key : Key} (Inv : X.Grove → X.Held → Side X → Set (Pairs X) → Prop) (start : Inv {} {} {} ∅)
    (step : ∀ x s u S, Inv s.1 s.2.1 u S → Walk P g ((host C C' Q h mode key x s).serve k u) S fun r S => Inv r.1.2.1 r.1.2.2.1 r.2 S)
    (A : X.Player α) (test : X.Test α) (t : τ) :
    Walk P g ((caller C C' Q h mode key A test t).serve k {}) ∅ fun r S => ∃ G W, Inv G W r.2 S := by
  have run (A : X.Player α) (s : St X τ) (u S) (i : Inv s.1 s.2.1 u S) :
      Walk P g ((A.serve (Ahead.beside C C' Q h mode key) s).serve k u) S fun r S => Inv r.1.2.1 r.1.2.2.1 r.2 S := by
    induction A generalizing s u S with
    | ret a => exact i
    | draw l f ih => exact fun b _ => ih b s u S i
    | ask x f ih =>
      refine walk_seq (q := Ahead.beside C C' Q h mode key x s) ?_
      rcases x with z | x
      · exact fun b _ => ih _ _ u S i
      · exact (step x s u S i).mono fun r S i => ih _ _ _ S i
  exact walk_seq ((run A _ _ _ start).mono fun r S i _ _ => ⟨_, _, i⟩)
/-- The operations of most moves. -/
def Easy (F : X.Front) : Op X → Prop | .base _ | .known _ => True | .keys a => ∃ j, F.Audits j a | .ask z => place z = none | _ => False
/-- The moves that form or send a Commit, and the calls of oracles. -/
def Special : X.Move → Prop | .ask _ | .lock .. | .commit .. | .audit .. => True | _ => False
theorem reads_host {mode : Mode} {key : Key} (x : X.Move) (s : St X τ) (n : ¬ Special x) : Reads (Easy s.1.front) (host C C' Q h mode key x s) := by
  obtain ⟨G, W, V, t⟩ := s
  cases x with
  | ask | lock | commit | audit => exact absurd trivial n
  | keys a => exact (reads_call (x := Op.known a) trivial).map _
  | shown | name | spoil | ready | pass | dismiss => trivial
  | hold j y => simp only [host]; split_ifs; exacts [(reads_rear h (fun _ => trivial) _ _).map _, trivial]
  | sums j a u =>
    simp only [host]; split_ifs with c
    exacts [(reads_call (x := Op.keys a) ⟨j, c.1⟩).bind fun _ => (reads_call (A := Easy G.front) (x := Op.ask (.blend ..)) rfl).bind fun _ => trivial, trivial]
  | single j a => simp only [host]; split_ifs with c; exacts [(reads_call (x := Op.keys a) ⟨j, c⟩).map _, trivial]
  | judge j c =>
    simp only [host]; split_ifs
    · cases c; exacts [(reads_call (A := Easy G.front) (x := Op.ask (.blend ..)) rfl).map _, trivial]
    · trivial
  | late y =>
    cases y with
    | call y named => cases y <;> first | exact (reads_rear h (fun _ => trivial) _ _).map _ | trivial
    | _ => exact (reads_rear h (fun _ => trivial) _ _).map _
end Walks

/-- Two forms of the second host, as the readings of one host on pairs. -/
theorem good_eq (rm : Rematch) (ν : Shares → PMF Pair) (C : Finset p.Party) {one two one' two' : Bool} (k : Host X)
    (hl : ∀ x u, left (Kind.law ν) (k x u) = onCells ν C one two x u) (hr : ∀ x u, right (Kind.law ν) (k x u) = onCells ν C one' two' x u)
    (P : Kind X → Prop) (D : Ops X Prop)
    (walk : ∀ g, Walk P g (D.serve k {}) ∅ fun _ S => ∃ Hard : Spot X → Prop, Calm Hard S ∧ ∀ c : Secret p, ¬ Hard (c.spot X)) :
    good ν C one two D = good ν C one' two' D := by
  have reads (Hard : Spot X → Prop) (n : ∀ c : Secret p, ¬ Hard (c.spot X)) (l : List (Guess X)) : Reads (fun c => ¬ Hard c.2) (anyTrue l) := by
    induction l with
    | nil => trivial
    | cons γ l ih => exact Reads.bind (Reads.map _ ⟨n _, fun _ => trivial⟩) fun _ => ih.bind fun _ => trivial
  have := rm _ _ _ _ (Kind.law ν) P (D.serve k {} >>= fun r => diag (anyTrue r.2.log) >>= fun b => pure (r.1, b)) fun g =>
    Walk.bind ((walk g).mono fun r S ⟨Hard, c, n⟩ => Walk.bind ((walk_soft (reads Hard n _) c).mono fun _ _ _ => trivial))
  simp only [left_seq, right_seq, left_serve, right_serve, hl, hr, left_diag, right_diag] at this
  exact congrArg (mean · _) this

end RobustTables.Ahead.Twins
