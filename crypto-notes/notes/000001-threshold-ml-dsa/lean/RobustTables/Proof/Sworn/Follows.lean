import RobustTables.Proof.Sworn.Plan

/-! # The simulator follows names, made items and the key -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Following

section Leaves
variable {Z α β σ : Type} {V : Z → Type} {P : α → Prop} {P' : β → Prop}
theorem seq {c : Prog Z V α} {f : α → Prog Z V β} (h : Leaves P c) (h' : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem all (c : Prog Z V α) : Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem any (c : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P' (f a)) : Leaves P' (c >>= f) := seq (all c) fun a _ => h a
theorem maps (c : Prog Z V α) {f : α → β} (h : ∀ a, P' (f a)) : Leaves P' (f <$> c) := any c h
theorem map {c : Prog Z V α} {f : α → β} (h : Leaves P c) (h' : ∀ a, P a → P' (f a)) : Leaves P' (f <$> c) := seq h h'
theorem cond {c : Prop} [Decidable c] {x y : Prog Z V α} (h : c → Leaves P x) (h' : ¬ c → Leaves P y) : Leaves P (if c then x else y) := by
  split_ifs with e; exacts [h e, h' e]
theorem elim {o : Option β} {x : Prog Z V α} {f : β → Prog Z V α} (h : Leaves P x) (h' : ∀ v, Leaves P (f v)) : Leaves P (o.elim x f) := by
  cases o; exacts [h, h' _]
theorem serve {Q : Type} {R : Q → Type} (k : (x : Q) → σ → Prog Z V (R x × σ)) {c : Prog Q R α} (h : Leaves P c) (s : σ) :
    Leaves (fun r => P r.1) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask x f ih => exact any (k x s) fun r => ih r.1 (h r.1) r.2
theorem lifts {Z' : Type} {V' : Z' → Type} {c : Prog Z V α} (h : Leaves P c) : Leaves P (lift (V := V') c) := by
  induction c with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun b => ih b (h b)
theorem mem_fixed (g : (z : Z) → V z) {c : Prog Z V α} (h : Leaves P c) : ∀ r ∈ (fixed g c).support, P r := by
  induction c with
  | ret a => intro r e; rw [(PMF.mem_support_pure_iff ..).1 e]; exact h
  | draw l f ih => intro r e; obtain ⟨b, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e; exact ih b (h b) r e
  | ask x f ih => exact ih _ (h _)
end Leaves

/-- The made items, and whether a key stands. -/
def seen (B : Book p) : Set Item × Prop := (B.made, B.key ≠ none)
/-- The same after a call of the book. -/
def after (u : Set Item × Prop) : (x : Call p) → x.Reply → Set Item × Prop
  | .key, r => (u.1, u.2 ∨ r ≠ none)
  | .coin n, _ => (if u.2 then insert (.coin n) u.1 else u.1, u.2)
  | x, r => (madeBy u.1 x r, u.2)
theorem seenBy_call (u : Set Item × Prop) (x : Call p) (named : Option Item → Wire.Named X.R) (r) : seenBy u (.late (.call x named)) r = after u x r.1 := by
  cases x <;> rfl
variable {C' F : Finset p.Party} {Q : ℕ} {key : Key}
theorem book_step (x : Call p) (B : Book p) : Leaves (fun r => seen r.2 = after (seen B) x r.1) (Book.step C F Q x B) := by
  unfold Book.step
  cases hB : B.key with
  | none =>
    cases x with
    | key => exact cond (fun _ => by simp [Leaves, pure, seen, after]) fun _ => maps _ fun k => by simp [seen, after, hB]
    | coin n => simp [Leaves, pure, seen, after, hB]
    | _ => exact (rfl : seen B = seen B)
  | some k =>
    have same : seen B = seen B := rfl
    cases x with
    | key => simp [Book.act, Leaves, pure, seen, after, hB]
    | nonce | kit => exact cond (fun _ => same) fun _ => maps _ fun _ => rfl
    | coin n => exact cond (fun e => by simp [Leaves, pure, seen, after, hB, e]) fun _ => maps _ fun _ => by simp [seen, after, hB]
    | commit => exact cond (fun _ => maps _ fun _ => same) fun _ => same
    | plus => exact maps _ fun _ => same
    | hold | take => show seen (if _ then _ else _) = _; split_ifs <;> exact same
    | list => exact cond (fun _ => cond (fun _ => maps _ fun _ => same) fun _ => same) fun _ => same
    | step =>
      exact elim same fun _ => cond (fun _ => any _ fun _ => cond (fun _ => same) fun _ => elim same fun _ => cond (fun _ => any _ fun _ => same) fun _ => same)
        fun _ => same
    | ask =>
      refine elim same fun _ => ?_
      split
      exacts [cond (fun _ => maps _ fun _ => same) fun _ => same, same]
    | reclaim =>
      simp only [Book.act, pure, Leaves]
      split
      · split_ifs <;> exact same
      · exact same
    | spend => simp only [Book.act, pure, Leaves]; split <;> exact same
    | close | restart => exact same
theorem booked_step (x : Call p) (s : Desk X.R × Vault p) : Leaves (fun r => seen r.1.2 = after (seen s.1.book) x r.1.1) (booked C Q key F x s) :=
  serve _ (book_step x _) _
theorem wire_show (j n i k) (W : Desk X.R) (V) : Leaves (fun r => seen r.2.1.book = seen W.book) (Wire.move C C' Q key (.show j n i k) (W, V)) :=
  elim rfl fun _ => any _ fun _ => cond (fun _ => map (booked_step _ _) fun _ e => e) fun _ => rfl
theorem showing {β : Type} (j n i k) (W : X.Held) (V) {f : Open p → X.Held → X.Rear (β × X.Held)} (hf : ∀ o W, Leaves (fun r => r.2.desk = W.desk) (f o W)) :
    Leaves (fun r => seen r.2.1.desk.book = seen W.desk.book) (onShowing C C' Q key j n i k W V f) :=
  elim rfl fun _ => cond (fun _ => any _ fun _ => cond (fun _ => seq (lifts (wire_show _ _ _ _ _ _)) fun _ e => map (hf _ _) fun _ e' =>
    (congrArg (fun D : Desk X.R => seen D.book) e').trans e) fun _ => rfl) fun _ => rfl
theorem refuse_after (u : Set Item × Prop) (W : Desk X.R) (x : Call p) (h : ¬ (W.Admits x ∧ X.Allows x)) : u = after u x x.refuse := by
  cases x <;> first | rfl | exact (h ⟨trivial, trivial⟩).elim
theorem late_call (x : Call p) (named) (W : X.Held) (V) :
    Leaves (fun r => seen r.2.1.desk.book = after (seen W.desk.book) x r.1.1) (step C C' Q key (.call x named) (W, V)) := by
  rw [step]
  refine cond (fun _ => seq (lifts (booked_step _ _)) fun u e => ?_) fun h => refuse_after _ _ x h
  have b : seen (W.toCore.note named u.1.2 x u.1.1).1.desk.book = _ := (congrArg seen (Pairs.note_book ..)).trans e
  dsimp only
  split
  exacts [any _ fun _ => b, b]
theorem late_quiet (x : X.Step) (hx : ∀ y named, x ≠ .call y named) (W : X.Held) (V) :
    Leaves (fun r => seen r.2.1.desk.book = seen W.desk.book) (step C C' Q key x (W, V)) := by
  have same : seen W.desk.book = seen W.desk.book := rfl
  cases x with
  | hash | ask | masks | judge => rw [step]; exact maps _ fun _ => same
  | probe v => rw [step]; generalize secrets (X := X) v = c; exact maps c fun _ => same
  | pads | pair => rw [step]; exact cond (fun _ => maps _ fun _ => same) fun _ => same
  | dismiss => exact same
  | «show» => rw [step]; exact map (lifts (wire_show _ _ _ _ _ _)) fun _ e => e
  | call x named => exact (hx _ _ rfl).elim
  | dispute =>
    rw [step]
    refine elim same fun o => cond (fun _ => ?_) fun _ => same
    generalize secrets (X := X) o.view = c
    exact any c fun _ => cond (fun _ => any _ fun _ => any _ fun _ => any _ fun _ => same) fun _ => same
  | sign j n l =>
    simp only [step, pure, Leaves]
    cases W.answered j n with
    | none => rfl
    | some a => simp only [Option.elim]; split_ifs <;> rfl
  | lanes => rw [step]; exact showing _ _ _ _ _ _ fun _ _ => any _ fun _ => rfl
  | places => rw [step]; exact showing _ _ _ _ _ _ fun _ _ => rfl
theorem late_step (x : X.Step) (W : X.Held) (V) :
    Leaves (fun r => seen r.2.1.desk.book = seenBy (seen W.desk.book) (.late x) r.1) (step C C' Q key x (W, V)) := by
  by_cases c : ∃ y named, x = .call y named
  · obtain ⟨y, named, rfl⟩ := c
    simp only [seenBy_call]
    exact late_call y named W V
  · have e (u : Set Item × Prop) (r) : seenBy u (.late x) r = u := by
      cases x with
      | call y named => exact (c ⟨y, named, rfl⟩).elim
      | _ => rfl
    simp only [e]
    exact late_quiet x (fun y named e => c ⟨y, named, e⟩) W V
theorem note_names (G : X.Front) (made) (x : X.Move) (hx : ∀ y m n, x ≠ .name y m n) :
    (G.note made x).names = G.names ∧ (G.note made x).points = G.points := by
  cases x with
  | name => exact (hx _ _ _ rfl).elim
  | spoil | ready | pass => simp only [Front.note]; split_ifs <;> exact ⟨rfl, rfl⟩
  | late x =>
    cases x with
    | call x named => cases x <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩
theorem whole_move (x : X.Move) (hx : ∀ y m n, x ≠ .name y m n) (G : X.Front) (W : X.Held) (V) : Leaves (fun r =>
    (r.2.1.names = G.names ∧ r.2.1.points = G.points) ∧ seen r.2.2.1.desk.book = seenBy (seen W.desk.book) x r.1) (Firm.move C C' Q key x (G, W, V)) := by
  have same : (G.names = G.names ∧ G.points = G.points) ∧ seen W.desk.book = seen W.desk.book := ⟨⟨rfl, rfl⟩, rfl⟩
  cases x with
  | ask | keys | judge => rw [Firm.move]; exact maps _ fun _ => same
  | shown => exact same
  | name => exact (hx _ _ _ rfl).elim
  | spoil | ready | pass | dismiss => exact ⟨note_names _ _ _ hx, rfl⟩
  | lock => rw [Firm.move]; exact cond (fun _ => any _ fun _ => any _ fun _ => same) fun _ => same
  | audit | sums | single => rw [Firm.move]; exact cond (fun _ => maps _ fun _ => same) fun _ => same
  | hold j y => rw [Firm.move]; exact cond (fun _ => map (lifts (late_step (.call (.hold j y) G.at') W V)) fun _ e => ⟨same.1, e⟩) fun _ => same
  | commit j a =>
    rw [Firm.move]
    refine cond (fun _ => seq (lifts (lifts (booked_step _ _))) fun u e => ?_) fun _ => same
    simp only [pure, Leaves]
    split_ifs
    exacts [⟨same.1, e⟩, ⟨same.1, e⟩, same]
  | late y =>
    have go : Leaves (fun r => (r.2.1.names = G.names ∧ r.2.1.points = G.points) ∧ seen r.2.2.1.desk.book = seenBy (seen W.desk.book) (.late y) r.1)
        ((fun r => (r.1, G.note ∅ (.late y), r.2)) <$> lift (V := Ahead.Val (X := X)) (step C C' Q key y (W, V))) :=
      map (lifts (late_step y W V)) fun _ e => ⟨note_names _ _ _ hx, e⟩
    by_cases c : ∃ j z named, y = .call (.hold j z) named
    · obtain ⟨j, z, named, rfl⟩ := c
      exact same
    · rw [Firm.move]
      exacts [go, fun j z named e => c ⟨j, z, named, e⟩]
theorem tracks_iff {u : X.Front × Set Item × Prop} {s : X.State} :
    Tracks u s ↔ (u.1.names = s.1.names ∧ u.1.points = s.1.points) ∧ u.2 = seen s.2.1.desk.book := by
  simp only [Tracks, seen, Prod.ext_iff, eq_iff_iff, and_assoc]
end Following
open Following

theorem follows : Follows := fun p X C C' Q key a x s u h r hr => by
  obtain ⟨G, W, V⟩ := s
  obtain ⟨⟨a₁, a₂⟩, b⟩ := tracks_iff.1 h
  refine ⟨?_, fun hx => ?_⟩
  · rintro y m n rfl
    rw [Pairs.mem_pure.1 hr]
    refine tracks_iff.2 ⟨?_, b⟩
    dsimp only at a₁ a₂ ⊢
    simp only [Front.note, a₁, a₂, h.2.2.1]
    split_ifs
    exacts [⟨rfl, rfl⟩, ⟨a₁, a₂⟩]
  · obtain ⟨⟨c₁, c₂⟩, d⟩ := mem_fixed a (whole_move x hx G W V) r hr
    exact tracks_iff.2 ⟨⟨a₁.trans c₁.symm, a₂.trans c₂.symm⟩, by rw [d, ← b]⟩

end RobustTables.Sworn
