import RobustTables.ReadsOn.Statement
import RobustTables.Proof.Requests
import MoulinTables.ReadsOn.Proof
noncomputable section
namespace RobustTables.ReadsOn
open Common Common.KeyOnly _root_.ReadsOn MoulinTables MoulinTables.Wire Firm Classical
open MoulinCores (Costs costs_iff)
open MoulinTables.Counted (serve_kept costs_each costs_mapM bind_leaves)

section General
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {c : Z → ℕ} {n : ℕ} {P : α → Prop} {P' : β → Prop}
/-- The code costs at most n, and its results meet P. -/
def Ok (c : Z → ℕ) (n : ℕ) (P : α → Prop) (x : Prog Z V α) : Prop := Costs c x n ∧ Leaves P x
theorem Ok.pure {a : α} (h : P a) : Ok c n P (pure a : Prog Z V α) := ⟨trivial, h⟩
theorem Ok.ite {g : Prop} {_ : Decidable g} {x y : Prog Z V α} (a : Ok c n P x) (b : Ok c n P y) : Ok c n P (if g then x else y) := by
  split <;> assumption
theorem Ok.elim {o : Option β} {x : Prog Z V α} {f : β → Prog Z V α} (a : Ok c n P x) (b : ∀ y, Ok c n P (f y)) : Ok c n P (o.elim x f) := by
  cases o; exacts [a, b _]
theorem Ok.seq {x : Prog Z V α} {f : α → Prog Z V β} (a : Ok c n P x) (b : ∀ y, P y → Ok c 0 P' (f y)) : Ok c n P' (x >>= f) :=
  ⟨bind_leaves a.1 a.2 (fun y e => (b y e).1) le_rfl, Hop.leaves_bind a.2 fun y e => (b y e).2⟩
theorem Ok.map {x : Prog Z V α} {f : α → β} (a : Ok c n P x) (b : ∀ y, P y → P' (f y)) : Ok c n P' (f <$> x) := a.seq fun y e => .pure (b y e)
theorem Ok.any {x : Prog Z V α} {f : α → Prog Z V β} (a : Costs c x 0) (b : ∀ y, Ok c 0 P' (f y)) : Ok c n P' (x >>= f) :=
  Ok.seq ⟨a.le (Nat.zero_le _), Hop.leaves_true _⟩ fun y _ => b y
theorem Ok.maps {x : Prog Z V α} {f : α → β} (a : Costs c x 0) (b : ∀ y, P' (f y)) : Ok c n P' (f <$> x) := Ok.any a fun y => .pure (b y)
theorem costs_lift {x : Prog Z V α} (a : Costs c x n) : Costs (Sum.elim c fun _ => 0) (lift (V := V') x) n := Costs.via (fun _ => .call le_rfl) a
theorem Ok.lift {x : Prog Z V α} (a : Ok c n P x) : Ok (Sum.elim c fun _ => 0) n P (lift (V := V') x) := by
  refine ⟨costs_lift a.1, ?_⟩
  have l := a.2
  clear a
  induction x with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask z k ih => exact fun r => ih r (l r)
theorem free {x : Prog Z V α} {f : α → Prog Z V β} (a : Costs c x 0) (b : ∀ y, Costs c (f y) 0) : Costs c (x >>= f) 0 := a.bind b le_rfl
theorem free_each {k : ℕ} {f : Fin k → Prog Z V α} (a : ∀ i, Costs c (f i) 0) : Costs c (each k f) 0 := costs_each a
theorem free_mapM {f : β → Prog Z V α} (a : ∀ i, Costs c (f i) 0) (l : List β) : Costs c (l.mapM f) 0 := costs_mapM a l
end General

variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key}
/-- The calls of H, below one, two and three families of private oracles. -/
abbrev low : Bytes ⊕ Table X.R → ℕ := Sum.elim (fun _ => 1) fun _ => 0
abbrev mid : (Bytes ⊕ Table X.R) ⊕ X.After → ℕ := Sum.elim low fun _ => 0
abbrev top : ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead → ℕ := Sum.elim mid fun _ => 0
attribute [local irreducible] each

theorem ok_booked (F) (x : Call p) {W : Desk X.R} (V) (h : Counted.Short W.book) : Ok low (544 * (Hashes x).toNat) (Counted.Short ·.1.2) (booked C Q key F x (W, V)) := by
  obtain ⟨a, b⟩ := MoulinTables.ReadsOn.step_short (C := C) F Q x h
  refine ⟨Costs.serve (c := Sum.elim (fun _ => 1) fun _ => 0) ?_ ?_ _, Keys.leaves_serve b _ _⟩
  · rintro (z | z) V
    exacts [Costs.map (.call le_rfl), .ite (.sample _ _) trivial]
  · cases e : Hashes x
    exacts [Requests.light C F Q (fun _ _ _ => rfl) e _, a]
theorem looks (z : Table X.R) : Costs low (look z : With X.R Bytes (fun _ => Out) _) 0 := .call le_rfl
theorem ok_show (j n i k) {W : Desk X.R} (V) (h : Counted.Short W.book) : Ok low 0 (Counted.Short ·.2.1.book) (Wire.move C C' Q key (.show j n i k) (W, V)) :=
  .elim (.pure h) fun _ => .any (looks _) fun _ => .ite ((ok_booked _ _ V h).map fun _ e => e) (.pure h)
theorem free_secretsOf (l : Label p) : Costs low (secretsOf l : With X.R Bytes (fun _ => Out) _) 0 := by
  cases l with
  | step v => exact free (looks _) fun _ => free (free_each fun _ => looks _) fun _ => trivial
  | _ => trivial
theorem asks (z : X.Late) : Costs mid (asked z) 0 := .call le_rfl
theorem masks (d : X.Dispute) : Costs mid (masksOf d) 0 := .call le_rfl
theorem free_secrets (v : View p) : Costs mid (secrets (X := X) v) 0 := costs_lift (free_secretsOf _)
theorem free_pads (l : Label p) : Costs mid (padsAt (X := X) C l) 0 := free (costs_lift (looks _)) fun _ => free (asks _) fun _ => trivial
theorem free_send (σ o j) (l : Label p) : Costs mid (Firm.send (X := X) C C' σ o j l) 0 := by
  refine free (costs_lift (free_secretsOf _)) fun s => free (free_pads _) fun _ => free (costs_lift ?_) fun _ => free (costs_lift ?_) fun _ => free ?_ fun _ => trivial
  all_goals cases l <;> try trivial
  · exact free_each fun _ => .ite (looks _).map trivial
  · refine (free_each fun _ => ?_).map
    exact .ite (looks _) trivial
  · refine .ite (free (asks _) fun _ => free (free_each fun _ => ?_) fun _ => trivial) (free (a := Costs.pure _ 0) fun _ => free (free_each fun _ => ?_) fun _ => trivial)
    all_goals exact .ite (free (asks _) fun _ => free (asks _) fun _ => trivial) trivial
theorem ok_showing {β : Type} (j n i k) {W : X.Held} (V) {f : Open p → X.Held → X.Rear (β × X.Held)}
    (hf : ∀ o W, Counted.Short W.desk.book → Ok mid 0 (Counted.Short ·.2.desk.book) (f o W)) (h : Counted.Short W.desk.book) :
    Ok mid 0 (Counted.Short ·.2.1.desk.book) (onShowing C C' Q key j n i k W V f) :=
  .elim (.pure h) fun _ => .ite (.any (costs_lift (looks _)) fun _ => .ite ((ok_show _ _ _ _ V h).lift.seq fun _ e => (hf _ _ e).map fun _ e => e) (.pure h)) (.pure h)
theorem ok_step (x : X.Step) {W : X.Held} (V) (h : Counted.Short W.desk.book) :
    Ok mid (544 * (Move.Requests (.late x)).toNat) (Counted.Short ·.2.1.desk.book) (Firm.step C C' Q key x (W, V)) := by
  cases x with
  | hash => exact .maps (costs_lift (looks _)) fun _ => h
  | ask => exact .maps (asks _) fun _ => h
  | masks => exact .maps (masks _) fun _ => h
  | pads => exact .ite (.maps (free_pads _) fun _ => h) (.pure h)
  | probe v => rw [Firm.step]; exact .maps (free_secrets _) fun _ => h
  | call x named =>
    rw [Firm.step]
    refine .ite ((ok_booked _ x V h).lift.seq fun u e => ?_) (.pure h)
    have b : Counted.Short (W.toCore.note named u.1.2 x u.1.1).1.desk.book := by
      have : (W.desk.note named u.1.2 x u.1.1).1.book = u.1.2 := by unfold Desk.note; split <;> rfl
      exact this.symm ▸ e
    dsimp only
    split
    exacts [.any (free_send ..) fun _ => .pure b, .pure b]
  | «show» => rw [Firm.step]; exact (ok_show _ _ _ _ V h).lift.map fun _ e => e
  | dispute =>
    rw [Firm.step]
    exact .elim (.pure h) fun o => .ite (.any (free_secrets _) fun _ => .ite (.any (asks _) fun _ => .any (masks _) fun _ =>
      .any (free_mapM (fun _ => (free_pads _).map) _).map fun _ => .pure (h.leave _ _ _)) (.pure h)) (.pure h)
  | sign j n l =>
    refine .pure ?_
    cases W.answered j n with
    | none => exact h
    | some a => simp only [Option.elim]; split_ifs <;> exact h
  | pair => exact .ite (.maps (masks _) fun _ => h) (.pure h)
  | lanes => rw [Firm.step]; exact ok_showing _ _ _ _ V (fun _ _ e => .any (asks _) fun _ => .pure e) h
  | places => rw [Firm.step]; exact ok_showing _ _ _ _ V (fun _ _ e => .pure e) h
  | dismiss => exact .pure h
  | judge j c =>
    refine .maps ?_ fun _ => h
    cases c
    exacts [(asks _).map, free (free_secrets _) fun _ => free (asks _) fun _ => free (masks _) fun _ => trivial]
theorem earlies (z : X.Early) : Costs top (early z) 0 := .call le_rfl
theorem keyed (a) : Costs top (keysOf (X := X) a) 0 := .call le_rfl
theorem free_sums (F : X.Front) (V a K s j) : Costs top (trueSums C' F V a K s j) 0 := free (keyed _) fun _ => free (earlies _) fun _ => trivial
theorem ok_move (x : X.Move) (F : X.Front) {W : X.Held} (V) (h : Counted.Short W.desk.book) :
    Ok top (544 * x.Requests.toNat) (Counted.Short ·.2.2.1.desk.book) (Firm.move C C' Q key x (F, W, V)) := by
  cases x with
  | ask => exact .maps (earlies _) fun _ => h
  | keys => exact .maps (keyed _) fun _ => h
  | name | spoil | shown | ready | pass | dismiss => exact .pure h
  | lock =>
    refine .ite (.any (free_mapM (fun _ => free (keyed _).map fun _ => free ?_ fun _ => free (.sample _ 0) fun _ => free (earlies _) fun _ => Costs.pure _ 0) _) fun _ =>
      .any (earlies _) fun _ => .pure h) (.pure h)
    exact free (earlies _) fun _ => free (free_each fun _ => .ite (earlies _) trivial) fun _ => trivial
  | hold => exact .ite ((ok_step (.call (.hold ..) _) V h).lift.map fun _ e => e) (.pure h)
  | commit =>
    refine .ite ((ok_booked _ (.commit ..) V h).lift.lift.seq fun u e => .pure ?_) (.pure h)
    split_ifs <;> first | exact e | exact h
  | audit => exact .ite (.maps (keyed _).map fun _ => h) (.pure h)
  | sums => exact .ite (.maps (free_sums ..) fun _ => h) (.pure h)
  | single => exact .ite (.maps (keyed _) fun _ => h) (.pure h)
  | judge j c =>
    refine .maps ?_ fun _ => h
    cases c
    exacts [(free_sums ..).map, (keyed _).map]
  | late x =>
    have a := (ok_step (C := C) (C' := C') (Q := Q) (key := key) x V h).lift (V' := Ahead.Val (X := X)).map (f := fun r => (r.1, F.note ∅ (.late x), r.2))
      (P' := (Counted.Short ·.2.2.1.desk.book)) fun _ e => e
    cases x
    case call y _ =>
      cases y
      case hold => exact .pure h
      all_goals exact a
    all_goals exact a
theorem costs_aside {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} {c : Z → ℕ} (ν : (z : Z') → PMF (V' z)) {x : Prog (Z ⊕ Z') (Two V V') α} {n}
    (h : Costs (Sum.elim c fun _ => 0) x n) : Costs c (aside ν x) n := After.costs_aside ν h

theorem step : Step := fun p X C C' Q ν A h r hh hr => by
  refine within_pr (costs_iff.1 fun key _ w _ => ?_) le_rfl
  have a : Costs (Sum.elim (fun _ => 1) fun x : X.Move => 544 * x.Requests.toNat) (A w) (h + 544 * r) :=
    ((costs_iff.2 (hh w)).add ((costs_iff.2 (hr w)).times 544)).mono (by rintro (z | x) <;> simp) le_rfl
  show Costs _ (closed ν (Firm.played C C' Q key (A w)) >>= _) _
  refine Costs.bind (b := 4) (costs_aside _ (costs_aside _ (costs_aside _ (serve_kept (I := fun s : X.State => Counted.Short s.2.1.desk.book) ?_ a _ fun _ _ _ e => nomatch e))))
    (fun y => Costs.bind (b := 0) (.of_calls (Prog.Calls.accepts Prog.Calls.call_one ..)) (fun _ => trivial) le_rfl) le_rfl
  rintro (z | x) ⟨F, W, V⟩ i
  exacts [⟨(costs_lift (costs_lift (.call le_rfl))).map, Hop.leaves_map _ fun _ => i⟩, ok_move x F V i]
theorem lead_of (l : ByRequests) : Lead := fun p X d C C' Q a A a₁ a₂ a₃ a₄ a₅ c r =>
  (step p X C C' Q _ A _ _ (fun w => (c w).1) r).mono (add_le_add (l p X d C C' Q a A a₁ a₂ a₃ a₄ a₅ c r).1 le_rfl)
end RobustTables.ReadsOn
