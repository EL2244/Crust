import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Run.Note

/-! # The hash and the moves of the holders in the simulated run -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Knitting (tower_port tower_port_seq tower_port_map tower_keys tower_show tower_sign)
set_option linter.unusedSectionVars false
namespace Small
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {u u' : Sim J C}

/-- The form of `Marginal` in one setting. -/
def Lowers (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C) : Prop := ∀ x u, (onDeed U w Q key g x u).map (fun r => (r.1, r.2.up)) =
  (right U w Q key g x (u.up.1, u.log, u.book, u.note, u.low, ())).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)
/-- A call of the run with the record is a call of the simulator. -/
theorem lower (m : Lowers U w Q key g) {x r} (h : Step U w Q key g x u r u') :
    (r, u'.up.1, u'.log, u'.book, u'.note, u'.low, ()) ∈ (right U w Q key g x (u.up.1, u.log, u.book, u.note, u.low, ())).support := by
  have : (r, u'.up) ∈ ((onDeed U w Q key g x u).map fun r => (r.1, r.2.up)).support := (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
  rw [m] at this
  obtain ⟨⟨a, b, c, d, e, f, ⟨⟩⟩, hy, e⟩ := (PMF.mem_support_map_iff ..).1 this
  obtain ⟨n, T, _, up⟩ := u'
  cases e
  exact hy
/-- A signature that fails is noted. -/
theorem step_failed {x r} (h : Step U w Q key g x u r u') (f : Fails u.book u'.book x r) : u'.failed := by
  obtain ⟨v, -, h⟩ := mem_fixed_bind.1 h
  obtain ⟨a, -, h⟩ := mem_fixed_bind.1 h
  cases mem_fixed_pure.1 h
  exact .inr f
/-- A call with one outcome. -/
theorem sure (m : Lowers U w Q key g) {x r} (h : Step U w Q key g x u r u') {a t L b N s}
    (e : right U w Q key g x (u.up.1, u.log, u.book, u.note, u.low, ()) = .pure (a, t, L, b, N, s, ())) : r = a ∧ u'.up = (t, L, b, N, s) := by
  have := lower m h
  rw [e, PMF.mem_support_pure_iff] at this
  obtain ⟨n, T, _, w', L', b', N', s'⟩ := u'
  cases this
  exact ⟨rfl, rfl⟩
/-- The code of the simulator for a move. -/
abbrev code (t : J.Board × Set Item × Prop) (x : X.Move ⊕ J.R.Turn C) :=
  Knit.moving (falsePorts t.1) t.1 (fun x => (fun r => (r, followed t x r)) <$> Knit.play x) t x
theorem right_move (x : X.Move ⊕ J.R.Turn C) (t : J.Board × Set Item × Prop) (O : J.Oath C) (L b N s) : right U w Q key g (.inr (.move x)) ((t, O), L, b, N, s, ()) =
    (lawWith (inner U w Q key g) (code t x) (N, s, ())).map fun r => (r.1.1, (({ r.1.2.1.1 with records := r.1.2.2 }, r.1.2.1.2), O), L, b, r.2) := by
  simp only [right, under, Knit.feigned]
  rw [lawWith_map, tower_port, PMF.map_comp, PMF.map_comp]; rfl
/-- The state after a move `y` with the reply `a` that leaves the holders in the state `s`. -/
def upAfter (u : Sim J C) (y : X.Move) (a : y.Reply) (s : X.State) : Upper J C := let t := followed u.up.1.1 (.inl y : X.Move ⊕ J.R.Turn C) a
  ((({ t.1 with records := u.board.records }, t.2), u.oath), u.log, u.book, u.note, ((s, u.inside.1.2), u.seats), u.trail)
theorem moved (m : Lowers U w Q key g) {x : X.Move} {r} (h : Step U w Q key g (.inr (.move (.inl x))) u r u') {y : X.Move} {f : y.Reply → Option x.Reply}
    (e : code (C := C) u.up.1.1 (.inl x) = (fun r => (f r.1, r.2, u.board.records)) <$> (fun r => (r, followed u.up.1.1 (.inl y) r)) <$> Knit.play (.inl y)) :
    ∃ a s, (a, s) ∈ (fixed (low g) (Course.shownMoved J.R (Firm.move C U.1 Q key) y u.state)).support ∧ r = f a ∧ u'.up = upAfter u y a s := by
  have := lower m h
  rw [show u.up.1 = (u.up.1.1, u.oath) from rfl, right_move, e, lawWith_map, lawWith_map, inner_play, below_move] at this
  simp only [PMF.map_comp, PMF.mem_support_map_iff] at this
  obtain ⟨⟨a, s⟩, hy, e⟩ := this
  obtain ⟨n, T, _, w', L', b', N', s'⟩ := u'
  cases e
  exact ⟨a, s, hy, rfl, rfl⟩
theorem code_plain {x : X.Move} (e : ∀ y m n, x ≠ .name y m n) (t : J.Board × Set Item × Prop) : code (C := C) t (.inl x) = if Ledger.Gone x then pure (none, t, t.1.records)
    else (fun r => (some r.1, r.2, t.1.records)) <$> (fun r => (r, followed t (.inl x) r)) <$> Knit.play (.inl x) := by
  cases x <;> first | rfl | exact (e _ _ _ rfl).elim
theorem gone_move (m : Lowers U w Q key g) {x : X.Move} {r} (h : Step U w Q key g (.inr (.move (.inl x))) u r u') (hx : Ledger.Gone x) : r = none ∧ u'.up = u.up := by
  refine sure m h ?_
  rw [show u.up.1 = (u.up.1.1, u.oath) from rfl, right_move, code_plain (by rintro _ _ _ rfl; exact hx), if_pos hx, lawWith_pure, PMF.pure_map]
theorem followed_plain {x : X.Move} (e : ∀ y m n, x ≠ .name y m n) (t : J.Board × Set Item × Prop) (a) : (followed t (.inl x : X.Move ⊕ J.R.Turn C) a).1 = t.1 := by
  cases x <;> first | rfl | exact (e _ _ _ rfl).elim
theorem followed_rest (x : X.Move) (t : J.Board × Set Item × Prop) (a) :
    { (followed t (.inl x : X.Move ⊕ J.R.Turn C) a).1 with front := {} } = { t.1 with front := {} } := by
  by_cases e : ∃ y m n, x = .name y m n
  · obtain ⟨y, m, n, rfl⟩ := e
    rcases y with _ | _ | _ | _ <;> rfl
  · rw [followed_plain fun y m n c => e ⟨y, m, n, c⟩]
theorem held_after {y : X.Move} {a s} (e : u'.up = upAfter u y a s) : heldOf u' = heldOf u ∧ u'.note = u.note ∧ u'.trail = u.trail := by
  obtain ⟨n, T, _, up⟩ := u'
  cases e
  have := followed_rest (C := C) y u.up.1.1 a
  refine ⟨?_, rfl, rfl⟩
  simp only [heldOf, upAfter, Sim.board] at this ⊢
  simp only [Joint.Board.mk.injEq, true_and] at this
  simp only [this.1, this.2.1]
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem moved_plain {σ : Type} {M : Type → Type 1} [Monad M] (play : (x : X.Move) → σ → M (x.Reply × σ)) {x : X.Move} (h : Passed (.inr x)) (s : σ) :
    Course.shownMoved J.R play x s = play x s := by
  cases x with
  | pass j b K => exact (h.2.1 j b K rfl).elim
  | name y m n => exact (h.1.2 y m n rfl).elim
  | late x =>
    cases x with
    | call x n => cases x <;> first | rfl | exact (h.2.2 _ _ _ rfl).elim
    | _ => rfl
  | _ => rfl
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
/-- How a move changes the record of the simulator of runs. -/
theorem note_after {a : All X} {s : X.State} (k : Run.Kept C key s) {x : X.Move} {r s'} (h : (r, s') ∈ (fixed a (Firm.move C U.1 Q key x s)).support) :
    opened s' = ((Run.noteOf s).after x r).e := by
  have hr : ((r, s'), ()) ∈ (lawWith (byFun a) (Firm.move C U.1 Q key x s) ()).support := by
    rw [Sworn.law_byFun]; exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
  exact congrArg (·.e) ((Run.noted X C Unit (byFun a) U.1 Q key).2 x s () k _ hr).2.2
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem after_e (n : Course.Notebook X) {x : X.Move} (h : ∀ a k m, x ≠ .late (.call (.nonce a k) m)) (r) : (n.after x r).e = n.e := by
  cases x with
  | lock j b => simp only [Course.Notebook.after]; split <;> rfl
  | late x =>
    cases x with
    | call x m =>
      cases x with
      | nonce => exact (h _ _ _ rfl).elim
      | coin => simp only [Course.Notebook.after]; split <;> rfl
      | kit => simp only [Course.Notebook.after]; split <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl
end Small
open Small

theorem onMoves_of (marginal : Marginal) : OnMoves := fun p X J _ _ _ C U w Q ε key g fine ok u u' up => by
  have m : Lowers U w Q key g := marginal p X J C U w Q ε key g fine ok
  refine ⟨fun z r h => sure m h ?_, fun x r h => ?_, fun j n K r h => ?_, fun a k n r h => ?_, fun y k n r h => ?_⟩
  · simp only [right, under, Knit.feigned]
    rw [tower_port_map _ _ _ _ _ (inner_hash U w Q key g _ _ z), PMF.pure_map]
    rfl
  · by_cases hx : Ledger.Gone x
    · obtain ⟨a, b⟩ := gone_move m h hx
      obtain ⟨n, T, _, up⟩ := u'
      cases b
      exact ⟨rfl, rfl, rfl, fun _ => ⟨a, rfl⟩, fun c => (c.1.1 hx).elim⟩
    by_cases e : ∃ y k n, x = .name y k n
    · obtain ⟨y, k, n, rfl⟩ := e
      obtain ⟨a, s, -, -, b⟩ := moved m h (y := Ledger.trimmed (.name y (J.placed y k) n)) (f := fun _ => some ()) rfl
      obtain ⟨c₁, c₂, c₃⟩ := held_after b
      exact ⟨c₁, c₂, c₃, fun c => (hx c).elim, fun c => (c.1.2 _ _ _ rfl).elim⟩
    · have e' : ∀ y k n, x ≠ .name y k n := fun y k n c => e ⟨y, k, n, c⟩
      obtain ⟨a, s, c, d, b⟩ := moved m h (f := some) ((code_plain e' _).trans (if_neg hx))
      obtain ⟨c₁, c₂, c₃⟩ := held_after b
      refine ⟨c₁, c₂, c₃, fun c => (hx c).elim, fun hp => ?_⟩
      rw [moved_plain _ hp] at c
      obtain ⟨n, T, _, up'⟩ := u'
      cases b
      refine ⟨congrArg (·.front) (followed_plain e' u.up.1.1 a), ?_, a, d, c⟩
      exact (note_after up.runs.run c).trans (after_e _ (fun a k m c => hp.2.2 a k m (congrArg _ c)) _)
  · obtain ⟨a, s, c, d, b⟩ := moved m h (f := some) ((code_plain (fun _ _ _ e => by cases e) _).trans (if_neg id))
    cases mem_fixed_pure.1 c
    exact ⟨d, b⟩
  · obtain ⟨a', s, c, d, b⟩ := moved m h (f := some) ((code_plain (fun _ _ _ e => by cases e) _).trans (if_neg id))
    obtain ⟨n', T, _, up'⟩ := u'
    cases b
    refine ⟨rfl, a', d, c, (note_after (x := .late (.call (.nonce a k) n)) up.runs.run c).trans ?_⟩
    obtain ⟨_ | v, _⟩ := a' <;> rfl
  · obtain ⟨a, s, c, d, b⟩ := moved m h (y := Ledger.trimmed (.name y (J.placed y k) n)) (f := fun _ => some ()) (by rcases y with _ | _ | _ | _ <;> rfl)
    have c' : (a, s) ∈ (fixed (low g) (Firm.move C U.1 Q key (.name y (trim (J.placed y k)) n) u.state)).support := by
      rcases y with _ | _ | _ | _ <;> exact c
    obtain ⟨n', T, _, up'⟩ := u'
    cases b
    refine ⟨d, (Prod.mk.inj (mem_fixed_pure.1 c')).2, ?_⟩
    rw [← up.tracks.1.2.2.1]
    rcases y with _ | _ | _ | _ <;> rfl

end RobustTables.Passes.Onward
