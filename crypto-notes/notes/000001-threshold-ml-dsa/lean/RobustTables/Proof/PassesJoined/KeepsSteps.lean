import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Joined.Game.OnPoint

/-! # What the short calls of the simulated run leave -/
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
namespace Resting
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
theorem hash_step (m : Lowers U w Q key g) {z r} (h : Step U w Q key g (.inl z) u r u') : u'.up = u.up := by
  refine (sure m h (a := low g (.inl (.inl (.inl z)))) ?_).2
  simp only [right, under, Knit.feigned]
  rw [tower_port_map _ _ _ _ _ (inner_hash U w Q key g _ _ z), PMF.pure_map]
variable (m : Lowers U w Q key g)
include m
theorem ask_step {z r} (hz : ∀ l e k, z ≠ .pad l e k) (h : Step U w Q key g (.inr (.ask z)) u r u') :
    u'.up = (u.up.1, u.log, u.book, Knitting.noted z (more g z) u.note, u.low) := by
  refine (sure m h (a := more g z) ?_).2
  erw [right_deed U w Q key g (fun _ e => by cases e)]
  simp only [deed]
  rw [tower_port_map _ _ _ _ _ (false_more U w Q key g _ _ _ hz), PMF.pure_map]
theorem pad_step {l e k r} (h : Step U w Q key g (.inr (.ask (.pad l e k))) u r u') : ∃ N, u.note ⊆ N ∧ u'.up = (u.up.1, u.log, u.book, N, u.low) := by
  by_cases c : Meets C e ∧ k = keysIn g e
  · have : lawWith (inner U w Q key g) ((falsePorts u.board).extra (.inl (.pad l e k))) (u.note, u.low, ()) =
        .pure (latesOf (low g) (.inl (.known l)) e, u.note, u.low, ()) := by
      simp only [falsePorts]
      rw [lawWith_seq, inner_keys, PMF.pure_bind, if_pos c, lawWith_map]
      erw [false_late]; exact PMF.pure_map _ _
    refine ⟨_, List.Subset.refl _, (sure m h (a := latesOf (low g) (.inl (.known l)) e) ?_).2⟩
    erw [right_deed U w Q key g (fun _ e => by cases e)]
    simp only [deed]
    rw [tower_port_map _ _ _ _ _ this, PMF.pure_map]
  · have : lawWith (inner U w Q key g) ((falsePorts u.board).extra (.inl (.pad l e k))) (u.note, u.low, ()) =
        .pure (more g (.pad l e k), ⟨.pad l e k, more g (.pad l e k)⟩ :: u.note, u.low, ()) := by
      simp only [falsePorts]
      rw [lawWith_seq, inner_keys, PMF.pure_bind, if_neg c]
      exact inner_more ..
    refine ⟨⟨.pad l e k, more g (.pad l e k)⟩ :: u.note, List.subset_cons_self .., (sure m h (a := more g (.pad l e k)) ?_).2⟩
    erw [right_deed U w Q key g (fun _ e => by cases e)]
    simp only [deed]
    rw [tower_port_map _ _ _ _ _ this, PMF.pure_map]
theorem pairs_step {r} (h : Step U w Q key g (.inr .pairs) u r u') : u'.up = u.up := by
  refine (sure m h (a := fun e => if Meets C e then keysIn g e else 0) ?_).2
  erw [right_deed U w Q key g (fun _ e => by cases e)]
  simp only [deed]
  erw [tower_port_map _ _ _ _ _ (inner_keys U w Q key g _ _), PMF.pure_map]
theorem keys_step {r} (h : Step U w Q key g (.inr .keys) u r u') : u'.up = u.up := by
  refine (sure m h (a := fun j => (u.book.key j).1) ?_).2
  erw [right_deed U w Q key g (fun _ e => by cases e)]
  simp only [deed]
  rw [lawWith_map, tower_keys, PMF.pure_map, PMF.pure_map]
theorem secret_step {j r} (h : Step U w Q key g (.inr (.secret j)) u r u') :
    u'.up = (u.up.1, u.log, if j ∈ C then { u.book with shown := insert j u.book.shown } else u.book, u.note, u.low) := by
  refine (sure m h (a := if j ∈ C then some (u.book.key j).2 else none) ?_).2
  erw [right_deed U w Q key g (fun _ e => by cases e)]
  simp only [deed]
  split_ifs
  · rw [lawWith_map, tower_show, PMF.pure_map, PMF.pure_map]
  · simp only [lawWith_pure, PMF.pure_map]
theorem fix_step {a k r} (h : Step U w Q key g (.inr (.fix a k)) u r u') :
    u'.up = ((u.up.1.1, { u.oath with fixed := some (u.oath.fixed.getD (a, k)) }), u.up.2) := by
  refine (sure m h (a := ()) ?_).2
  erw [right_deed U w Q key g (fun _ e => by cases e)]
  simp only [deed, lawWith_pure, PMF.pure_map]
/-- What a request to sign leaves. -/
theorem signing_step (k : Sworn.Kept C U.1 key (low g) u.state) {j l d mine ψ r} (h : Step U w Q key g (.inr (.sign j l d mine ψ)) u r u') :
    u'.up = u.up ∨ ∃ a s N b, (a, s) ∈ (fixed (low g) (Firm.move C U.1 Q key (.late (.sign j d.view.list.coin l)) u.state)).support ∧ s.1 = u.state.1 ∧
      s.2.1.toCore = u.state.2.1.toCore ∧ u.note ⊆ N ∧ b.key = u.book.key ∧ u.book.signed ⊆ b.signed ∧ b.shown = u.book.shown ∧
      u'.up = (u.up.1, u.log, b, N, ((s, u.inside.1.2), u.seats), u.trail) := by
  by_cases hj : j ∈ C
  · refine .inl (sure m h (a := none) ?_).2
    erw [right_deed U w Q key g (x := .sign ..) fun _ => nofun]
    simp only [deed, signing, if_pos hj, lawWith_map, lawWith_pure, PMF.pure_map]
  obtain ⟨S, e⟩ := Knitting.fixed_sign (U := U) (Q := Q) (key := key) (C := C) (low g) u.state j d.view.list.coin l
  have e' : lawWith (inner U w Q key g) ((falsePorts u.board).holds j d.view.list.coin l) (u.note, u.low, ()) =
      .pure (Holding u.state j d.view.list.coin l, u.note, ((((u.state.1, { u.state.2.1 with signed := S }, u.state.2.2), u.inside.1.2), u.seats), u.trail), ()) :=
    (inner_play U w Q key g _ _ _).trans (by rw [below_plain U w Q key _ _ rfl e, PMF.pure_map])
  have mv : (Holding u.state j d.view.list.coin l, (u.state.1, { u.state.2.1 with signed := S }, u.state.2.2)) ∈
      (fixed (low g) (Firm.move C U.1 Q key (.late (.sign j d.view.list.coin l)) u.state)).support := by rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  have v := lower m h
  erw [right_deed U w Q key g (x := .sign ..) fun _ => nofun] at v
  simp only [deed, lawWith_map, PMF.map_comp, signing, if_neg hj] at v
  rw [tower_port_seq _ _ _ _ _ (false_told U w Q key g _ k hj _ _), tower_port_seq _ _ _ _ _ e'] at v
  obtain ⟨n', T, _, w', L', b', N', s'⟩ := u'
  split_ifs at v with c
  · rw [tower_port_seq _ _ _ _ _ (false_more U w Q key g _ _ _ (z := .sketch s(j, l) d) fun _ _ _ => nofun), tower_sign, PMF.map_comp, PMF.mem_support_map_iff] at v
    obtain ⟨σ, a, v⟩ := v
    cases v
    exact .inr ⟨_, _, _ :: u.note, { u.book with signed := _ :: u.book.signed }, mv, rfl, rfl, List.subset_cons_self .., rfl, List.subset_cons_self .., rfl, rfl⟩
  · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at v
    cases v
    exact .inr ⟨_, _, _, _, mv, rfl, rfl, List.Subset.refl _, rfl, List.Subset.refl _, rfl, rfl⟩
/-- What a request for points leaves. -/
theorem pointing_step {i j l d ψ ψ' σ σ' r} (h : Step U w Q key g (.inr (.point i j l d ψ ψ' σ σ')) u r u') :
    ∃ N, u.note ⊆ N ∧ u'.up = (u.up.1, u.log, u.book, N, u.low) := by
  have v := lower m h
  erw [right_deed U w Q key g (x := .point ..) fun _ => nofun] at v
  simp only [deed, lawWith_map, PMF.map_comp, pointing] at v
  obtain ⟨n', T, _, w', L', b', N', s'⟩ := u'
  rcases e : u.oath.fixed with _ | f <;> erw [e] at v
  · simp only [Option.elim_none, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at v
    cases v
    exact ⟨_, List.Subset.refl _, rfl⟩
  simp only [Option.elim_some] at v
  split_ifs at v with c
  swap
  · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at v
    cases v
    exact ⟨_, List.Subset.refl _, rfl⟩
  rw [tower_port_seq _ _ _ _ _ (false_more U w Q key g _ _ _ (z := .sketch s(j, l) d) fun _ _ _ => nofun), Knitting.Pointing.check_seq, Knitting.Pointing.check_seq] at v
  split_ifs at v with c'
  · rw [tower_port_map _ _ _ _ _ (false_world U w Q key g _ _ _ _ _ _), PMF.pure_map, PMF.mem_support_pure_iff] at v
    cases v
    exact ⟨_ :: u.note, List.subset_cons_self .., rfl⟩
  · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at v
    cases v
    exact ⟨_ :: u.note, List.subset_cons_self .., rfl⟩
end Resting

end RobustTables.Passes.Onward
