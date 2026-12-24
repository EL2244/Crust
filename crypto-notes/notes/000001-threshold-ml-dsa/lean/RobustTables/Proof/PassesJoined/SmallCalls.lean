import RobustTables.Proof.PassesJoined.SmallMoves

/-! # The short calls and the steps of runs in the simulated run -/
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
section Calls
variable (m : Lowers U w Q key g)
include m
theorem ask_step {z r} (hz : ∀ l e k, z ≠ .pad l e k) (h : Step U w Q key g (.inr (.ask z)) u r u') :
    r = more g z ∧ u'.up = (u.up.1, u.log, u.book, Knitting.noted z (more g z) u.note, u.low) := by
  refine sure m h ?_
  erw [right_deed U w Q key g (fun _ e => by cases e)]
  simp only [deed]
  rw [tower_port_map _ _ _ _ _ (false_more U w Q key g _ _ _ hz), PMF.pure_map]
theorem pad_step {l e k r} (h : Step U w Q key g (.inr (.ask (.pad l e k))) u r u') :
    (∃ N, u.note ⊆ N ∧ u'.up = (u.up.1, u.log, u.book, N, u.low)) ∧ (Meets C e → k = keysIn g e → r = Fixed.pads (low g) C l e) := by
  by_cases c : Meets C e ∧ k = keysIn g e
  · have : lawWith (inner U w Q key g) ((falsePorts u.board).extra (.inl (.pad l e k))) (u.note, u.low, ()) =
        .pure (latesOf (low g) (.inl (.known l)) e, u.note, u.low, ()) := by
      simp only [falsePorts]
      rw [lawWith_seq, inner_keys, PMF.pure_bind, if_pos c, lawWith_map]
      erw [false_late]; exact PMF.pure_map _ _
    have v : r = latesOf (low g) (.inl (.known l)) e ∧ u'.up = (u.up.1, u.log, u.book, u.note, u.low) := by
      refine sure m h ?_
      erw [right_deed U w Q key g (fun _ e => by cases e)]
      simp only [deed]
      rw [tower_port_map _ _ _ _ _ this, PMF.pure_map]
    exact ⟨⟨_, List.Subset.refl _, v.2⟩, fun _ _ => v.1.trans (if_pos c.1).symm⟩
  · have : lawWith (inner U w Q key g) ((falsePorts u.board).extra (.inl (.pad l e k))) (u.note, u.low, ()) =
        .pure (more g (.pad l e k), ⟨.pad l e k, more g (.pad l e k)⟩ :: u.note, u.low, ()) := by
      simp only [falsePorts]
      rw [lawWith_seq, inner_keys, PMF.pure_bind, if_neg c]
      exact inner_more ..
    have v : r = more g (.pad l e k) ∧ u'.up = (u.up.1, u.log, u.book, ⟨.pad l e k, more g (.pad l e k)⟩ :: u.note, u.low) := by
      refine sure m h ?_
      erw [right_deed U w Q key g (fun _ e => by cases e)]
      simp only [deed]
      rw [tower_port_map _ _ _ _ _ this, PMF.pure_map]
    exact ⟨⟨_, List.subset_cons_self .., v.2⟩, fun a d => (c ⟨a, d⟩).elim⟩
theorem pairs_step {r} (h : Step U w Q key g (.inr .pairs) u r u') : u'.up = u.up := by
  refine (sure m h (a := fun e => if Meets C e then keysIn g e else 0) ?_).2
  erw [right_deed U w Q key g (fun _ e => by cases e)]
  simp only [deed]
  erw [tower_port_map _ _ _ _ _ (inner_keys U w Q key g _ _), PMF.pure_map]
theorem keys_step {r} (h : Step U w Q key g (.inr .keys) u r u') : (r = fun j => (u.book.key j).1) ∧ u'.up = u.up := by
  refine sure m h ?_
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
end Calls
theorem still {N} (e : u'.up = (u.up.1, u.log, u.book, N, u.low)) : Still u u' := by
  obtain ⟨n, T, _, up⟩ := u'
  cases e
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Steps of runs -/
theorem trod_grows (c : Links J C) (z) (T : Trail J) (y a) (h : T y = some a) : trod c z T y = some a := by
  cases z with
  | inr => exact h
  | inl z =>
    simp only [trod]
    by_cases e : y = z
    · subst e; rw [update_self, h]; rfl
    · rwa [update_of_ne e]
/-- The records after a step. The calls on the chain join the record of such calls. -/
theorem law_recorded (B : J.Board) (x : J.R.Turn C) (r : x.Reply) (N : Note J C) (s : Low J C)
    (name : ∀ j b y, x = .start j b y → ¬ HEq r (none : Option J.R.Msg) → s.1.1.2.1.offers b ≠ none) :
    ∃ T : Trail J, (∀ z a, s.2 z = some a → T z = some a) ∧ lawWith (inner U w Q key g) (Knit.recorded (falsePorts B) B x r) (N, s, ()) =
      .pure (Knitting.recordOf (mid g).links B.records x r, N, (s.1, T), ()) := by
  cases x with
  | start j b y =>
    cases r with
    | none => exact ⟨s.2, fun _ _ => id, rfl⟩
    | some m =>
      refine ⟨_, trod_grows (mid g).links (.inl (.name (b, y))) s.2, ?_⟩
      simp only [Knit.recorded, Knitting.recordOf]
      rw [lawWith_map, false_chain U w Q key g N s B (by rintro _ _ ⟨⟩; exact name j b y rfl (by simp)), PMF.pure_map]; rfl
  | reply j b y =>
    cases r with
    | none => exact ⟨s.2, fun _ _ => id, rfl⟩
    | some m =>
      simp only [Knit.recorded, Knitting.recordOf]
      cases B.records j b with
      | none => exact ⟨s.2, fun _ _ => id, rfl⟩
      | some t =>
        refine ⟨_, trod_grows (mid g).links (.inl (.step (t.now.said.length + 1) t.now.last y)) s.2, ?_⟩
        simp only [Option.elim_some]
        rw [lawWith_map, false_chain U w Q key g N s B (fun _ _ e => by cases e), PMF.pure_map]; rfl
  | root j b y => cases r <;> exact ⟨s.2, fun _ _ => id, rfl⟩
  | _ => exact ⟨s.2, fun _ _ => id, rfl⟩
/-- A start is answered only on a batch whose values stand. -/
theorem start_offers (c : Links J C) (s : Low J C) {j b x y} (h : y ∈ (trailed U w s c (.start j b x)).support) (e : y.1.1.1 ≠ none) : y.1.1.2.1.offers b ≠ none := by
  have h' : y.1 ∈ (turned U w c s.1 (.start j b x)).support := by rw [← trailed_fst]; exact (PMF.mem_support_map_iff ..).2 ⟨y, h, rfl⟩
  generalize y.1 = v at h' e ⊢
  simp only [turned, stepping, Course.running, Course.onBatch] at h'
  split at h'
  next k o hk ho =>
    split_ifs at h'
    · cases (PMF.mem_support_pure_iff _ _).1 h'
      simp [Course.Track.put, ho]
    all_goals cases (PMF.mem_support_pure_iff _ _).1 h'; exact (e rfl).elim
  next => cases (PMF.mem_support_pure_iff _ _).1 h'; exact (e rfl).elim
theorem followed_turn (t : J.Board × Set Item × Prop) (x : J.R.Turn C) (a) : (followed t (.inr x) a).1.front = t.1.front := by
  cases x <;> simp only [followed]
  split <;> rfl
end Small
open Small

theorem onSmall_of (marginal : Marginal) : OnSmall := fun p X J _ _ _ C U w Q ε key g fine ok u u' => by
  have m : Lowers U w Q key g := marginal p X J C U w Q ε key g fine ok
  refine ⟨fun z r hz h => ?_, fun l e k r h => ?_, fun r h => pairs_step m h, fun r h => keys_step m h, fun j r h => ?_, fun a k r h => ?_⟩
  · obtain ⟨rfl, b⟩ := ask_step m hz h
    exact ⟨rfl, still b, by simp only [Sim.note]; rw [b]⟩
  · obtain ⟨⟨N, -, b⟩, v⟩ := pad_step m h
    exact ⟨still b, v⟩
  · simp only [Sim.log, Sim.book, Sim.low]
    rw [secret_step m h]
    exact ⟨rfl, rfl, rfl, fun c => by rw [if_pos c]; exact Set.mem_insert _ _⟩
  · simp only [Sim.oath]
    rw [fix_step m h]
    exact ⟨rfl, rfl, nofun⟩

theorem onTurn_of (marginal : Marginal) : OnTurn := fun p X J _ _ _ C U w Q ε key g fine ok u u' x r _ h => by
  have this := lower (marginal p X J C U w Q ε key g fine ok) h
  rw [show u.up.1 = (u.up.1.1, u.oath) from rfl, right_move, code, Knit.moving, lawWith_seq, lawWith_map, inner_play, below_turn] at this
  simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, PMF.mem_support_bind_iff, comp_apply] at this
  obtain ⟨y, hy, this⟩ := this
  obtain ⟨T, grow, e⟩ := law_recorded (U := U) (w := w) (Q := Q) (key := key) (g := g) u.board x y.1.1.1 u.note
    ((Knitting.passed u.inside y.1.1.2.1 y.1.1.2.2, y.1.2), y.2) (by
      rintro j b z rfl ne
      have := start_offers _ _ hy fun c => ne (heq_of_eq c)
      rcases y with ⟨⟨⟨_, _, _ | _⟩, _⟩, _⟩ <;> exact this)
  erw [lawWith_seq, e, PMF.pure_bind, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at this
  obtain ⟨n, R', _, t', L', b', N', s'⟩ := u'
  cases this
  exact ⟨rfl, rfl, rfl, rfl, followed_turn .., y, hy, rfl, rfl, grow, rfl⟩

end RobustTables.Passes.Onward
