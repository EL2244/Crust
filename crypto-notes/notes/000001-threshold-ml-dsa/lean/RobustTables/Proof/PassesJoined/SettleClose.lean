import RobustTables.Proof.PassesJoined.SettleBase

/-! # The run in both worlds: the lists and the accounts -/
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
set_option linter.unusedSectionVars false
namespace Settling
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {M : Set Item} {u₀ u u' : Sim J C} {t : X.Asked × Ideal X} {D : ℤ} {n : Name} {K : Finset Name}

/-- The state after the parties in `S` have passed, if there is one. -/
def after (n : Name) (K : Finset Name) (S : Finset p.Party) (s : X.State) : X.State := if S = ∅ then s else passing n K S s
theorem after_stage (S : Finset p.Party) (s : X.State) {j} (h : j ∉ S) : (after n K S s).1.stage j n = s.1.stage j n := by
  unfold after; split_ifs
  · rfl
  · exact if_neg fun c => h c.1
theorem after_pass {S : Finset p.Party} {s : X.State} {j} (h : j ∉ S) (ready : s.1.stage j n = .ready) (new : s.1.chosen n = none) (sub : K ⊆ (X.attempts n).toFinset) :
    ((after n K S s).1.note ∅ (.pass j n K), (after n K S s).2) = after n K (insert j S) s := by
  have c : (after n K S s).1.stage j n = .ready ∧ K ⊆ (X.attempts n).toFinset ∧ ∀ K' ∈ (after n K S s).1.chosen n, K' = K := by
    refine ⟨(after_stage S s h).trans ready, sub, fun K' e => ?_⟩
    unfold after at e
    split_ifs at e
    · rw [new] at e; cases e
    · simp only [passing, update_self] at e; exact (Option.some.inj e).symm
  rw [Front.note, if_pos c, after, after, if_neg (insert_ne_empty j S)]
  split_ifs with e
  · subst e
    simp only [passing, Front.move, Prod.mk.injEq, and_true]
    congr 1
    funext i b
    by_cases a : i = j
    · subst a; by_cases d : b = n
      · subst d; simp
      · simp [d]
    · simp [a]
  · simp only [passing, Front.move, Prod.mk.injEq, and_true, update_idem]
    congr 1
    funext i b
    by_cases a : i = j
    · subst a; by_cases d : b = n
      · subst d; simp
      · simp [d]
    · simp [a]
theorem after_opened (S : Finset p.Party) (s : X.State) : opened (after n K S s) = opened s := by unfold after; split_ifs <;> rfl

variable (U w key g) in
/-- While the lists go out, from the state `u₁`, after the parties in `S`. -/
structure Going (E : Set Name) (n : Name) (K : Finset Name) (y : J.Dossier C) (u₁ : Sim J C) (S : Finset p.Party) (u : Sim J C) : Prop where
  up : Upheld U w key g u
  grows : Grows u₁ u
  front : u.front = u₁.front
  fresh : Fresh (insert n E) u
  records : u.board.records = u₁.board.records
  state : u.state = if ∑ l ∈ X.crew n, (y.list l).1 () = 0 then after n K S u₁.state else u₁.state
  rest : ∀ j ∉ S, u.track.runs j n = u₁.track.runs j n ∧ u.seats.1.seat y.view.last j = u₁.seats.1.seat y.view.last j
theorem lists (k : Kit U ε J C) {E : Set Name} {y : J.Dossier C} {u₁ : Sim J C} (at' : AtList (mid g).links n K y u₁) (ready : Staged (C := C) n .ready u₁.state)
    (new : u₁.state.1.chosen n = none) (sub : K ⊆ (X.attempts n).toFinset) (front : u₁.front = u₀.front) (same : opened u₁.state = opened u₀.state)
    (l : List p.Party) (S : Finset p.Party) (nd : l.Nodup) (hl : ∀ j ∈ l, j ∈ X.crew n \ C ∧ j ∉ S) (h : Going U w key g E n K y u₁ S u) :
    In U w Q key g M u₀ (l.forM fun j => (fun _ => ()) <$> turn (.list j n y.list)) u t fun _ u' t' => t' = t ∧ Going U w key g E n K y u₁ (S ∪ l.toFinset) u' := by
  induction l generalizing S u with
  | nil => exact .pure ⟨rfl, by simpa using h⟩
  | cons j l ih =>
    obtain ⟨hj, out⟩ := hl j (by simp)
    have st : u.state.1.stage j n = .ready := by
      rw [h.state]; split_ifs
      exacts [(after_stage S _ out).trans (ready j hj), ready j hj]
    have op : opened u.state = opened u₀.state := by
      rw [h.state, ← same]; split_ifs
      exacts [after_opened .., rfl]
    have one : In U w Q key g M u₀ (turn (.list j n y.list)) u t fun _ _ t' => t' = t := by
      have := k.listed p X J C U w Q ε key g k.fine k.ok j n y.list M (fun _ => False) u t.1 t.2 h.up st
      rw [h.front, front, op] at this
      unfold In
      rw [show lawWith (onDeed U w Q key g) (turn (.list j n y.list)) u = onDeed U w Q key g (.inr (.move (.inr (.list j n y.list)))) u from lawWith_call ..]
      exact Coupled.mono this (fun _ _ e => .inr ⟨⟨e.1, e.2.1⟩, e.2.2⟩) le_rfl le_rfl
    show In U w Q key g M u₀ (((fun _ => ()) <$> turn (.list j n y.list)) >>= fun _ => l.forM _) u t _
    rw [bind_map_left]
    refine (one.path.mono (R' := fun _ u' t' => t' = t ∧ Going U w key g E n K y u₁ (insert j S) u') ?_).bind k ?_
    · rintro r u' _ ⟨rfl, a⟩
      have s : Step U w Q key g (.inr (.move (.inr (.list j n y.list)))) u r u' := (path_call (R := Two (fun _ => Out) Knit.Deed.Reply) (x := Sum.inr _)).1 a
      obtain ⟨gr, bad | up⟩ := k.keeps p X J C U w Q ε key g k.fine k.ok (.inr (.move (.inr (.list j n y.list)))) u r u' trivial h.up trivial s
      · exact .inl bad
      obtain ⟨r₁, -, x, r₂⟩ := at'.held j hj
      obtain ⟨b₁, b₂, b₃, b₄⟩ := k.lists p X J C U w Q ε key g k.fine k.ok n K y j E u u' r h.up hj st ((h.rest j out).1.trans r₁) at'.first h.fresh
        ⟨x, (h.rest j out).2.trans r₂.1, r₂.2⟩ s
      refine .inr ⟨rfl, up, h.grows.trans gr, (k.turn p X J C U w Q ε key g k.fine k.ok u u' (.list j n y.list) r h.up s).2.2.2.2.1.trans h.front, b₁, b₂.trans h.records, ?_, fun i hi => ?_⟩
      · rw [b₄, h.state]
        split_ifs
        exacts [after_pass out (ready j hj) new sub, rfl]
      · have ne : i ≠ j := fun e => hi (e ▸ mem_insert_self ..)
        have := h.rest i fun c => hi (mem_insert_of_mem c)
        exact ⟨(b₃ i ne).1.trans this.1, (b₃ i ne).2.trans this.2⟩
    · rintro _ u' _ ⟨rfl, h'⟩
      have nd' := List.nodup_cons.1 nd
      refine (ih (insert j S) nd'.2 (fun i hi => ⟨(hl i (by simp [hi])).1, fun c => ?_⟩) h').mono fun _ _ _ e => .inr ⟨e.1, ?_⟩
      · exact (mem_insert.1 c).elim (fun e => nd'.1 (e ▸ hi)) (hl i (by simp [hi])).2
      · simpa [insert_union_comm, union_insert, insert_union] using e.2

theorem near_later {v : Ideal X} (h : Near D u v) (c : u.count ≤ u'.count) {s : X.State} (e : bare u'.state = bare s) : Near D u' (v.1, s) := by
  obtain ⟨c₁, c₂, c₃⟩ : u.count.1 ≤ u'.count.1 ∧ u.count.2.1 ≤ u'.count.2.1 ∧ u.count.2.2 ≤ u'.count.2.2 := c
  refine ⟨e, h.hash.trans c₁, h.tries.trans (add_le_add c₂ c₃), h.others.trans ?_⟩
  have : (J.Y.most : ℤ) * u.count.2.2 ≤ J.Y.most * u'.count.2.2 := by exact_mod_cast Nat.mul_le_mul_left _ c₃
  omega
variable {Z : J.Cheats C}
variable (U w key g) in
/-- How a run ends. -/
structure Ends (D : ℤ) (E : Set Name) (n : Name) (K : Finset Name) (u₀ u₁ : Sim J C) (N : J.Net Z.σ) (r : Option (p.Party × Bool) × J.Net Z.σ) (u : Sim J C) (v : Ideal X) : Prop where
  up : Upheld U w key g u
  grows : Grows u₁ u
  front : u.front = u₀.front
  fresh : Fresh (insert n E) u
  net : r.2.front = N.front ∧ r.2.fixed = N.fixed ∧ r.2.begun = N.begun ∧ r.2.off ⊆ C ∧ ¬ r.2.stalled
  values : opened u.state = opened u₀.state
  ideal : v.2.1 = u₀.state.1
  near : r.1.elim (Near D u (v.1, passing n K (X.crew n \ C) v.2)) fun y => y.1 ∈ X.crew n ∩ C ∧ Near D u v
theorem ending_some {σ : Type} {e : Event p} (N : J.Net σ) (h : e.all.Nonempty) : ∃ y, (ending e N).1 = some y ∧ y.1 ∈ e.all := by
  unfold ending
  dsimp only
  split_ifs with a b
  · exact ⟨_, rfl, mem_union_left _ (min'_mem _ a)⟩
  · exact ⟨_, rfl, mem_union_right _ (min'_mem _ b)⟩
  · obtain ⟨j, hj⟩ := h
    exact (mem_union.1 hj).elim (fun c => (a ⟨j, c⟩).elim) fun c => (b ⟨j, c⟩).elim
theorem Link.ideal {v : Ideal X} (h : Link U w key g D u₀ u v) : v.2.1 = u₀.state.1 :=
  (show v.2.1 = u.state.1 from (congrArg (·.1) h.near.state).symm).trans (calm_front h.calm)
/-- An event on cheaters. -/
theorem ends_event {v : Ideal X} {E u₁} {N N' : J.Net Z.σ} (h : Link U w key g D u₀ u v) (gr : Grows u₁ u) (fr : Fresh (insert n E) u) {e : Event p} (ne : e.all.Nonempty)
    (sub : e.all ⊆ X.crew n ∩ C) (net : N'.front = N.front ∧ N'.fixed = N.fixed ∧ N'.begun = N.begun ∧ N'.off ⊆ C ∧ ¬ N'.stalled) :
    Ends U w key g D E n K u₀ u₁ N (ending e N') u v := by
  obtain ⟨y, e₁, e₂⟩ := ending_some N' ne
  refine ⟨h.up, gr, h.front, fr, ⟨net.1, net.2.1, net.2.2.1, union_subset net.2.2.2.1 (sub.trans inter_subset_right), net.2.2.2.2⟩, calm_opened h.calm, h.ideal, ?_⟩
  rw [e₁]; exact ⟨sub e₂, h.near⟩
end Settling

end RobustTables.Passes.Onward
