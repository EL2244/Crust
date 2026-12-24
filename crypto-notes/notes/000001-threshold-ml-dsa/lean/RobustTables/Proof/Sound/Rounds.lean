import RobustTables.Proof.Sound.RoundsChain

/-! # Progress: the requests after List -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
namespace Rounds
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z} {ε : ℝ}
  {w : X.Walk} {toss : Toss} {D : List Fp} {e : Name → Vec 5 Fq}

/-- The result of Pick at a position. -/
def Picks (key : Key) (g : X.Fixed) (V : Vault p) (l : Listing p) (toss : Toss) (y : ℕ × Option Chal) : Prop := ∃ x s, l.positions[y.1]? = some x ∧
  V.shifts (toss, l, y.1) = some s ∧ y.2 = (firstRank (chalAt g.hash key l x s)).map (chalAt g.hash key l x s)
theorem runs_picks {l : Listing p} {L : List ℕ} (len : ∀ i ∈ L, i < l.positions.length) (k : u.2.2.1.desk.book.key ≠ none) {picks : List (ℕ × Option Chal)}
    (h : Runs C C' Q key g Z (L.mapM fun i => (fun r => (i, firstAdmitted fun j => (r.2 j).2)) <$> candidates key.pub l toss i) u picks u') :
    Quiet g Z u u' ∧ picks.map (·.1) = L ∧ ∀ y ∈ picks, Picks key g u'.2.2.2 l toss y := by
  induction L generalizing u picks with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact ⟨.refl _, rfl, fun _ h => nomatch h⟩
  | cons i L ih =>
    simp only [List.mapM_cons, path_bind, path_pure, path_map] at h
    obtain ⟨_, u₁, ⟨r, h1, rfl⟩, rest, _, h2, rfl, rfl⟩ := h
    obtain ⟨q, s, c⟩ := runs_candidates k h1
    obtain ⟨q', e, f⟩ := ih (fun j hj => len j (List.mem_cons_of_mem _ hj)) (by rw [q.held]; exact k) h2
    refine ⟨q.trans q', by rw [List.map_cons, e], fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · have lt := len i List.mem_cons_self
      refine ⟨position { list := l } i, r.1, ?_, ((q'.beside l).kept l).2.2 _ _ s, ?_⟩
      · rw [position, List.getD_eq_getElem _ _ lt]; exact List.getElem?_eq_getElem lt
      · simp only [c, firstAdmitted_eq]
    · exact f y hy
theorem filterMap_some {l : List (ℕ × Option Chal)} (h : ∀ y ∈ l, y.2.isSome) : l.filterMap (·.2) = l.map (·.2.getD 0) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h y List.mem_cons_self)
    rw [List.filterMap_cons_some hc, List.map_cons, hc, ih fun z hz => h z (List.mem_cons_of_mem _ hz)]; rfl
theorem picks_all {V : Vault p} {l : Listing p} {s n : ℕ} {picks : List (ℕ × Option Chal)} (e : picks.map (·.1) = List.range' s n)
    (f : ∀ y ∈ picks, Picks key g V l toss y) (none' : picks.find? (·.2.isNone) = none) :
    (picks.filterMap (·.2)).length = n ∧ ∀ k < n, PickAt key g V l toss (s + k) ((picks.filterMap (·.2)).getD k 0) := by
  have all (y) (hy : y ∈ picks) : y.2.isSome := Option.isSome_iff_ne_none.2 (by simpa using List.find?_eq_none.1 none' y hy)
  have len : picks.length = n := by simpa using congrArg List.length e
  rw [filterMap_some all]
  refine ⟨by rw [List.length_map, len], fun k hk => ?_⟩
  have m := List.getElem_mem (l := picks) (n := k) (by omega)
  have i : picks[k].1 = s + k := by
    have := List.getElem_of_eq e (i := k) (by rw [List.length_map]; omega)
    simpa using this
  obtain ⟨x, y, h1, h2, h3⟩ := f _ m
  have sm := all _ m
  rw [i] at h1 h2
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map]
  cases r : firstRank (chalAt g.hash key l x y) with
  | none => rw [h3, r] at sm; cases sm
  | some j => exact ⟨x, y, j, h1, h2, r, by rw [h3, r]; rfl⟩

variable (k : Keeps) (k' : KeepsNet) (ts : TermSums) (ps : PaddedStep) (st : Steps) (di : Disputes) (re : Releases) (fine : X.Fine C C' ε)
include k k' di re fine in
/-- The part of a request after the test on the chains. -/
theorem runs_tail {plan : List ℕ} {m} {fit : Finset p.Party} {r} (s : Firm.Set C key g Z u) (h : Walking C C' key g Z toss D w u) (hh : w.height = sent w.view)
    (sm : ∀ j ∈ w.view.list.signers \ C, Stepped C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j (m j)) (bv : ∀ i, Released w.view i → bodyView w.view i = w.view)
    (sub : fit ⊆ w.view.list.signers) (c1 : fit = w.view.list.signers → Chained C C' g w u.2.2.1.desk)
    (c2 : Clear C' key g w u.2 → w.view.list.signers \ C ⊆ fit)
    (ih : ∀ (w' : X.Walk) u r u', Firm.Set C key g Z u → Walking C C' key g Z toss D w' u → Chained C C' g w' u.2.2.1.desk → w'.height = done w'.view →
      w'.view = w.view → w'.chals = w.chals → Runs' C C' Q key g Z (rounds' key.pub e toss plan D w').run u r u' →
      Beside Z w'.view.list u u' ∧ EndedOr C key g w'.view.list e r u'.2)
    (run : Runs' C C' Q key g Z (tail key.pub e toss plan D m w fit).run u r u') : Beside Z w.view.list u u' ∧ EndedOr C key g w.view.list e r u'.2 := by
  rcases path_run_ite.1 run with ⟨f, run⟩ | ⟨f, run⟩
  · have R := re p X C C' Q ε key g Z fine e toss D m (done w.view - sent w.view) w u
    have le := h.height
    rw [← hh] at run
    rw [← hh] at R
    rcases path_run_bind.1 run with ⟨x, h1, rfl⟩ | ⟨a, u₁, h1, h2⟩
    · exact R _ _ s h (c1 f) (by omega) sm bv h1
    · obtain ⟨b, o⟩ := R _ _ s h (c1 f) (by omega) sm bv h1
      cases a with
      | inl w' =>
        obtain ⟨e1, e2, e3, o1, o2⟩ := o
        have := ih w' u₁ r u' (s.runs' k k' fine h1).1 o1 o2 (by rw [e3, e1]) e1 e2 h2
        rw [e1] at this
        exact ⟨b.trans this.1, this.2⟩
      | inr x => obtain ⟨rfl, rfl⟩ := h2; exact ⟨b, o⟩
  · have R := di p X C C' Q ε key g Z fine w u
    rcases path_run_bind.1 run with ⟨x, h1, rfl⟩ | ⟨a, u₁, h1, h2⟩
    · exact R _ _ s h.toReady (runs_works.1 h1)
    · obtain ⟨b, o⟩ := R _ _ s h.toReady (runs_works.1 h1)
      have inC : w.view.list.signers \ fit ⊆ w.view.list.signers ∩ C := fun j hj => mem_inter.2 ⟨(mem_sdiff.1 hj).1, by
        by_contra n; exact (mem_sdiff.1 hj).2 (c2 o (mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, n⟩))⟩
      rcases path_run_bind.1 h2 with ⟨x, h3, rfl⟩ | ⟨_, u₂, h3, -⟩
      · obtain ⟨rfl, ⟨e1, ne⟩ | ⟨e1, -⟩⟩ := runs_raise (runs_works.1 h3)
        · cases e1; exact ⟨b, ne, by simpa only [Event.all, union_empty] using inC⟩
        · cases e1
      · obtain ⟨rfl, ⟨e1, -⟩ | ⟨-, e1⟩⟩ := runs_raise (runs_works.1 h3)
        · cases e1
        · simp only [Event.all, union_empty, sdiff_eq_empty_iff_subset] at e1
          exact (f (sub.antisymm e1)).elim

include k k' ts ps st di re fine in
theorem runs_rounds (plan : List ℕ) : ∀ (D : List Fp) (w : X.Walk) u r u', Firm.Set C key g Z u → Walking C C' key g Z toss D w u →
    Chained C C' g w u.2.2.1.desk → w.height = done w.view → w.chals.length + plan.sum = w.view.list.positions.length →
    (D.length :: plan).IsChain (fun a b => 0 < a + b) → (D.length :: plan).getLast? = some 0 →
    Runs' C C' Q key g Z (rounds' key.pub e toss plan D w).run u r u' → Beside Z w.view.list u u' ∧ EndedOr C key g w.view.list e r u'.2 := by
  induction plan with
  | nil =>
    intro D w u r u' s h c hh len _ last run
    obtain ⟨rfl, rfl⟩ := run
    have := h.numbers.2.1
    have z : D.length = 0 := by simpa using last
    exact ⟨.refl _ _, fun i hi => h.refused i (by rw [List.sum_nil] at len; omega), trivial⟩
  | cons n plan ih =>
    intro D w u r u' s h c hh len chain last run
    rw [rounds'_cons] at run
    rw [List.sum_cons] at len
    rcases path_run_bind.1 run with ⟨x, h1, rfl⟩ | ⟨picks, u₁, h1, run⟩
    · obtain ⟨_, -, e1⟩ := runs_does.1 (runs_works.1 h1); cases e1
    have s₁ := (s.runs' k k' fine h1).1
    obtain ⟨_, h1, e1⟩ := runs_does.1 (runs_works.1 h1); cases e1
    obtain ⟨q, e1, f⟩ := runs_picks (fun i hi => by have := List.mem_range'_1.1 hi; omega) (by rw [s.key]; exact Option.some_ne_none _) h1
    have h₁ := walking_quiet h q
    have n2 := h.numbers.2.1
    cases fd : picks.find? (·.2.isNone) with
    | some y =>
      rw [fd] at run
      have R := di p X C C' Q ε key g Z fine w u₁
      rcases path_run_bind.1 run with ⟨x, h2, rfl⟩ | ⟨_, u₂, h2, rfl, rfl⟩
      · have := R _ _ s₁ h₁.toReady (runs_works.1 h2); exact ⟨(q.beside _).trans this.1, this.2⟩
      · obtain ⟨b, o⟩ := R _ _ s₁ h₁.toReady (runs_works.1 h2)
        have tt := toss_true ts fine h₁ o
        have my := List.mem_of_find?_eq_some fd
        obtain ⟨x, y', a1, a2, a3⟩ := f y my
        have lo : w.chals.length ≤ y.1 := (List.mem_range'_1.1 (e1 ▸ List.mem_map_of_mem (f := fun y : ℕ × Option Chal => y.1) my)).1
        refine ⟨(q.beside _).trans b, Ending.Sound.kept (b.kept _) ⟨h₁.refused, by omega, x, a1, y', by rw [tt] at a2; exact a2, ?_⟩, trivial⟩
        have := List.find?_some fd
        rw [a3] at this
        simpa using this
    | none =>
      rw [fd] at run
      obtain ⟨hn, pk⟩ := picks_all e1 f fd
      have pos : 0 < D.length + n := (List.isChain_cons_cons.1 chain).1
      have S := st p X C C' Q ε key g Z fine w.view w.chals (picks.filterMap (·.2)) toss D u₁
      rw [hn] at S
      have S' a u₂ := S a u₂ s₁ h.form h₁.holding h₁.opened h.toss_eq n2 (by omega) pos pk
      rcases path_run_bind.1 run with ⟨x, h2, rfl⟩ | ⟨m, u₂, h2, run⟩
      · obtain ⟨a, h3, o⟩ := runs_roundWork (runs_works.1 h2)
        obtain ⟨b, -, -, ans⟩ := S' a _ h3
        rcases o (fun j hj e => by obtain ⟨_, e', -⟩ := ans j hj; cases e.symm.trans e') with ⟨_, e2, ev⟩ | ⟨_, e2, -⟩ <;> cases e2
        exact ⟨(q.beside _).trans b, ev⟩
      have s₂ := (s₁.runs' k k' fine h2).1
      obtain ⟨a, h3, o⟩ := runs_roundWork (runs_works.1 h2)
      obtain ⟨b, o1, o2, ans⟩ := S' a _ h3
      rcases o (fun j hj e => by obtain ⟨_, e', -⟩ := ans j hj; cases e.symm.trans e') with ⟨_, e2, -⟩ | ⟨_, e2, am⟩ <;> cases e2
      have sm (j) (hj : j ∈ w.view.list.signers \ C) : Stepped C C' key g u₂.2.2.1.desk u₂.2.2.2 (more w.view toss (D, n)) (w.chals ++ picks.filterMap (·.2)) j (m j) := by
        obtain ⟨m', e', sj⟩ := ans j hj
        cases e'.symm.trans (am j (mem_sdiff.1 hj).1); exact sj
      have h₂ := walking_after ps h₁ hh b hn (by omega) pk o1 o2 sm
      have bb := (q.beside _).trans b
      have c₂ := chained_beside bb c
      obtain ⟨j₀, -⟩ := card_pos.1 ((Nat.zero_le _).trans_lt (fine.outside h.form.card.ge).1)
      have bv := ((ps p X C C' key u₂.2.2.1.desk u₂.2.2.2 g j₀).2 w.view toss (D, n) w.chals [] h.toss_eq h.length).2.2.1
      have hs : (after w toss D n (picks.filterMap (·.2)) m).height = sent (more w.view toss (D, n)) := hh.trans (sent_more _ _ _).symm
      have rl : (reply w toss D n m).length = n := by simp only [reply, List.length_map, List.length_range']
      have IH (w' : X.Walk) (u r u') (a1 : Firm.Set C key g Z u) (a2 : Walking C C' key g Z toss (reply w toss D n m) w' u) (a3) (a4)
          (a5 : w'.view = (after w toss D n (picks.filterMap (·.2)) m).view) (a6 : w'.chals = (after w toss D n (picks.filterMap (·.2)) m).chals) :=
        ih (reply w toss D n m) w' u r u' a1 a2 a3 a4
          (by rw [a5, a6]; show (w.chals ++ _).length + _ = w.view.list.positions.length; rw [List.length_append, hn]; omega)
          (by rw [rl]; exact (List.isChain_cons_cons.1 chain).2) (by rw [rl]; exact (List.getLast?_cons_cons ..).symm.trans last)
      rcases path_run_ite.1 run with ⟨lt, run⟩ | ⟨lt, run⟩
      · rcases path_run_bind.1 run with ⟨x, h4, rfl⟩ | ⟨fit, u₃, h4, run'⟩
        · obtain ⟨_, -, e1⟩ := runs_does.1 (runs_works.1 h4); cases e1
        obtain ⟨_, h4, e1⟩ := runs_does.1 (runs_works.1 h4); cases e1
        obtain ⟨rfl, ft, good⟩ := runs_met h4
        have lt' : sent (more w.view toss (D, n)) < done (more w.view toss (D, n)) := lt
        have iv : (Fin.ofNat 16 (sent (more w.view toss (D, n)))).val = w.height := by
          have a1 := done_le (more w.view toss (D, n))
          have a2 : ((more w.view toss (D, n)).steps.map (·.2)).sum ≤ w.view.list.positions.length := h₂.within.1
          have a3 := h.within.2
          rw [ofNat_val (by omega), sent_more, hh]
        have := runs_tail k k' di re fine s₂ h₂ hs sm bv (fit := fit) (by rw [ft]; exact filter_subset _ _) (fun f j hj => ?_) (fun o j hj => ?_) IH run'
        · exact ⟨bb.trans this.1, this.2⟩
        · have mj : j ∈ fit := f ▸ (mem_sdiff.1 hj).1
          rw [ft] at mj
          have rel : Released (more w.view toss (D, n)) (Fin.ofNat 16 (sent (more w.view toss (D, n)))) := ⟨(iv.trans hs).ge, (iv.trans hs).trans_lt lt'⟩
          have e1 := (good j h₂.laid h₂.within rel).1 ((mem_filter.1 mj).2.trans ((sm j hj).chain lt'))
          have e2 := (Keyed.chain.inj e1).trans (chain_eq _ (more w.view toss (D, n)) (Fin.ofNat 16 (sent (more w.view toss (D, n)))) j)
          rw [iv] at e2
          exact (if_neg ((Nat.zero_le _).trans_lt lt').ne').mpr e2
        · rw [ft]
          refine mem_filter.2 ⟨(mem_sdiff.1 hj).1, Eq.trans ?_ ((sm j hj).chain lt').symm⟩
          have e2 := chain_true ts fine h hh c₂ h₂ o lt' j hj
          rw [← iv, ← chain_eq] at e2
          exact congrArg (fun c => g.tag _ _ j (.chain c)) e2
      · rcases path_run_bind.1 run with ⟨x, ⟨e1, -⟩, -⟩ | ⟨fit, u₃, ⟨e1, rfl⟩, run'⟩ <;> cases e1
        have := runs_tail k k' di re fine s₂ h₂ hs sm bv (fit := w.view.list.signers) Subset.rfl (fun _ => chained_still c₂ lt) (fun _ => sdiff_subset) IH run'
        exact ⟨bb.trans this.1, this.2⟩
end Rounds

theorem rounds_of (k : Keeps) (k' : KeepsNet) (ts : TermSums) (ps : PaddedStep) (st : Steps) (di : Disputes) (re : Releases) : Rounds :=
  fun _ _ _ _ _ _ _ _ _ fine _ _ plan => Rounds.runs_rounds k k' ts ps st di re fine plan

end RobustTables.Sound
