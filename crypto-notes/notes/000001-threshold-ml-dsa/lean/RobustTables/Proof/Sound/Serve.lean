import RobustTables.Proof.Sound.RoundsChain

/-! # Progress: one list -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
namespace Rounds
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z} {ε : ℝ}
  {e : Name → Vec 5 Fq} {l : Listing p}

/-- The record after List. -/
def first (l : Listing p) (m : p.Party → X.R.K × X.R.K) : X.Walk := { view := { list := l }, opens := fun j => (m j, 0) }
/-- The part of a list before it is closed. -/
def listed (k : Public) (e : Name → Vec 5 Fq) (l : Listing p) (plan : List ℕ) : X.Work' (Ending p) := do
  let m : p.Party → X.R.K × X.R.K ← works (round l.signers (.list l))
  if ∑ j ∈ l.signers, m j ∈ Set.range X.R.enc then rounds' k e (invFun X.R.enc (∑ j ∈ l.signers, m j)) (plan ++ [0]) [] (first l m)
  else do works (dispute (first l m)); pure .stalled
theorem below_list (h : ℕ) (x : X.R.K × X.R.K) : below (X := X) h (x, 0) = (x, 0) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
  exact ite_self _
theorem ready_first (ps : PaddedStep) (fine : X.Fine C C' ε) (s : Sane C key u.2) (f : Formed X l) (h : Holding C { list := l } [] u.2.2.1)
    {m : p.Party → X.R.K × X.R.K} (hm : ∀ j ∈ l.signers \ C, m j = paddedAt C C' key g u.2.2.1.desk u.2.2.2 0 [] j (.list l)) :
    Ready C C' key g (first l m) u.2 := by
  obtain ⟨j, hj⟩ := card_pos.1 ((Nat.zero_le _).trans_lt (fine.outside f.card.ge).2)
  have c := s.called j _ (s.seen j _ _ (h j hj).1).2.1
  refine ⟨f, c.1, c.2, h, le_rfl, fun j hj => ?_, .inl rfl⟩
  show (m j, (0 : (p.Party → X.R.K) × (Fin 16 → Fp) × (Fin 16 → p.Party → X.R.L) × (Fin 16 → p.Party → X.R.K))) =
    below 0 (padded C C' key g u.2.2.1.desk u.2.2.2 { list := l } [] j)
  rw [(ps p X C C' key _ _ g j).1 l, below_list, hm j hj]
theorem walking_first {m : p.Party → X.R.K × X.R.K} {toss : Toss} (R : Ready C C' key g (first l m) u.2) (fx : ∀ y ∈ .coin l.coin :: l.items, y ∈ u.1.fixed)
    (o : Opened C { list := l } [] u.2.2.1) (c : ∑ j ∈ l.signers, m j = X.R.enc toss) : Walking C C' key g Z toss [] (first l m) u where
  toReady := R
  fixed := fx
  opened := o
  toss_eq h := (h rfl).elim
  length := rfl
  picks _ h := (Nat.not_lt_zero _ h).elim
  low := le_rfl
  refused _ h := (Nat.not_lt_zero _ h).elim
  shut _ := below_list _ _
  coin := c
  numbers := ⟨rfl, rfl, fun _ => sum_const_zero⟩
  gates _ _ := rfl
  guards _ _ _ := rfl

set_option linter.constructorNameAsVariable false in
theorem runs_listed (k : Keeps) (k' : KeepsNet) (ts : TermSums) (ps : PaddedStep) (li : Lists) (di : Disputes) (ro : Rounds) (fine : X.Fine C C' ε)
    {plan : List ℕ} {r} (s : Firm.Set C key g Z u) (f : Formed X l)
    (free : ∀ j ∈ l.signers \ C, (∀ y ∈ .coin l.coin :: l.items, u.2.2.1.desk.book.mark j y = some .free) ∧
      (∀ x ∈ l.positions, u.2.2.1.desk.book.took j x.attempt = x.commit) ∧ u.2.2.1.answered j l.coin = none)
    (fx : ∀ y ∈ .coin l.coin :: l.items, y ∈ u.1.fixed) (sum : plan.sum = l.positions.length) (chain : (0 :: plan ++ [0]).IsChain fun a b => 0 < a + b)
    (run : Runs' C C' Q key g Z (listed key.pub e l plan).run u r u') : Beside Z l u u' ∧ EndedOr C key g l e r u'.2 := by
  have L a u₁ := li p X C C' Q ε key g Z fine l u a u₁ s f free
  rcases path_run_bind.1 run with ⟨x, h1, rfl⟩ | ⟨m, u₁, h1, run⟩
  · obtain ⟨a, h2, o⟩ := runs_roundWork (runs_works.1 h1)
    obtain ⟨b, -, -, ans⟩ := L a _ h2
    rcases o (fun j hj e => by cases e.symm.trans (ans j hj)) with ⟨_, e2, ev⟩ | ⟨_, e2, -⟩ <;> cases e2
    exact ⟨b, ev⟩
  have s₁ := (s.runs' k k' fine h1).1
  obtain ⟨a, h2, o⟩ := runs_roundWork (runs_works.1 h1)
  obtain ⟨b, o1, o2, ans⟩ := L a _ h2
  rcases o (fun j hj e => by cases e.symm.trans (ans j hj)) with ⟨_, e2, -⟩ | ⟨_, e2, am⟩ <;> cases e2
  have R := ready_first (g := g) (m := m) ps fine s₁.sane f o1 fun j hj => Option.some.inj ((am j (mem_sdiff.1 hj).1).symm.trans (ans j hj))
  by_cases c : ∑ j ∈ l.signers, m j ∈ Set.range X.R.enc
  · rw [if_pos c] at run
    have W := walking_first R (by rw [b.fixed]; exact fx) o2 (invFun_eq c).symm
    have := ro p X C C' Q ε key g Z fine e _ (plan ++ [0]) [] (first l m) u₁ r u' s₁ W (fun _ _ => if_pos rfl ▸ rfl) rfl
      (by show 0 + _ = l.positions.length; simp only [List.sum_append, List.sum_singleton]; omega) (by rw [List.length_nil, ← List.cons_append]; exact chain) (by
        show (0 :: (plan ++ [0])).getLast? = _; rw [← List.cons_append, List.getLast?_concat]) run
    exact ⟨b.trans this.1, this.2⟩
  · rw [if_neg c] at run
    have D := di p X C C' Q ε key g Z fine (first l m) u₁
    rcases path_run_bind.1 run with ⟨x, h3, rfl⟩ | ⟨_, u₂, h3, -⟩
    · have := D _ _ s₁ R (runs_works.1 h3); exact ⟨b.trans this.1, this.2⟩
    · have o := (D _ _ s₁ R (runs_works.1 h3)).2
      have T := (ts p X ε C' key u₁.2.2.1.desk u₁.2.2.2 g { list := l } [] fine.ok fine.card f.card R.within).1
      have E := (sums_eq (o := (first l m).opens) (fun j => below_list _ _) o).1
      exact (c ⟨_, T.symm.trans E⟩).elim
end Rounds

theorem serves_of (k : Keeps) (k' : KeepsNet) (ts : TermSums) (ps : PaddedStep) (li : Lists) (cl : Closes) (di : Disputes) (ro : Rounds) : Serves := by
  intro p X C C' Q ε key g Z fine e l plan u r u' s f free fx sum chain run
  obtain ⟨x, u₁, h1, run⟩ := path_bind.1 run
  obtain ⟨_, u₂, h2, rfl, rfl⟩ := path_bind.1 run
  obtain ⟨b, o⟩ := Rounds.runs_listed k k' ts ps li di ro fine s f free fx sum chain h1
  obtain ⟨b', fr⟩ := (cl p X C C' Q ε key g Z fine).2 l u₁ _ (runs_plain.1 h2)
  refine ⟨b.trans b', ?_⟩
  cases x with
  | error x => exact ⟨⟨o.1, o.2, fun _ h => nomatch h⟩, trivial⟩
  | ok x =>
    refine ⟨o.1.kept (b'.kept l), ?_⟩
    have o2 := o.2
    cases x <;> first | trivial | exact fun j hj => ⟨fun y hy => fr _ _ ((o2 j hj).1 y hy), fun y hy => fr _ _ ((o2 j hj).2 y hy)⟩

end RobustTables.Sound
