import RobustTables.Witness.Names.RoundsWalk

/-! # One list beside cheaters that follow the steps, up to the bodies -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Sound Sound.Rounds
open MoulinCores (Chal)
namespace Walks
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {t : Twist X} {u u' : Here C key t} {ε : ℝ}
  {toss : Toss} {e : Name → Vec 5 Fq} {l : Listing p} {P : Except (Event p) (Ending p) → X.State → X.State → Prop}

variable (t P) in
/-- All positions were refused beside true terms, or the opening of bodies has ended the list with `P`, from a state with the opened pairs `O`. -/
def Result (O : Set (Sym2 p.Party)) (r : Except (Event p) (Ending p)) (s' : X.State) : Prop :=
  (r = .ok .refused ∧ t.seed = 0) ∨ ∃ s : X.State, s.2.1.opened = O ∧ P r s s'
variable (fine : X.Fine C C' ε) (zero : StaysZero) (held : StaysHeld)
include fine
include held in
/-- A round or a notice opens no pair. -/
theorem opened_order {x : X.Order} {r} (hx : ∀ j l d ψ ψ', x ≠ .pair j l d ψ ψ') (h : Runs C C' Q key g _ (order x) u r u') : u'.2.2.1.opened = u.2.2.1.opened :=
  (held p X C C' Q ε key g t fine _ u r u' (runs_order.1 h).1).2.2 fun j l d ψ ψ' e => hx j l d ψ ψ' (Sum.inr.inj (Sum.inl.inj e))

/-- The part of a request after all chains have met their tags. -/
theorem runs_tail (op : Opening C C' key g t Q l e P) {plan : List ℕ} {D m r} {w : X.Walk} (hl : w.view.list = l) (s : Firm.Set C key g _ u)
    (h : Walking C C' key g _ toss D w u) (st : Straight C C' key g t w u) (hh : w.height = sent w.view)
    (sm : ∀ j ∈ l.signers \ C, Stepped C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j (m j))
    (sc : ∀ j ∈ l.signers ∩ C, ∃ m', m j = twisted t l.signers j m' ∧ Stepped C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j m')
    (bv : ∀ i, Released w.view i → bodyView w.view i = w.view)
    (ih : ∀ (w' : X.Walk) (u : Here C key t) r u', Firm.Set C key g _ u → Walking C C' key g _ toss D w' u → Straight C C' key g t w' u → w'.height = done w'.view →
      w'.view = w.view → w'.chals = w.chals → Runs' C C' Q key g _ (rounds' key.pub e toss plan D w').run u r u' → Result t P u.2.2.1.opened r u'.2)
    (run : Runs' C C' Q key g _ (tail key.pub e toss plan D m w w.view.list.signers).run u r u') : Result t P u.2.2.1.opened r u'.2 := by
  rw [tail, if_pos rfl, ← hh] at run
  have le := h.height
  have R := releases p X C C' Q ε key g _ fine e toss D m (done w.view - w.height) w u
  have O := op toss D m (done w.view - w.height) w u
  rcases path_run_bind.1 run with ⟨x, h1, rfl⟩ | ⟨a, u₁, h1, h2⟩
  · exact .inr ⟨u.2, rfl, O _ _ hl s h st (by omega) sm sc bv h1⟩
  have o := O _ _ hl s h st (by omega) sm sc bv h1
  cases a with
  | inl w' =>
    obtain ⟨-, e1, e2, e3, o1, -⟩ := R _ _ s h (chained_less st.chained) (by omega) (hl ▸ sm) bv h1
    exact o.2 ▸ ih w' u₁ r u' (s.runs' keeps keepsNet fine h1).1 o1 o.1 (by rw [e3, e1]) e1 e2 h2
  | inr x => obtain ⟨rfl, rfl⟩ := h2; exact .inr ⟨u.2, rfl, o⟩

include zero held in
/-- The requests after List. -/
theorem runs_rounds (stepped : SaysStep) (op : Opening C C' key g t Q l e P) (pick : ∀ x y, firstRank (chalAt g.hash key l x y) ≠ none) (plan : List ℕ) :
    ∀ (D : List Fp) (w : X.Walk) (u : Here C key t) r u', w.view.list = l → Firm.Set C key g _ u → Walking C C' key g _ toss D w u → Straight C C' key g t w u →
    w.height = done w.view → w.chals.length + plan.sum = w.view.list.positions.length → (D.length :: plan).IsChain (fun a b => 0 < a + b) →
    (D.length :: plan).getLast? = some 0 → Runs' C C' Q key g _ (rounds' key.pub e toss plan D w).run u r u' → Result t P u.2.2.1.opened r u'.2 := by
  induction plan with
  | nil =>
    intro D w u r u' _ s h st hh len _ last run
    obtain ⟨rfl, rfl⟩ := run
    have := h.numbers.2.1
    have z : D.length = 0 := by simpa using last
    have := List.length_pos_iff.2 h.form.some
    exact .inl ⟨rfl, st.seed.resolve_right (by rw [List.sum_nil] at len; omega)⟩
  | cons n plan ih =>
    intro D w u r u' hl s h st hh len chain last run
    subst hl
    rw [rounds'_cons] at run
    rw [List.sum_cons] at len
    rcases path_run_bind.1 run with ⟨x, h1, rfl⟩ | ⟨picks, u₁, h1, run⟩
    · obtain ⟨_, -, e1⟩ := runs_does.1 (runs_works.1 h1); cases e1
    have s₁ := (s.runs' keeps keepsNet fine h1).1
    have z₁ := zero p X C C' Q ε key g t fine _ _ u _ u₁ h1 st.zero
    obtain ⟨_, h1, e1⟩ := runs_does.1 (runs_works.1 h1); cases e1
    obtain ⟨q, e1, f⟩ := runs_picks (fun i hi => by have := List.mem_range'_1.1 hi; omega) (by rw [s.key]; exact Option.some_ne_none _) h1
    have net := picks_net h1
    have h₁ := walking_quiet h q
    have n2 := h.numbers.2.1
    have fd : picks.find? (·.2.isNone) = none := List.find?_eq_none.2 fun y hy => by
      obtain ⟨x, y', -, -, a3⟩ := f y hy
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (pick x y')
      simp [a3, hk]
    rw [fd] at run
    obtain ⟨hn, pk⟩ := picks_all e1 f fd
    generalize picks.filterMap (fun y : ℕ × Option Chal => y.2) = new at run hn pk
    have pos : 0 < D.length + n := (List.isChain_cons_cons.1 chain).1
    have S := steps p X C C' Q ε key g _ fine w.view w.chals new toss D u₁
    have Y (u₂ a) := stepped p X C C' Q ε key g t fine u₁ u₂ w.view.list.signers w.view w.chals new toss D a
    rw [hn] at S Y
    have round {x u₂} (h2 : Runs' C C' Q key g _ (works (Firm.round w.view.list.signers (.step w.view.list.coin toss D n))).run u₁ x u₂) :
        ∃ m, x = .ok m ∧ Beside _ w.view.list u₁ u₂ ∧ Holding C (more w.view toss (D, n)) (w.chals ++ new) u₂.2.2.1 ∧
          Opened C (more w.view toss (D, n)) (w.chals ++ new) u₂.2.2.1 ∧ u₂.2.2.1.opened = u₁.2.2.1.opened ∧
          Recalls C g (more w.view toss (D, n)) (w.chals ++ new) u₂.1.own ∧
          (∀ j ∈ w.view.list.signers \ C, Stepped C C' key g u₂.2.2.1.desk u₂.2.2.2 (more w.view toss (D, n)) (w.chals ++ new) j (m j)) ∧
          ∀ j ∈ w.view.list.signers ∩ C, ∃ m', m j = twisted t w.view.list.signers j m' ∧
            Stepped C C' key g u₂.2.2.1.desk u₂.2.2.2 (more w.view toss (D, n)) (w.chals ++ new) j m' := by
      obtain ⟨a, h3, o⟩ := round_all (runs_works.1 h2)
      obtain ⟨b, o1, o2, ans⟩ := S a u₂ s₁ h.form h₁.holding h₁.opened h.toss_eq n2 (by omega) pos pk h3
      obtain ⟨rc, cheats⟩ := Y u₂ a s₁ (zero p X C C' Q ε key g t fine _ _ u₁ _ u₂ h2 z₁) h₁.fixed (net ▸ st.recalls) h.toss_eq (by have := h.form.short; omega) pk h3
      obtain ⟨m, rfl, am⟩ := o fun j hj => by
        by_cases c : j ∈ C
        · obtain ⟨_, e', -⟩ := cheats j c; exact e'.trans_ne nofun
        · obtain ⟨_, e', -⟩ := ans j (mem_sdiff.2 ⟨hj, c⟩); exact e'.trans_ne nofun
      refine ⟨m, rfl, b, o1, o2, opened_order fine held (by simp) h3, rc, fun j hj => ?_, fun j hj => ?_⟩
      · obtain ⟨m', e', sj⟩ := ans j hj
        cases e'.symm.trans (am j (mem_sdiff.1 hj).1); exact sj
      · obtain ⟨m', e', sj⟩ := cheats j (mem_inter.1 hj).2
        exact ⟨m', Option.some.inj ((am j (mem_inter.1 hj).1).symm.trans e'), sj⟩
    rcases path_run_bind.1 run with ⟨x, h2, rfl⟩ | ⟨m, u₂, h2, run⟩
    · obtain ⟨_, e', -⟩ := round h2; cases e'
    have s₂ := (s₁.runs' keeps keepsNet fine h2).1
    have z₂ := zero p X C C' Q ε key g t fine _ _ u₁ _ u₂ h2 z₁
    obtain ⟨_, e', b, o1, o2, op₂, rc, sm, sc⟩ := round h2
    cases e'
    have h₂ := walking_after paddedStep h₁ hh b hn (by omega) pk o1 o2 sm
    have bb := (q.beside _).trans b
    have c₂ := chained_beside bb st.chained
    have same : u₂.2.2.1.opened = u.2.2.1.opened := op₂.trans (by rw [q.held])
    have opens (j) (hj : j ∈ w.view.list.signers ∩ C) : (after w toss D n new m).opens j =
        below (after w toss D n new m).height (padded C C' key g u₂.2.2.1.desk u₂.2.2.2 (after w toss D n new m).view
          (after w toss D n new m).chals j) := by
      obtain ⟨m', e', sj⟩ := sc j hj
      exact opens_after h hh bb (st.opens j hj) (by rw [e']; exact ⟨rfl, rfl, rfl⟩) sj
    have st₂ (c : Chained ∅ C' g (after w toss D n new m) u₂.2.2.1.desk) : Straight C C' key g t (after w toss D n new m) u₂ :=
      straight_after z₂ opens c rc st.seed
    obtain ⟨j₀, -⟩ := card_pos.1 ((Nat.zero_le _).trans_lt (fine.outside h.form.card.ge).1)
    have bv := ((paddedStep p X C C' key u₂.2.2.1.desk u₂.2.2.2 g j₀).2 w.view toss (D, n) w.chals [] h.toss_eq h.length).2.2.1
    have hs : (after w toss D n new m).height = sent (more w.view toss (D, n)) := hh.trans (sent_more _ _ _).symm
    have rl : (reply w toss D n m).length = n := by simp only [reply, List.length_map, List.length_range']
    have IH (w' : X.Walk) (u : Here C key t) (r u') (a1 : Firm.Set C key g _ u) (a2 : Walking C C' key g _ toss (reply w toss D n m) w' u) (a3) (a4)
        (a5 : w'.view = (after w toss D n new m).view) (a6 : w'.chals = (after w toss D n new m).chals) :=
      ih (reply w toss D n m) w' u r u' (by rw [a5]; exact after_list) a1 a2 a3 a4
        (by rw [a5, a6]; show (w.chals ++ _).length + _ = w.view.list.positions.length; rw [List.length_append, hn]; omega)
        (by rw [rl]; exact (List.isChain_cons_cons.1 chain).2) (by rw [rl]; exact (List.getLast?_cons_cons ..).symm.trans last)
    rw [← same]
    rcases path_run_ite.1 run with ⟨lt, run⟩ | ⟨lt, run⟩
    · rcases path_run_bind.1 run with ⟨x, h4, rfl⟩ | ⟨fit, u₃, h4, run'⟩
      · obtain ⟨_, -, e1⟩ := runs_does.1 (runs_works.1 h4); cases e1
      obtain ⟨_, h4, e1⟩ := runs_does.1 (runs_works.1 h4); cases e1
      obtain ⟨rfl, ft, -⟩ := runs_met h4
      have lt' : sent (more w.view toss (D, n)) < done (more w.view toss (D, n)) := lt
      have iv : (Fin.ofNat 16 (sent (more w.view toss (D, n)))).val = w.height := by
        have a1 := done_le (more w.view toss (D, n))
        have a2 : ((more w.view toss (D, n)).steps.map (·.2)).sum ≤ w.view.list.positions.length := h₂.within.1
        have a3 := h.within.2
        rw [ofNat_val (by omega), sent_more, hh]
      have ch := chain_all fine h hh c₂ h₂ (clear_of fun j hj => by
        by_cases c : j ∈ C
        exacts [opens j (mem_inter.2 ⟨by rwa [after_list] at hj, c⟩), h₂.opens j (mem_sdiff.2 ⟨hj, c⟩)]) lt'
      have all : fit = (after w toss D n new m).view.list.signers := by
        rw [ft]
        refine filter_true_of_mem fun j hj => ?_
        have e2 := ch j hj
        rw [← iv, ← chain_eq] at e2
        refine (congrArg (fun c => g.tag _ _ j (.chain c)) e2).trans ?_
        by_cases c : j ∈ C
        · obtain ⟨m', e', sj⟩ := sc j (mem_inter.2 ⟨hj, c⟩)
          rw [e']; exact (sj.chain lt').symm
        · exact ((sm j (mem_sdiff.2 ⟨hj, c⟩)).chain lt').symm
      rw [all] at run'
      exact runs_tail (w := after w toss D n new m) fine op after_list s₂ h₂ 
        (st₂ fun j hj => (if_neg ((Nat.zero_le _).trans_lt lt').ne').mpr (ch j (by rwa [sdiff_empty, after_list] at hj))) hs sm sc bv IH run'
    · rcases path_run_bind.1 run with ⟨x, ⟨e1, -⟩, -⟩ | ⟨fit, u₃, ⟨e1, rfl⟩, run'⟩ <;> cases e1
      exact runs_tail (w := after w toss D n new m) fine op after_list s₂ h₂
        (st₂ (chained_still c₂ lt)) hs sm sc bv IH run'

set_option linter.constructorNameAsVariable false in
include zero held in
/-- **One list.** It ends as the opening of bodies says, and is then closed. -/
theorem runs_serve (list : SaysList) (stepped : SaysStep) (op : Opening C C' key g t Q l e P) {plan r} (a : Listed C key g t l plan u)
    (run : Runs' C C' Q key g _ (serve' key.pub e l plan) u r u') : ∃ x u₁, r = (match x with | .ok y => y | .error y => .event y none) ∧
      Result t P u.2.2.1.opened x u₁.2 ∧ Runs C C' Q key g _ (order (.notice l.signers (.close l.coin))) u₁ () u' := by
  obtain ⟨x, u₂, h1, run⟩ := path_bind.1 run
  obtain ⟨_, _, h2, rfl, rfl⟩ := path_bind.1 run
  refine ⟨x, u₂, rfl, ?_, runs_plain.1 h2⟩
  replace h1 : Runs' C C' Q key g _ (listed key.pub e l plan).run u x u₂ := h1
  have round {x u₁} (h : Runs' C C' Q key g _ (works (Firm.round l.signers (.list l))).run u x u₁) : ∃ m, x = .ok m ∧ Beside _ l u u₁ ∧
      Holding C { list := l } [] u₁.2.2.1 ∧ Opened C { list := l } [] u₁.2.2.1 ∧ u₁.2.2.1.opened = u.2.2.1.opened ∧ Recalls C g { list := l } [] u₁.1.own ∧
      ∀ j ∈ l.signers, m j = paddedAt C C' key g u₁.2.2.1.desk u₁.2.2.2 0 [] j (.list l) := by
    obtain ⟨y, h3, o⟩ := round_all (runs_works.1 h)
    obtain ⟨b, o1, o2, ans⟩ := lists p X C C' Q ε key g _ fine l u y u₁ a.set a.form a.free h3
    obtain ⟨rc, cheats⟩ := list p X C C' Q ε key g t fine u u₁ l.signers l y a.set (zero p X C C' Q ε key g t fine _ _ u _ u₁ h a.zero) h3
    have all (j) (hj : j ∈ l.signers) : y j = some (paddedAt C C' key g u₁.2.2.1.desk u₁.2.2.2 0 [] j (.list l)) := by
      by_cases c : j ∈ C
      exacts [cheats j c, ans j (mem_sdiff.2 ⟨hj, c⟩)]
    obtain ⟨m, rfl, am⟩ := o fun j hj => (all j hj).trans_ne nofun
    exact ⟨m, rfl, b, o1, o2, opened_order fine held (by simp) h3, rc, fun j hj => Option.some.inj ((am j hj).symm.trans (all j hj))⟩
  rcases path_run_bind.1 h1 with ⟨x, h, rfl⟩ | ⟨m, u₁, h, run⟩
  · obtain ⟨_, e', -⟩ := round h; cases e'
  have s₁ := (a.set.runs' keeps keepsNet fine h).1
  have z₁ := zero p X C C' Q ε key g t fine _ _ u _ u₁ h a.zero
  obtain ⟨_, e', b, o1, o2, same, rc, hm⟩ := round h
  cases e'
  have R := ready_first (g := g) (m := m) paddedStep fine s₁.sane a.form o1 fun j hj => hm j (mem_sdiff.1 hj).1
  have opens (j) (hj : j ∈ l.signers) : (first l m).opens j = below 0 (padded C C' key g u₁.2.2.1.desk u₁.2.2.2 { list := l } [] j) := by
    show (m j, (0 : (p.Party → X.R.K) × (Fin 16 → Fp) × (Fin 16 → p.Party → X.R.L) × (Fin 16 → p.Party → X.R.K))) = _
    rw [(paddedStep p X C C' key _ _ g j).1 l, below_list, hm j hj]
  have c : ∑ j ∈ l.signers, m j ∈ Set.range X.R.enc :=
    ⟨_, (termSums p X ε C' key u₁.2.2.1.desk u₁.2.2.2 g { list := l } [] fine.ok fine.card a.form.card R.within).1.symm.trans
      (sums_eq (o := (first l m).opens) (fun j => below_list _ _) (clear_of (w := first l m) opens)).1⟩
  rw [if_pos c] at run
  have W := walking_first R (by rw [b.fixed]; exact a.fixed) o2 (invFun_eq c).symm
  rw [← same]
  exact runs_rounds fine zero held stepped op a.pick (plan ++ [0]) [] (first l m) u₁ x u₂ rfl s₁ W
    ⟨z₁, fun j hj => opens j (mem_inter.1 hj).1, fun _ _ => if_pos rfl ▸ rfl, rc, .inr rfl⟩ rfl
    (by show 0 + _ = l.positions.length; simp only [List.sum_append, List.sum_singleton]; have := a.sum; omega)
    (by rw [List.length_nil, ← List.cons_append]; exact a.chain) (by show (0 :: (plan ++ [0])).getLast? = _; rw [← List.cons_append, List.getLast?_concat]) run

omit fine in
/-- How a list has ended beside true terms stays true while the vault keeps the items of the list. -/
theorem endsTrue_kept {H : Bytes → Out} {V V' : Vault p} (k : Kept l V V') {x : Ending p} (h : EndsTrue C key t H l e V x) : EndsTrue C key t H l e V' x := by
  have same {i x y r} (a : Picked H key V l i x y r) : shifted C key t H V' l e x y r = shifted C key t H V l e x y r := by
    simp only [shifted, (k.2.1 x (List.mem_of_getElem? a.1)).1]
  rcases x with _ | _ | _ | _ | _ | ⟨_, _ | _⟩
  · obtain ⟨x, y, r, a, b⟩ := h; exact ⟨x, y, r, k.picked a, (same a).symm ▸ b⟩
  iterate 4 trivial
  · exact h
  · obtain ⟨x, y, r, a, b⟩ := h; exact ⟨x, y, r, k.picked a, (same a).symm ▸ b⟩
end Walks
open Walks

/-- Beside true terms no dispute ends a list, and the verifier has tested the points as they were sent. -/
theorem listTrue_of (op : OpensTrue) (zero : StaysZero) (held : StaysHeld) (list : SaysList) (stepped : SaysStep) : ListTrue := by
  intro p X C C' Q ε key g t fine ht l e plan u r u' a run
  obtain ⟨x, u₁, rfl, res, h⟩ := runs_serve fine zero held list stepped (op p X C C' Q ε key g t fine ht l e) a run
  rcases res with ⟨rfl, -⟩ | ⟨_, -, x, rfl, en⟩
  · trivial
  · exact endsTrue_kept (((closes p X C C' Q ε key g _ fine).2 l u₁ u' h).1.kept l) en
/-- Beside a false term toward the seeds a list ends with an event in a dispute. -/
theorem listFalse_of (op : OpensFalse) (zero : StaysZero) (held : StaysHeld) (list : SaysList) (stepped : SaysStep) : ListFalse := by
  intro p X C C' Q ε key g t fine ht j l e plan u r u' hC hj a run
  obtain ⟨x, u₁, rfl, res, h⟩ := runs_serve fine zero held list stepped (op p X C C' Q ε key g t fine ht j l e hC hj) a run
  rcases res with ⟨-, z⟩ | ⟨s, same, ⟨x, rfl⟩, e₁, e₂, e₃⟩
  · exact (ht z).elim
  have o := opened_order fine held (by simp) h
  exact ⟨⟨x, rfl⟩, fun i hi => (held p X C C' Q ε key g t fine _ u₁ _ u' (runs_order.1 h).1).2.1 i _ (e₁ i hi), fun z => (o.trans (e₂ z)).trans same,
    fun z => o ▸ e₃ z⟩

end RobustTables.Witness.Names
