import RobustTables.Proof.PassesJoined.InsideCalls

/-! # Accounts and (D3) get one reply from the simulator and from the cheaters of the ideal run -/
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
open RobustTables.Knitting (tower_port tower_port_seq tower_port_map tower_sign tower_answer statedOf)
open RobustTables.Knitting.Pointing (check_seq)
open RobustTables.Blame.Peeping (told_calm holding_calm le_plus le_cost)
open MoulinCores (coupled_maps coupled_binds)
namespace Peeping
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {M : Set Item} {v : Name → Fin 256 → Short} {told : p.Party → Prop}
  {s t : X.State} {s₁ : Low J C} {ε : ℝ} {u : J.Board × Set Item × Prop} {O : J.Oath C} {L : Log J C} {b : Keys J.Y} {N : Note J C} {T : X.Asked} {n : Count} {D : Set Name}

section Calls
variable (calm : Calm s s₁.1.1.1) (eq : bare s₁.1.1.1 = bare t)
include calm eq
theorem twin_answer (l z σ) : Twin U w Q key g M v told s (.inr (.answer l z σ)) u O L b N s₁ T n t := by
  rw [Twin, right_deed U w Q key g (x := .answer l z σ) fun _ => nofun, in_deed (x := .answer l z σ) fun _ => nofun]
  refine Coupled.map ?_
  simp only [deed, lawWith_map]
  refine Coupled.map ?_
  unfold answering
  cases hk : O.fixed with
  | none => exact .pure ⟨rfl, still calm eq _⟩
  | some k =>
    simp only [Option.elim_some]
    split_ifs with c
    swap
    · exact .pure ⟨rfl, still calm eq _⟩
    rw [tower_port_seq _ _ _ _ _ (false_more U w Q key g N s₁ u.1 (z := .summary z) fun _ _ _ => nofun),
      tower_port_seq _ _ _ _ _ (port_more (z := .summary z) (fun _ _ _ => nofun) _), check_seq, check_seq]
    split_ifs with pass
    swap
    · exact .pure ⟨rfl, still calm eq _⟩
    rw [tower_port_seq _ _ _ _ _ (false_world U w Q key g _ s₁ u.1 z.sources z.runs k.1), tower_port_seq _ _ _ _ _ (port_world z.sources z.runs k.1),
      lawWith_map, lawWith_map, tower_answer, tower_answer, PMF.map_comp, PMF.map_comp]
    exact coupled_maps _ fun y _ => ⟨rfl, still calm eq _ (le_plus n le_rfl zero_le_one c.2.1.1.2.2)⟩
theorem twin_point (ok : J.Ok C) (i j l d ψ ψ' σ σ') : Twin U w Q key g M v told s (.inr (.point i j l d ψ ψ' σ σ')) u O L b N s₁ T n t := by
  rw [Twin, right_deed U w Q key g (x := .point ..) fun _ => nofun, in_deed (x := .point ..) fun _ => nofun]
  simp only [deed, lawWith_map, PMF.map_comp, pointing]
  rcases O.fixed with _ | f
  · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, still calm eq _⟩
  simp only [Option.elim_some]
  split_ifs with c
  swap
  · simp only [lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, still calm eq _⟩
  rw [tower_port_seq _ _ _ _ _ (false_more U w Q key g N s₁ u.1 (z := .sketch s(j, l) d) fun _ _ _ => nofun),
    tower_port_seq _ _ _ _ _ (port_more (z := .sketch s(j, l) d) (fun _ _ _ => nofun) _), check_seq, check_seq, check_seq, check_seq]
  split_ifs
  · rw [tower_port_map _ _ _ _ _ (false_world U w Q key g _ s₁ u.1 _ _ _), tower_port_map _ _ _ _ _ (port_world _ _ _), PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, still calm eq _ (le_plus n le_rfl zero_le_one ok.ledger.room.2.2.1)⟩
  · simp only [lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, still calm eq _⟩
theorem twin_sign (kept : Sworn.Kept C U.1 key (low g) s₁.1.1.1) {j l d mine ψ} (fit : Fitting (J := J) (C := C) M D s u.1.front told (.inr (.sign j l d mine ψ))) :
    Twin U w Q key g M v told s (.inr (.sign j l d mine ψ)) u O L b N s₁ T n t := by
  rw [Twin, right_deed U w Q key g (x := .sign ..) fun _ => nofun, in_deed (x := .sign ..) fun _ => nofun]
  simp only [deed, lawWith_map, PMF.map_comp, signing]
  by_cases hj : j ∈ C
  · simp only [if_pos hj, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, still calm eq _⟩
  obtain ⟨S, e⟩ := Knitting.fixed_sign U Q key (low g) s₁.1.1.1 j d.view.list.coin l
  let s₂ : Low J C := ((((s₁.1.1.1.1, { s₁.1.1.1.2.1 with signed := S }, s₁.1.1.1.2.2), s₁.1.1.2), s₁.1.2), s₁.2)
  have e' : lawWith (inner U w Q key g) ((falsePorts u.1).holds j d.view.list.coin l) (N, s₁, ()) = .pure (Holding s₁.1.1.1 j d.view.list.coin l, N, s₂, ()) :=
    (inner_play U w Q key g N s₁ _).trans (by rw [below_plain U w Q key _ s₁ rfl e, PMF.pure_map])
  have same : (Sworn.Told s₁.1.1.1 j (.inr (.row d mine ψ)) ∧ Holding s₁.1.1.1 j d.view.list.coin l) ↔ (told j ∧ told j) := by
    rw [told_calm calm, holding_calm calm, and_self]; exact (fit hj).symm
  simp only [if_neg hj]
  rw [tower_port_seq _ _ _ _ _ (false_told U w Q key g N kept hj u.1 _), tower_port_seq _ _ _ _ _ e',
    tower_port_seq (v := told j) (t' := ((s₁.1.1.2.1, s₁.1.2), T, n, t)) _ _ _ _ _ rfl, tower_port_seq (v := told j) (t' := ((s₁.1.1.2.1, s₁.1.2), T, n, t)) _ _ _ _ _ rfl]
  by_cases c : told j ∧ told j
  swap
  · simp only [if_neg c, if_neg (same.not.2 c), lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, still (s₁ := s₂) calm eq _⟩
  rw [if_pos c, if_pos (same.2 c), tower_port_seq _ _ _ _ _ (false_more U w Q key g N s₂ u.1 (z := .sketch s(j, l) d) fun _ _ _ => nofun),
    tower_port_seq _ _ _ _ _ (port_more (z := .sketch s(j, l) d) (fun _ _ _ => nofun) _), tower_sign, tower_sign, PMF.map_comp, PMF.map_comp]
  exact coupled_maps _ fun σ _ => ⟨rfl, still (s₁ := s₂) calm eq _⟩
omit eq in
theorem port_stated (fine : X.Fine C U.1 ε) (ok : J.Ok C) (kept : Sworn.Kept C U.1 key (low g) s₁.1.1.1) (names : u.1.front.names = s₁.1.1.1.1.names)
    (named : ∀ y, u.1.front.names (some y) ≠ none → y ∈ M) {j c} (hj : j ∉ C) (fit : Fitting (J := J) (C := C) M D s u.1.front told (.inr (.prove j c))) (R F) :
    ∃ T' k, k ≤ 1 ∧ lawWith (onAsk U w Q key g M F v) (stated (ports (extras g) told u.1) u.1 j c) (R, T, n, t) =
      .pure (statedOf (low g) s₁.1 u.1.records j c, R, T', n + (0, k, 0), t) := by
  rcases c with c | c
  · have same : Sworn.Told s₁.1.1.1 j c ↔ told j := (told_calm calm j c).trans (fit hj).symm
    have e : lawWith (onAsk U w Q key g M F v) ((ports (extras g) told u.1).told j c) (R, T, n, t) = .pure (told j, R, T, n, t) := rfl
    rw [stated, lawWith_seq, e, PMF.pure_bind, statedOf]
    by_cases a : told j
    · obtain ⟨T', k, hk, st⟩ := port_statement (U := U) (w := w) (Q := Q) (key := key) (g := g) (M := M) (T := T) (n := n) (t := t) (F := F) (v := v) (told := told) (R := R)
        (B := u.1) (j := j) (c := c) fun y hy => named y (names ▸ (Staying.named_of_told fine ok kept (same.2 a)).1.2 y hy)
      refine ⟨T', k, hk, ?_⟩
      have w' : (fun r => Groups.lone (wider (Sworn.statementOf J.Y (low g) u.1.front j c) r)) = fun r => Groups.lone (wider (Sworn.statementOf J.Y (low g) s₁.1.1.1.1 j c) r) :=
        claimOf_congr (J := J) (low g) names j (.inl c)
      rw [if_pos a, if_pos (same.2 a), lawWith_map, st, PMF.pure_map, w']
    · rw [if_neg a, if_neg (same.not.2 a)]
      exact ⟨T, 0, zero_le_one, congrArg (fun m => PMF.pure (_, R, T, m, t)) (add_zero n).symm⟩
  · exact ⟨T, 0, zero_le_one, congrArg (fun m => PMF.pure (_, R, T, m, t)) (add_zero n).symm⟩
theorem twin_prove (fine : X.Fine C U.1 ε) (ok : J.Ok C) (kept : Sworn.Kept C U.1 key (low g) s₁.1.1.1) (names : u.1.front.names = s₁.1.1.1.1.names)
    (named : ∀ y, u.1.front.names (some y) ≠ none → y ∈ M) {j c} (fit : Fitting (J := J) (C := C) M D s u.1.front told (.inr (.prove j c))) :
    Twin U w Q key g M v told s (.inr (.prove j c)) u O L b N s₁ T n t := by
  obtain ⟨fix, done⟩ := O
  rw [Twin, right_deed U w Q key g (x := .prove j c) fun _ => nofun, in_deed (x := .prove j c) fun _ => nofun]
  refine Coupled.map ?_
  simp only [deed, proving]
  cases fix with
  | none => exact .pure ⟨rfl, still calm eq _⟩
  | some k =>
  cases old : done j c with
  | some r => exact .pure ⟨rfl, still calm eq _⟩
  | none =>
  simp only [Option.elim_some, Option.elim_none]
  by_cases no : j ∈ C ∨ u.1.known = none
  · simp only [if_pos no]; exact .pure ⟨rfl, still calm eq _⟩
  simp only [if_neg no]
  have hj := (not_or.1 no).1
  obtain ⟨T', i, hi, st⟩ := port_stated (w := w) (Q := Q) (v := v) (T := T) (n := n) (t := t) calm fine ok kept names named hj fit (s₁.1.1.2.1, s₁.1.2) u.1.front
  have most := ok.ledger.room.2.2.1
  rw [tower_port_seq _ _ _ _ _ (false_stated U w Q key g N kept hj names c), tower_port_seq _ _ _ _ _ st]
  cases (statedOf (low g) s₁.1 u.1.records j c).filter fun S => decide (Allowed C S) with
  | none => exact .pure ⟨rfl, still calm eq _ (le_plus n le_rfl hi (Nat.zero_le _))⟩
  | some S =>
  have le : n + (0, i, 0) + (0, 0, (sourcesOf c).1.disputes.length) ≤ n + cost (J := J) (C := C) (.inr (.prove j c)) := by
    rw [add_assoc]
    refine le_plus n le_rfl (by simpa using hi) (le_trans ?_ most)
    rcases c with ((_ | _) | _ | _) | _ <;> simp [Joint.sourcesOf, Ledger.sourcesOf]
  simp only [Option.elim_some]
  rw [tower_port_seq _ _ _ _ _ (false_world U w Q key g N s₁ u.1 _ _ _), tower_port_seq _ _ _ _ _ (false_more U w Q key g N s₁ u.1 (z := .name j c) fun _ _ _ => nofun),
    tower_port_seq _ _ _ _ _ (port_world _ _ _), tower_port_seq _ _ _ _ _ (port_more (z := .name j c) (fun _ _ _ => nofun) _),
    lawWith_seq, lawWith_seq, false_prove, port_prove, PMF.bind_map, PMF.bind_map]
  refine coupled_binds _ fun y _ => ?_
  cases y with
  | none => exact .pure ⟨rfl, still calm eq _ le⟩
  | some y =>
    simp only [comp_apply, Option.elim_some, LawfulMonad.bind_assoc]
    rw [tower_port_seq _ _ _ _ _ (false_more U w Q key g _ s₁ u.1 (z := .summary _) fun _ _ _ => nofun),
      tower_port_seq _ _ _ _ _ (port_more (z := .summary _) (fun _ _ _ => nofun) _),
      lawWith_seq, lawWith_seq, lawWith_map, lawWith_map, tower_sign, tower_sign]
    simp only [PMF.map_comp, PMF.bind_map]
    exact coupled_binds _ fun σ _ => .pure ⟨rfl, still calm eq _ le⟩
end Calls
theorem twin (fine : X.Fine C U.1 ε) (ok : J.Ok C) (kept : Sworn.Kept C U.1 key (low g) s₁.1.1.1) (names : u.1.front.names = s₁.1.1.1.1.names)
    (named : ∀ y, u.1.front.names (some y) ≠ none → y ∈ M) (calm : Calm s s₁.1.1.1) (eq : bare s₁.1.1.1 = bare t) {x} (fit : Fitting (J := J) (C := C) M D s u.1.front told x) :
    Twin U w Q key g M (opened s₁.1.1.1) told s x u O L b N s₁ T n t := by
  rcases x with z | x
  · exact twin_hash calm eq z
  cases x with
  | move y =>
    rcases y with y | y
    · exact twin_move calm eq ok fit
    · have front : s₁.1.1.1.1 = s.1 := let ⟨_, h⟩ := calm; congrArg (·.1) h
      have a : Able s₁.1.1.1.1 y ∧ ∀ j n E, y ≠ .list j n E := by
        rw [front]
        cases y <;> first | exact ⟨fit, nofun⟩ | exact fit.elim
      refine (twin_turn names a.1 (T, n, t)).mono (fun r r' ⟨e, h, i, f, k⟩ => ⟨e, h, ?_, ?_, ?_, f⟩) le_rfl le_rfl
      · rw [k a.2, i]; exact eq
      · rw [i]; exact le_cost ..
      · rw [k a.2]; exact calm
  | ask z => exact twin_ask calm eq z
  | prove => exact twin_prove calm eq fine ok kept names named fit
  | answer => exact twin_answer calm eq _ _ _
  | sign => exact twin_sign calm eq kept fit
  | point => exact twin_point calm eq ok _ _ _ _ _ _ _ _
  | _ => exact twin_small calm eq (by simp)
end Peeping

end RobustTables.Passes.Onward
