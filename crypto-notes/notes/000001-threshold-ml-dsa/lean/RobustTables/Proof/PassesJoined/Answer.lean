import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Blame.AnswerLine

/-! # Step 4 of an account in the simulated run -/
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
open RobustTables.Knitting (tower_port_seq tower_check tower_answer subset_noted)
open RobustTables.Knitting (answered)
open RobustTables.Blame.Answer (onLine_none onLine_note note_keeps note_other note_self)
namespace Answer
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {u u' : Sim J C} {l : p.Party} {z : J.Summary C} {σ : J.Y.Γ.Sig}

/-- The tests of a holder on the form of a summary. -/
abbrev Admits (B : J.Board) (l : p.Party) (z : J.Summary C) : Prop := l ∉ C ∧ B.Stands z.sources z.runs ∧ Allowed C z.claim ∧
  z.talk.length = Checks.depth (G := (J.accounting C).toChecks) (flat C z.claim) + 2
/-- The holder refuses, or it answers by the simulation. -/
def Ends (U : Sets p.Party p.f) (g : Fns J C) (u : Sim J C) (l : p.Party) (z : J.Summary C) (σ : J.Y.Γ.Sig) (r : Option J.Y.Vals) (t : Upper J C) : Prop :=
  let N := Knitting.noted (.summary z) (more g (.summary z)) u.note
  (r = none ∧ ¬ (u.oath.fixed ≠ none ∧ Admits u.board l z ∧ Blame.Passes u.book z.prover (textOf g z) σ) ∧
    (t = u.up ∨ t = (u.up.1, u.log, u.book, N, u.low))) ∨
  Admits u.board l z ∧ ∃ v y, let m := u.log.said.next z.prover (more g (.summary z)) l (fun l' => pointsOf U g u z l') v
    r = some m ∧ t = (u.up.1, answered u.log z.prover (more g (.summary z)) l y m, u.book, N, u.low)
theorem ends {r t} (h : (r, t) ∈ ((right U w Q key g (.inr (.answer l z σ)) (u.up.1, u.log, u.book, u.note, u.low, ())).map
    fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)).support) : Ends U g u l z σ r t := by
  obtain ⟨n, T, _, ⟨F, O⟩, L, b, N, s⟩ := u
  dsimp only [Sim.log, Sim.book, Sim.note, Sim.low] at h
  rw [right_deed U w Q key g (x := .answer l z σ) fun _ e => (by cases e)] at h
  simp only [deed, lawWith_map, PMF.map_comp] at h
  unfold answering at h
  cases hk : O.fixed with
  | none =>
    simp only [hk, Option.elim_none, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff, comp_apply, Prod.mk.injEq] at h
    exact .inl ⟨h.1, fun e => e.1 hk, .inl h.2⟩
  | some k =>
    simp only [hk, Option.elim_some] at h
    by_cases c : Admits F.1 l z
    swap
    · rw [if_neg c] at h
      simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff, comp_apply, Prod.mk.injEq] at h
      exact .inl ⟨h.1, fun e => c e.2.1, .inl h.2⟩
    rw [if_pos c, tower_port_seq _ _ _ _ _ (false_more U w Q key g N s F.1 (z := .summary z) fun _ _ _ => nofun), lawWith_seq, tower_check, PMF.pure_bind] at h
    dsimp only at h
    split_ifs at h with pass
    swap
    · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff, comp_apply, Prod.mk.injEq] at h
      exact .inl ⟨h.1, fun e => pass ⟨e.2.2.1, fun x => e.2.2.2.elim x.2.2.1 x.2.2.2⟩, .inr h.2⟩
    rw [tower_port_seq _ _ _ _ _ (false_world U w Q key g _ s F.1 z.sources z.runs k.1), lawWith_map, tower_answer, PMF.map_comp, PMF.map_comp] at h
    obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 h
    have st : streams O = k := by rw [streams, hk]; rfl
    refine .inr ⟨c, v, z.points U k.2 (falseOf C (low g) (keysIn g) F.1 z.sources z.runs k.1) (more g (.summary z)), ?_⟩
    simp only [pointsOf, worldAt, Sim.oath, Sim.board, st]
    exact ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩

/-- The invariant reads the answers and the record of calls in one clause alone. -/
theorem upheld (h : Upheld U w key g u) {n f L N} (said : ∀ j sm l, L.said j sm l ≠ none → ∃ z : J.Summary C, z.prover = j ∧ Asked g N (.summary z) ∧
    more g (.summary z) = sm ∧ Named u.inside z.sources z.runs ∧ Blame.Lined (Y := J.Y) C (L.said j sm) j (pointsOf U g u z)) :
    Upheld U w key g ⟨n, u.chains, f, u.up.1, L, u.book, N, u.low⟩ :=
  ⟨h.kept, h.sane, h.runs, h.tracks, h.first, h.table, h.vals, h.keys, fun j c r e =>
    let ⟨a, b, t, σ, d, k⟩ := h.proved j c r e; ⟨a, b, t, σ, d, k.leads, k.goes, k.length, k.passes⟩, said⟩
theorem said_note (h : Upheld U w key g u) {N} (m : u.note ⊆ N) : ∀ j sm l, u.log.said j sm l ≠ none → ∃ z : J.Summary C, z.prover = j ∧ Asked g N (.summary z) ∧
    more g (.summary z) = sm ∧ Named u.inside z.sources z.runs ∧ Blame.Lined (Y := J.Y) C (u.log.said j sm) j (pointsOf U g u z) := fun j sm l e =>
  let ⟨z, a, b, c⟩ := h.said j sm l e; ⟨z, a, m b, c⟩
/-- The answers under the label of the summary lie on its polynomial, unless two summaries have one digest. -/
theorem lined (hC : #C ≤ p.f) (h : Upheld U w key g u) (nb : ¬ Clash summaryOf (Knitting.noted (.summary z) (more g (.summary z)) u.note)) :
    Blame.Lined (Y := J.Y) C (u.log.said z.prover (more g (.summary z))) z.prover (pointsOf U g u z) := by
  by_cases e : ∀ l, u.log.said z.prover (more g (.summary z)) l = none
  · exact onLine_none (G := (J.accounting C).veils) hC e _ _
  obtain ⟨l, e⟩ := not_forall.1 e
  obtain ⟨z', -, a, b, -, k⟩ := h.said _ _ l e
  obtain rfl : z' = z := by_contra fun c =>
    nb ⟨_, List.mem_cons_of_mem _ a, _, List.mem_cons_self, fun x => c (by cases x; rfl), nofun, congrArg some b⟩
  exact k
theorem named (h : Upheld U w key g u) (a : Admits u.board l z) : Named u.inside z.sources z.runs := by
  have := a.2.1
  rw [Knitting.stands_congr h.tracks u.board.records] at this
  exact Knitting.named_of this
/-- What stays if the record of calls and the answers alone change. -/
theorem grows {n f L N} (hn : u.count ≤ n) (m : u.note ⊆ N) (said : ∀ j sm l v, u.log.said j sm l = some v → L.said j sm l = some v) :
    Grows u ⟨n, u.chains, f, u.up.1, L, u.book, N, u.low⟩ :=
  ⟨hn, ⟨fun _ => id, subset_rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id, fun _ => subset_rfl,
    fun _ _ o h => ⟨o, h, rfl, List.prefix_refl _⟩⟩, fun _ _ => id, m, fun _ _ => id, fun _ _ => id, rfl, List.Subset.refl _, subset_rfl, fun _ => id, said,
    fun _ => id, fun _ _ => id, fun _ _ => id⟩
end Answer
open Answer

theorem keepsAnswer_of (marginal : Marginal) (recorded : Recorded) : KeepsAnswer := by
  rintro p X J _ _ _ C U w Q ε key g fine ok x u r ⟨n, T, _, t⟩ ⟨l, z, σ, rfl⟩ up - step
  have hC : #C ≤ p.f := (card_le_card fine.sub).trans fine.card.le
  obtain ⟨hn, -, -, -, hT⟩ := recorded p X J C U w Q ε key g fine ok _ u r _ step
  obtain rfl : T = u.chains := hT
  have le : u.count ≤ n := (show n = _ from hn) ▸ le_self_add
  have e := ends (w := w) (Q := Q) (key := key) (σ := σ) (marginal p X J C U w Q ε key g fine ok _ u ▸ (PMF.mem_support_map_iff ..).2 ⟨_, step, rfl⟩)
  have sub := subset_noted (.summary z) (more g (.summary z)) u.note
  rcases e with ⟨-, -, rfl | rfl⟩ | ⟨a, v, y, -, rfl⟩
  · exact ⟨grows le (List.Subset.refl _) fun _ _ _ _ => id, .inr (upheld up up.said)⟩
  · exact ⟨grows le sub fun _ _ _ _ => id, .inr (upheld up (said_note up sub))⟩
  refine ⟨grows le sub fun j sm i x e => note_keeps (G := (J.accounting C).veils) _ _ e, ?_⟩
  by_cases nb : Clash summaryOf (Knitting.noted (.summary z) (more g (.summary z)) u.note)
  · exact .inl (.inl nb)
  refine .inr (upheld up fun j sm i e => ?_)
  by_cases c : j = z.prover ∧ sm = more g (.summary z)
  · obtain ⟨rfl, rfl⟩ := c
    exact ⟨z, rfl, List.mem_cons_self, rfl, named up a, onLine_note (G := (J.accounting C).veils) a.1 (lined hC up nb) v⟩
  · simp only [answered, note_other (G := (J.accounting C).veils) _ c] at e ⊢
    exact said_note up sub j sm i e

theorem onAnswer_of (marginal : Marginal) : OnAnswer := by
  rintro p X J _ _ _ C U w Q ε key g fine ok u ⟨n, T, _, t⟩ l z σ r up step
  have hC : #C ≤ p.f := (card_le_card fine.sub).trans fine.card.le
  have e := ends (w := w) (Q := Q) (key := key) (σ := σ) (marginal p X J C U w Q ε key g fine ok _ u ▸ (PMF.mem_support_map_iff ..).2 ⟨_, step, rfl⟩)
  rcases e with ⟨-, no, e⟩ | ⟨a, v, y, rfl, rfl⟩
  · have none (a b c d f) : False := no ⟨(up.first (b : u.board.Stands z.sources z.runs).1.1).1, ⟨a, b, c, d⟩, f⟩
    rcases e with rfl | rfl <;> exact ⟨rfl, rfl, rfl, fun a b c d f => (none a b c d f).elim⟩
  refine ⟨rfl, rfl, rfl, fun _ _ _ _ _ => ?_⟩
  by_cases nb : Clash summaryOf (Knitting.noted (.summary z) (more g (.summary z)) u.note)
  · exact .inl (.inl nb)
  exact .inr ⟨_, rfl, note_self (G := (J.accounting C).veils) _, onLine_note (G := (J.accounting C).veils) a.1 (lined hC up nb) v⟩

end RobustTables.Passes.Onward
