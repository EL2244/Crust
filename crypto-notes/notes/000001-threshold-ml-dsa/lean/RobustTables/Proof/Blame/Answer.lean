import RobustTables.Proof.Blame.Tools
import RobustTables.Proof.Blame.AnswerLine

/-! # Step 4 of an account in the simulated run -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Answer
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {u u' : Sim Y C} {l : p.Party} {z : Y.Summary C} {σ : Y.Γ.Sig}

/-- The tests of a holder on the form of a summary. -/
abbrev Admits (F : X.Front) (l : p.Party) (z : Y.Summary C) : Prop := l ∉ C ∧ Y.Stands F z.sources ∧ Checks.Valid (G := (Y.accounting C).toChecks) z.claim ∧
  Checks.Straight (G := (Y.accounting C).toChecks) z.claim ∧ z.talk.length = Checks.depth (G := (Y.accounting C).toChecks) z.claim + 2
/-- The holder refuses, or it answers by the simulation. -/
def Ends (C' : Finset p.Party) (g : Fns Y C) (u : Sim Y C) (l : p.Party) (z : Y.Summary C) (σ : Y.Γ.Sig) (r : Option Y.Vals) (w : Upper Y C) : Prop :=
  let N := Sworn.noted (.summary z) (more g (.summary z)) u.note
  (r = none ∧ ¬ (u.oath.fixed ≠ none ∧ Admits u.front l z ∧ Passes u.book z.prover (textOf g z) σ) ∧
    (w = u.up ∨ w = (u.up.1, u.log, u.book, N, u.state))) ∨
  Admits u.front l z ∧ ∃ v y, let m := u.log.said.next z.prover (more g (.summary z)) l (fun l' => pointsOf C' g u z l') v
    r = some m ∧ w = (u.up.1, answered u.log z.prover (more g (.summary z)) l y m, u.book, N, u.state)
theorem ends {r w} (h : (r, w) ∈ ((right C' Q key g (.inr (.answer l z σ)) (u.up.1, u.log, u.book, u.note, u.state, ())).map
    fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)).support) : Ends C' g u l z σ r w := by
  obtain ⟨n, R, _, ⟨F, O⟩, L, b, N, s⟩ := u
  dsimp only [Sim.log, Sim.book, Sim.note, Sim.state] at h
  rw [right_deed (x := .answer l z σ) fun _ e => (by cases e)] at h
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
    rw [if_pos c, tower_port_seq _ _ _ _ _ (false_more F.1 (z := .summary z) (fun _ _ _ => nofun) N s), lawWith_seq, tower_check, PMF.pure_bind] at h
    dsimp only at h
    split_ifs at h with pass
    swap
    · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff, comp_apply, Prod.mk.injEq] at h
      exact .inl ⟨h.1, fun e => pass ⟨e.2.2.1, fun x => e.2.2.2.elim x.2.2.1 x.2.2.2⟩, .inr h.2⟩
    rw [tower_port_seq _ _ _ _ _ (false_world C' Q key g _ s F.1 z.sources k.1), lawWith_map, tower_answer, PMF.map_comp, PMF.map_comp] at h
    obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 h
    have st : streams O = k := by rw [streams, hk]; rfl
    refine .inr ⟨c, v, z.points C' k.2 (falseOf (low g) (keysIn g) C F.1 z.sources k.1) (more g (.summary z)), ?_⟩
    simp only [pointsOf, Sim.oath, st]
    exact ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩

/-- The invariant reads the answers and the record of calls in one clause alone. -/
theorem upheld (h : Upheld C' key g u) {n f L N} (said : ∀ j sm l, L.said j sm l ≠ none → ∃ z : Y.Summary C, z.prover = j ∧ Asked g N (.summary z) ∧
    more g (.summary z) = sm ∧ Sworn.Named u.state.1 z.sources ∧ Lined C (L.said j sm) j (pointsOf C' g u z)) :
    Upheld C' key g ⟨n, u.chains, f, u.up.1, L, u.book, N, u.state⟩ :=
  ⟨h.kept, h.sane, h.tracks, h.first, h.table, h.vals, h.keys, fun j c r e =>
    let ⟨a, b, t, σ, d, k⟩ := h.proved j c r e; ⟨a, b, t, σ, d, k.leads, k.goes, k.length, k.passes⟩, said⟩
theorem said_note (h : Upheld C' key g u) {N} (m : u.note ⊆ N) : ∀ j sm l, u.log.said j sm l ≠ none → ∃ z : Y.Summary C, z.prover = j ∧ Asked g N (.summary z) ∧
    more g (.summary z) = sm ∧ Sworn.Named u.state.1 z.sources ∧ Lined C (u.log.said j sm) j (pointsOf C' g u z) := fun j sm l e =>
  let ⟨z, a, b, c⟩ := h.said j sm l e; ⟨z, a, m b, c⟩
/-- The answers under the label of the summary lie on its polynomial, unless two summaries have one digest. -/
theorem lined (hC : #C ≤ p.f) (h : Upheld C' key g u) (nb : ¬ Clash summaryOf (Sworn.noted (.summary z) (more g (.summary z)) u.note)) :
    Lined C (u.log.said z.prover (more g (.summary z))) z.prover (pointsOf C' g u z) := by
  by_cases e : ∀ l, u.log.said z.prover (more g (.summary z)) l = none
  · exact onLine_none (G := (Y.accounting C).veils) hC e _ _
  obtain ⟨l, e⟩ := not_forall.1 e
  obtain ⟨z', -, a, b, -, k⟩ := h.said _ _ l e
  obtain rfl : z' = z := by_contra fun c =>
    nb ⟨_, List.mem_cons_of_mem _ a, _, List.mem_cons_self, fun x => c (by cases x; rfl), nofun, congrArg some b⟩
  exact k
theorem named (h : Upheld C' key g u) (a : Admits u.front l z) : Sworn.Named u.state.1 z.sources := by
  have := a.2.1
  rw [stands_congr h.tracks.1] at this
  exact ⟨this.1, this.2.1⟩
/-- What stays if the record of calls and the answers alone change. -/
theorem grows {n f L N} (hn : u.count ≤ n) (m : u.note ⊆ N) (said : ∀ j sm l v, u.log.said j sm l = some v → L.said j sm l = some v) :
    Grows u ⟨n, u.chains, f, u.up.1, L, u.book, N, u.state⟩ :=
  let r := Grows.refl u
  ⟨hn, r.later, r.told, m, r.table, r.vals, rfl, r.signed, r.shown, r.fixed, said⟩
end Answer
open Answer

theorem keepsAnswer_of (marginal : Marginal) (recorded : Recorded) : KeepsAnswer := by
  rintro p X Y C C' Q ε key g fine ok x u r ⟨n, R, _, w⟩ ⟨l, z, σ, rfl⟩ up - step
  have hC : #C ≤ p.f := (card_le_card fine.sub).trans fine.card.le
  obtain ⟨hn, -, -, -, hR⟩ := recorded p X Y C C' Q ε key g fine ok _ u r _ step
  obtain rfl : R = u.chains := hR
  have le : u.count ≤ n := (show n = _ from hn) ▸ le_self_add
  have e := ends (Q := Q) (key := key) (σ := σ) (marginal p X Y C C' Q ε key g fine ok _ u ▸ (PMF.mem_support_map_iff ..).2 ⟨_, step, rfl⟩)
  have sub := subset_noted (.summary z) (more g (.summary z)) u.note
  rcases e with ⟨-, -, rfl | rfl⟩ | ⟨a, v, y, -, rfl⟩
  · exact ⟨grows le (List.Subset.refl _) fun _ _ _ _ => id, .inr (upheld up up.said)⟩
  · exact ⟨grows le sub fun _ _ _ _ => id, .inr (upheld up (said_note up sub))⟩
  refine ⟨grows le sub fun j sm i x e => note_keeps (G := (Y.accounting C).veils) _ _ e, ?_⟩
  by_cases nb : Clash summaryOf (Sworn.noted (.summary z) (more g (.summary z)) u.note)
  · exact .inl (.inl nb)
  refine .inr (upheld up fun j sm i e => ?_)
  by_cases c : j = z.prover ∧ sm = more g (.summary z)
  · obtain ⟨rfl, rfl⟩ := c
    exact ⟨z, rfl, List.mem_cons_self, rfl, named up a, onLine_note (G := (Y.accounting C).veils) a.1 (lined hC up nb) v⟩
  · simp only [answered, note_other (G := (Y.accounting C).veils) _ c] at e ⊢
    exact said_note up sub j sm i e

theorem onAnswer_of (marginal : Marginal) : OnAnswer := by
  rintro p X Y C C' Q ε key g fine ok u ⟨n, R, _, w⟩ l z σ r up step
  have hC : #C ≤ p.f := (card_le_card fine.sub).trans fine.card.le
  have e := ends (Q := Q) (key := key) (σ := σ) (marginal p X Y C C' Q ε key g fine ok _ u ▸ (PMF.mem_support_map_iff ..).2 ⟨_, step, rfl⟩)
  rcases e with ⟨-, no, e⟩ | ⟨a, v, y, rfl, rfl⟩
  · have none (a b c d e f) : False := no ⟨up.first (b : Y.Stands u.front z.sources).1, ⟨a, b, c, d, e⟩, f⟩
    rcases e with rfl | rfl <;> exact ⟨rfl, rfl, rfl, fun a b c d e f => (none a b c d e f).elim⟩
  refine ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => ?_⟩
  by_cases nb : Clash summaryOf (Sworn.noted (.summary z) (more g (.summary z)) u.note)
  · exact .inl (.inl nb)
  exact .inr ⟨_, rfl, note_self (G := (Y.accounting C).veils) _, onLine_note (G := (Y.accounting C).veils) a.1 (lined hC up nb) v⟩

end RobustTables.Blame
