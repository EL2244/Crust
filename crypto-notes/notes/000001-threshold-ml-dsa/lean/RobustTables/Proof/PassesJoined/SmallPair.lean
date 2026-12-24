import RobustTables.Proof.PassesJoined.SmallCalls
import RobustTables.Proof.Joined.Game.OnPoint

/-! # Both halves of (D3) in the simulated run -/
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

/-- The game below with another record of ideal signatures. -/
def resigned (u : Sim J C) (S : Set (p.Party × p.Party × X.Dispute × X.Both)) : Low J C :=
  ((((u.state.1, { u.state.2.1 with signed := S }, u.state.2.2), u.inside.1.2), u.seats), u.trail)
/-- What a request to sign does. -/
theorem signing_step (m : Lowers U w Q key g) (k : Sworn.Kept C U.1 key (low g) u.state) {j l d mine ψ r} (hj : j ∉ C)
    (h : Step U w Q key g (.inr (.sign j l d mine ψ)) u r u') : let n := d.view.list.coin
    ∃ S, (Holding u.state j n l, (u.state.1, { u.state.2.1 with signed := S }, u.state.2.2)) ∈
        (fixed (low g) (Firm.move C U.1 Q key (.late (.sign j n l)) u.state)).support ∧
      if Sworn.Told u.state j (.inr (.row d mine ψ)) ∧ Holding u.state j n l then
        let D := more g (.sketch s(j, l) d); let t := J.Y.code (.sketch j D (ψ l))
        r ∈ (J.Y.Γ.sign (u.book.key j).2 t).support ∧
          u'.up = (u.up.1, u.log, { u.book with signed := (j, t) :: u.book.signed }, Knitting.noted (.sketch s(j, l) d) D u.note, resigned u S)
      else r = none ∧ u'.up = (u.up.1, u.log, u.book, u.note, resigned u S) := by
  intro n
  obtain ⟨S, e⟩ := Knitting.fixed_sign (C := C) U Q key (low g) u.state j n l
  refine ⟨S, by rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl, ?_⟩
  have e' : lawWith (inner U w Q key g) ((falsePorts u.board).holds j n l) (u.note, u.low, ()) = .pure (Holding u.state j n l, u.note, resigned u S, ()) :=
    (inner_play U w Q key g _ _ _).trans (by rw [below_plain U w Q key _ u.low rfl e, PMF.pure_map]; rfl)
  have v := lower m h
  erw [right_deed U w Q key g (x := .sign ..) fun _ => nofun] at v
  simp only [deed, lawWith_map, PMF.map_comp, signing, if_neg hj] at v
  rw [tower_port_seq _ _ _ _ _ (false_told U w Q key g _ k hj _ _), tower_port_seq _ _ _ _ _ e'] at v
  obtain ⟨n', T, _, w', L', b', N', s'⟩ := u'
  dsimp only
  split_ifs at v ⊢ with c
  · rw [tower_port_seq _ _ _ _ _ (false_more U w Q key g _ _ _ (z := .sketch s(j, l) d) fun _ _ _ => nofun), tower_sign, PMF.map_comp, PMF.mem_support_map_iff] at v
    obtain ⟨σ, a, v⟩ := v
    cases v
    exact ⟨a, rfl⟩
  · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at v
    cases v
    exact ⟨rfl, rfl⟩
/-- What a request for points does. -/
theorem pointing_step (m : Lowers U w Q key g) {i j l d ψ ψ' σ σ' r} (h : Step U w Q key g (.inr (.point i j l d ψ ψ' σ σ')) u r u') :
    (∃ N, u.note ⊆ N ∧ u'.up = (u.up.1, u.log, u.book, N, u.low)) ∧
    (i ∉ C → j ≠ l → ψ ≠ ψ' → Meets C s(j, l) → ∀ k, u.oath.fixed = some k → Blame.Passes u.book j (J.Y.code (.sketch j (more g (.sketch s(j, l) d)) ψ)) σ →
      Blame.Passes u.book l (J.Y.code (.sketch l (more g (.sketch s(j, l) d)) ψ')) σ' → let m := Fixed.masks (low g) d s(j, l)
      r = some (X.R.ptsK.fill 0 U.1 (keysIn g s(j, l)) (k.1.pair s(j, l)) i, X.R.ptsK.fill 0 U.1 m.1 (fun x => (k.1.mask d s(j, l) none x).1) i,
        X.R.ptsL.fill 0 U.1 m.2 (fun x => (k.1.mask d s(j, l) none x).2) i)) := by
  have v := lower m h
  erw [right_deed U w Q key g (x := .point ..) fun _ => nofun] at v
  simp only [deed, lawWith_map, PMF.map_comp, pointing] at v
  obtain ⟨n', T, _, w', L', b', N', s'⟩ := u'
  have ok {j t σ} (a : Blame.Passes u.book j t σ) : J.Y.Γ.checks (u.book.key j).1 t σ ∧ ¬ (True ∧ u.book.Forged j t σ) :=
    ⟨a.1, fun c => a.2.elim c.2.2.1 c.2.2.2⟩
  rcases e : u.oath.fixed with _ | f <;> erw [e] at v
  · simp only [Option.elim_none, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at v
    cases v
    exact ⟨⟨_, List.Subset.refl _, rfl⟩, fun _ _ _ _ _ => nofun⟩
  simp only [Option.elim_some] at v
  split_ifs at v with c
  swap
  · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at v
    cases v
    exact ⟨⟨_, List.Subset.refl _, rfl⟩, fun a b d => (c ⟨a, b, d⟩).elim⟩
  rw [tower_port_seq _ _ _ _ _ (false_more U w Q key g _ _ _ (z := .sketch s(j, l) d) fun _ _ _ => nofun), Knitting.Pointing.check_seq, Knitting.Pointing.check_seq] at v
  split_ifs at v with c'
  · rw [tower_port_map _ _ _ _ _ (false_world U w Q key g _ _ _ _ _ _), PMF.pure_map, PMF.mem_support_pure_iff] at v
    cases v
    refine ⟨⟨_ :: u.note, List.subset_cons_self .., rfl⟩, fun _ _ _ a k e' _ _ => ?_⟩
    cases e'
    simp only [Joint.hand, World.hand, falseOf, Sworn.falseOf, Ledger.named, List.mem_singleton, if_true, if_pos a, maskPoint]
    rfl
  · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at v
    cases v
    exact ⟨⟨_ :: u.note, List.subset_cons_self .., rfl⟩, fun _ _ _ a _ _ x y => (c' ⟨ok x, ok y, fun _ => a⟩).elim⟩
end Small
open Small

theorem onPair_of (marginal : Marginal) : OnPair := fun p X J _ _ _ C U w Q ε key g fine ok u u' up => by
  have m : Lowers U w Q key g := marginal p X J C U w Q ε key g fine ok
  refine ⟨fun j l d mine ψ r hj h => ?_, fun i j l d ψ ψ' σ σ' r h => ?_⟩
  · obtain ⟨S, -, v⟩ := signing_step m up.kept hj h
    have f := step_failed h
    obtain ⟨n', T, _, w', L', b', N', s'⟩ := u'
    dsimp only at v
    split_ifs at v ⊢ with c
    · obtain ⟨a, e⟩ := v
      cases e
      refine ⟨rfl, rfl, rfl, rfl, rfl, or_iff_not_imp_right.2 fun n => .inr (.inr (.inl (f ⟨_, rfl, fun ⟨σ, x, y⟩ => n ⟨σ, x, y, .inr List.mem_cons_self⟩⟩)))⟩
    · obtain ⟨a, e⟩ := v
      cases e
      exact ⟨rfl, rfl, rfl, rfl, rfl, .inr a⟩
  · obtain ⟨⟨N, -, e⟩, v⟩ := pointing_step m h
    exact ⟨still e, v⟩

end RobustTables.Passes.Onward
