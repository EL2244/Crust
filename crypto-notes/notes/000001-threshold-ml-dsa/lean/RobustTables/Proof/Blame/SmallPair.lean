import RobustTables.Proof.Blame.SmallMoves
import RobustTables.Proof.Sworn.OnPoint

/-! # Both halves of (D3) in the simulated run -/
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
namespace Small
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {u u' : Sim Y C}

/-- What a request to sign does. -/
theorem signing_step (m : Lowers C' Q key g) (k : Kept C C' key (low g) u.state) {j l d mine ψ r} (hj : j ∉ C)
    (h : Step C' Q key g (.inr (.sign j l d mine ψ)) u r u') : let n := d.view.list.coin
    ∃ S, (Sworn.Holding u.state j n l, (u.state.1, { u.state.2.1 with signed := S }, u.state.2.2)) ∈
        (fixed (low g) (Firm.move C C' Q key (.late (.sign j n l)) u.state)).support ∧
      let s : X.State := (u.state.1, { u.state.2.1 with signed := S }, u.state.2.2)
      if Sworn.Told u.state j (.inr (.row d mine ψ)) ∧ Sworn.Holding u.state j n l then
        let D := more g (.sketch s(j, l) d); let t := Y.code (.sketch j D (ψ l))
        r ∈ (Y.Γ.sign (u.book.key j).2 t).support ∧
          u'.up = (u.up.1, u.log, { u.book with signed := (j, t) :: u.book.signed }, Sworn.noted (.sketch s(j, l) d) D u.note, s)
      else r = none ∧ u'.up = (u.up.1, u.log, u.book, u.note, s) := by
  intro n
  obtain ⟨S, e⟩ := fixed_sign C' Q key g u.state j n l
  refine ⟨S, by rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl, ?_⟩
  have e' : lawWith (inner C' Q key g) ((falsePorts u.front).holds j n l) (u.note, u.state, ()) =
      .pure (Sworn.Holding u.state j n l, u.note, (u.state.1, { u.state.2.1 with signed := S }, u.state.2.2), ()) :=
    (inner_play C' Q key g _ _ _).trans (by rw [e, PMF.pure_map])
  have w := lower m h
  erw [right_deed (x := .sign ..) fun _ => nofun] at w
  simp only [deed, lawWith_map, PMF.map_comp, signing, if_neg hj] at w
  rw [tower_port_seq _ _ _ _ _ (false_told C' Q key g _ k hj _ _), tower_port_seq _ _ _ _ _ e'] at w
  obtain ⟨n', R, _, w', L', b', N', s'⟩ := u'
  dsimp only
  split_ifs at w ⊢ with c
  · rw [tower_port_seq _ _ _ _ _ (false_more _ (z := .sketch s(j, l) d) (fun _ _ _ => nofun) _ _), tower_sign, PMF.map_comp, PMF.mem_support_map_iff] at w
    obtain ⟨σ, a, w⟩ := w
    cases w
    exact ⟨a, rfl⟩
  · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at w
    cases w
    exact ⟨rfl, rfl⟩
/-- What a request for points does. -/
theorem pointing_step (m : Lowers C' Q key g) {i j l d ψ ψ' σ σ' r} (h : Step C' Q key g (.inr (.point i j l d ψ ψ' σ σ')) u r u') :
    (∃ N, u.note ⊆ N ∧ u'.up = (u.up.1, u.log, u.book, N, u.state)) ∧
    (i ∉ C → j ≠ l → ψ ≠ ψ' → Meets C s(j, l) → ∀ k, u.oath.fixed = some k → Passes u.book j (Y.code (.sketch j (more g (.sketch s(j, l) d)) ψ)) σ →
      Passes u.book l (Y.code (.sketch l (more g (.sketch s(j, l) d)) ψ')) σ' → let m := Fixed.masks (low g) d s(j, l)
      r = some (X.R.ptsK.fill 0 C' (keysIn g s(j, l)) (k.1.pair s(j, l)) i, X.R.ptsK.fill 0 C' m.1 (fun x => (k.1.mask d s(j, l) none x).1) i,
        X.R.ptsL.fill 0 C' m.2 (fun x => (k.1.mask d s(j, l) none x).2) i)) := by
  have w := lower m h
  erw [right_deed (x := .point ..) fun _ => nofun] at w
  simp only [deed, lawWith_map, PMF.map_comp, pointing] at w
  obtain ⟨n', R, _, w', L', b', N', s'⟩ := u'
  have ok {j t σ} (a : Passes u.book j t σ) : Y.Γ.checks (u.book.key j).1 t σ ∧ ¬ (True ∧ u.book.Forged j t σ) :=
    ⟨a.1, fun c => a.2.elim c.2.2.1 c.2.2.2⟩
  rcases e : u.oath.fixed with _ | f <;> erw [e] at w
  · simp only [Option.elim_none, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at w
    cases w
    exact ⟨⟨_, List.Subset.refl _, rfl⟩, fun _ _ _ _ _ => nofun⟩
  simp only [Option.elim_some] at w
  split_ifs at w with c
  swap
  · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at w
    cases w
    exact ⟨⟨_, List.Subset.refl _, rfl⟩, fun a b d => (c ⟨a, b, d⟩).elim⟩
  rw [tower_port_seq _ _ _ _ _ (false_more _ (z := .sketch s(j, l) d) (fun _ _ _ => nofun) _ _), Pointing.check_seq, Pointing.check_seq] at w
  split_ifs at w with c'
  · rw [tower_port_map _ _ _ _ _ (false_world C' Q key g _ _ _ _ _), PMF.pure_map, PMF.mem_support_pure_iff] at w
    cases w
    refine ⟨⟨_ :: u.note, List.subset_cons_self .., rfl⟩, fun _ _ _ a k e' _ _ => ?_⟩
    cases e'
    simp only [World.hand, falseOf, Ledger.named, List.mem_singleton, if_true, if_pos a, maskPoint]
    rfl
  · simp only [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at w
    cases w
    exact ⟨⟨_ :: u.note, List.subset_cons_self .., rfl⟩, fun _ _ _ a _ _ x y => (c' ⟨ok x, ok y, fun _ => a⟩).elim⟩
end Small
open Small

theorem onPair_of (marginal : Marginal) : OnPair := fun p X Y C C' Q ε key g fine ok u u' up => by
  have m : Lowers C' Q key g := marginal p X Y C C' Q ε key g fine ok
  refine ⟨fun j l d mine ψ r hj h => ?_, fun i j l d ψ ψ' σ σ' r h => ?_⟩
  · obtain ⟨S, -, w⟩ := signing_step m up.kept hj h
    have f := step_failed h
    obtain ⟨n', R, _, w', L', b', N', s'⟩ := u'
    dsimp only at w
    split_ifs at w ⊢ with c
    · obtain ⟨a, e⟩ := w
      cases e
      refine ⟨rfl, rfl, rfl, or_iff_not_imp_right.2 fun n => .inr (.inr (f ⟨_, rfl, fun ⟨σ, x, y⟩ => n ⟨σ, x, y, .inr List.mem_cons_self⟩⟩))⟩
    · obtain ⟨a, e⟩ := w
      cases e
      exact ⟨rfl, rfl, rfl, .inr a⟩
  · obtain ⟨⟨N, -, e⟩, w⟩ := pointing_step m h
    refine ⟨?_, w⟩
    obtain ⟨n', R, _, w', L', b', N', s'⟩ := u'
    cases e
    exact ⟨rfl, rfl, rfl, rfl⟩

end RobustTables.Blame
