import RobustTables.Proof.Joined.Plan
import MoulinCores.Proof.Counts

/-! # The run with its value shown early and no attempt left out -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open MoulinCores (Costs costs_iff)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} (U : Sets p.Party p.f) (N : ℕ) (key : Key)

/-- One call, with no record of attempts that are left out. -/
def plainHost : (x : Y.Calls C) → X.State × Y.Track × Prop → Y.Over C (Course.Oracle X) Course.Oracle.Val (x.Reply × X.State × Y.Track × Prop) :=
  let play (x : X.Move) (s : X.State) : Y.Over C (Course.Oracle X) Course.Oracle.Val (x.Reply × X.State) := lift (lift (move C U.1 N key x s))
  fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Course.Oracle.Val) (.inl (.inl (.inl z)))))
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> shownMoved Y play x s.1
  | .inr (.inr x), (s, T, broken) => do
    let (r, T, passed) ← running U s.1 (trueUnder key s.2.2) T x
    passed.elim (pure (r, s, T, broken)) fun y => (fun t => (r, t.2, T, broken ∨ Breaks s y.2.1 y.2.2)) <$> play (.pass y.1 y.2.1 y.2.2.first.2) s
/-- No attempt is left out. -/
def Bare (D : Cut) : Prop := ∀ b K, D b = some K → K = ∅
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem Bare.kept {D : Cut} (h : Bare D) (a : Name) : ¬ Omitted X D a := fun ⟨K, e, m⟩ => by
  rw [h _ K e] at m; exact notMem_empty _ m
theorem Bare.leaving {D : Cut} (h : Bare D) (x : Y.Calls C) (hx : ∀ j b K, x ≠ .inr (.inl (.pass j b K))) : Bare (leaving D x) := by
  unfold Course.leaving
  split
  · exact (hx _ _ _ rfl).elim
  · rename_i b _
    intro b' K e
    by_cases q : b' = b
    · subst q
      rw [update_self] at e
      rcases d : D b' with _ | K'
      · rw [d] at e; exact (Option.some.inj e).symm
      · rw [d] at e; exact (Option.some.inj e).symm.trans (h _ _ d)
    · exact h _ _ ((update_of_ne q ..).symm.trans e)
  · exact h
theorem shown_eq {D : Cut} (h : Bare D) (x : Y.Calls C) (s : X.State × Y.Track × Prop) :
    shownHost U N key x (s.1, s.2.1, s.2.2, D) = (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2, leaving D x)) <$> plainHost U N key x s := by
  obtain ⟨s, T, br⟩ := s
  rcases x with z | x | x
  · simp only [shownHost, plainHost, Functor.map_map]; rfl
  · simp only [shownHost, plainHost, Functor.map_map]
  have k := (h.leaving (Y := Y) (C := C) (.inr (.inr x)) nofun).kept (X := X)
  have e₁ : unnamed s.1 (leaving (Y := Y) (C := C) D (.inr (.inr x))) = s.1 := by
    unfold unnamed
    congr 1
    funext y
    split
    · exact if_neg (k _)
    · rfl
  have e₂ (v : Under) : v.less X (leaving (Y := Y) (C := C) D (.inr (.inr x))) = v := by simp only [Under.less, if_neg (k _)]
  have e₃ : BreaksRead (Y := Y) s (leaving (Y := Y) (C := C) D (.inr (.inr x))) = Breaks s := by
    funext b u
    simp only [BreaksRead, Breaks, k, not_false_eq_true, true_and]
  simp only [shownHost, plainHost, e₁, e₂, e₃, _root_.map_bind]
  refine congrArg _ (funext ?_)
  rintro ⟨r, T', _ | y⟩
  · rfl
  · simp only [Option.elim, Functor.map_map]
theorem uncut_eq : uncutHost (Y := Y) (C := C) U N key = plainHost U N key := by
  funext x s
  rw [uncutHost, shown_eq U N key (D := fun _ => none) (fun _ _ => nofun), Functor.map_map]
  exact id_map _
theorem unpassed_cases (x : Y.Calls C) : (∃ j b K, x = .inr (.inl (.pass j b K))) ∨
    (∀ j b K, x ≠ .inr (.inl (.pass j b K))) ∧ unpassed x = call (R := Calls.Reply) x := by
  rcases x with z | x | x
  · exact .inr ⟨nofun, rfl⟩
  · cases x with
    | pass j b K => exact .inl ⟨j, b, K, rfl⟩
    | _ => exact .inr ⟨nofun, rfl⟩
  · exact .inr ⟨nofun, rfl⟩
/-- An adversary that answers the move `pass` itself meets the host with no such record. -/
theorem unpassed_serve {α : Type} (P : Y.Player C α) (s : X.State × Y.Track × Prop) {D : Cut} (h : Bare D) :
    (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1)) <$> (P.via unpassed).serve (shownHost U N key) (s.1, s.2.1, s.2.2, D) = P.serve (plainHost U N key) s := by
  induction P using Prog.induction_do generalizing s D with
  | hp a => rfl
  | hs γ l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih _ s h]
  | hc x k ih =>
    rw [via_bind, via_call, serve_seq, serve_seq, serve_call, _root_.map_bind]
    rcases unpassed_cases x with ⟨j, b, K, rfl⟩ | ⟨no, e⟩
    · exact ih () s h
    · rw [e, serve_call, shown_eq U N key h, bind_map_left]
      exact congrArg _ (funext fun r => ih r.1 r.2 (h.leaving x no))
/-- It makes no more calls. -/
theorem unpassed_calls {α : Type} {P : Y.Player C α} {h h' m : ℕ} (c : P.Calls h h' m) : Player.Calls (P.via unpassed) h h' m := by
  have one {o : Y.Calls C → Bool} {n} (k : Law.Calls o P n) : Law.Calls o (P.via unpassed) n := costs_iff.1 (Costs.via (fun x => by
    rcases unpassed_cases x with ⟨j, b, K, rfl⟩ | ⟨-, e⟩
    · trivial
    · rw [e]; exact Costs.call le_rfl) (costs_iff.2 k))
  exact ⟨one c.1, one c.2.1, one c.2.2⟩

end RobustTables.Knitting
