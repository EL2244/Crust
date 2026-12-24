import RobustTables.Proof.Sound.TimelyTools

/-! # Progress: the coordinator asks for tags and accounts on the views of its list alone -/
noncomputable section
namespace RobustTables.Sound.Timing
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
variable {p : Profile} {X : Firm p} {α : Type} {L : Listing p → Prop}

/-- The lists whose tags or weights an order reads meet `L`. -/
def On (L : Listing p → Prop) : Bytes ⊕ X.Order → Prop
  | .inr (.late (.tag v ..)) => L v.list
  | .inr (.late (.weights d)) | .inr (.round _ (.sign d ..)) => L d.view.list
  | .inr (.account _ c) => ∀ j d mine ψ, c j = .inr (.row d mine ψ) → L d.view.list
  | _ => True
def On' (L : Listing p → Prop) : X.Deed → Prop | .inl z => On L z | .inr _ => True
/-- No test on the result. -/
abbrev Any {α : Type} : α → Prop := fun _ => True

theorem c_order {x : X.Order} (h : On L (.inr x)) : Calm (On L) (order x) := calm_call h
theorem c_hashed (z : Bytes) : Calm (On L) (hashed (X := X) z) := calm_call trivial
theorem w_orders {x : X.Order} (h : On L (.inr x)) : Work (On L) Any (orders x) := work_lift (c_order h)
theorem w_does {x : X.Office α} (h : Calm (On L) x) : Work (On L) Any (does x) := work_lift h
theorem w_raise (e : Event p) : Work (On (X := X) L) Any (raise e) := work_ite work_throw (work_pure trivial)
theorem w_round (S) (r : X.Round) (h : On L (.inr (.round S r)) := by trivial) : Work (On L) Any (round S r) :=
  work_bind (w_orders h) fun _ => work_bind (w_raise _) fun _ => work_pure trivial
theorem c_verdicts {S} {c : p.Party → X.Fore ⊕ X.Aft} (h : On L (.inr (.account S c))) : Calm (On L) (verdicts S c) := calm_map (c_order h)
theorem w_accounts {S} {c : p.Party → X.Fore ⊕ X.Aft} (h : On L (.inr (.account S c))) : Work (On L) Any (accounts S c) :=
  work_bind (w_does (c_verdicts h)) fun _ => w_raise _
theorem w_examine (S K s a slot) (c : p.Party → X.Claimed) (y) : Work (On L) Any (examine S K s a slot c y) := by
  unfold examine
  refine work_bind (w_orders trivial) fun w => ?_
  have acc {c : p.Party → X.Fore} : Work (On L) Any (accounts S fun j => .inl (c j)) := w_accounts fun _ _ _ _ e => by cases e
  have rest : ∀ {x : X.Work Unit}, Work (On L) Any x → ∀ e, Work (On L) Any (raise e >>= fun _ => x) := fun h e => work_bind (w_raise e) fun _ => h
  dsimp only
  refine work_ite (work_bind acc fun _ => ?_) ?_ <;>
    exact rest (work_ite (work_bind (w_round _ _) fun z => work_ite (work_bind acc fun _ => w_raise _) (w_raise _)) (work_pure trivial)) _
theorem w_settle (b K) : Work (On (X := X) L) Any (settle b K) := work_bind (w_orders trivial) fun r => by
  cases r with
  | none => exact work_pure trivial
  | some y => exact work_throw
theorem c_remake (A a j) (c : X.Claimed) : Calm (On L) (remake (fun z => order (.early z)) A a j c) :=
  only_bind (c_order trivial) fun _ => only_bind (calm_each fun _ => only_ite (c_order trivial) calm_pure) fun _ => trivial
theorem c_rootOf (A b K j o) : Calm (On (X := X) L) (rootOf A b K j o) :=
  only_bind (calm_mapM _ fun _ => only_ite (only_bind (c_remake ..) fun _ => c_order trivial) (c_order trivial)) fun _ => c_order trivial
/-- A batch gives attempts of its own. -/
theorem w_prepare (A b size) : Work (On (X := X) L) (fun x => ∀ y ∈ x, y.attempt ∈ X.attempts b) (prepare A b size) := by
  unfold prepare
  refine work_bind (w_orders trivial) fun _ => work_bind (w_settle _ _) fun _ => work_bind (w_round _ _) fun _ => work_bind (w_orders trivial) fun _ =>
    work_bind (w_does calm_sample) fun K => work_bind (w_settle _ _) fun _ => work_bind (w_round _ _) fun o => work_bind (w_does calm_sample) fun _ =>
    work_bind (w_round _ _) fun _ => work_bind (work_forM _ fun _ => w_examine ..) fun _ => work_bind (w_does (calm_each fun _ => c_rootOf ..)) fun _ =>
    work_bind (w_raise _) fun _ => ?_
  refine Only.mono (work_mapM (T := fun a (y : Stock) => y.attempt = a) _ fun a => work_bind (w_orders trivial) fun _ => work_pure rfl) fun r h x e y hy => ?_
  obtain ⟨a, ha, e⟩ := h x e y hy
  exact e ▸ (List.mem_filter.1 ha).1

theorem w_dispute {W : X.Walk} (h : L W.view.list) : Work (On L) Any (dispute W) := by
  unfold dispute
  refine work_bind (w_round _ _) fun ψ => ?_
  have acc {dl : p.Party → X.Opens} {ψ : p.Party → p.Party → X.Both} {S} {d : X.Dispute} (e : d.view = W.view) : Work (On L) Any (accounts S fun j => .inr (.row d (dl j) (ψ j))) :=
    w_accounts fun _ _ _ _ e' => by cases e'; exact e ▸ h
  dsimp only
  split
  · exact work_bind (w_round _ _ h) fun _ => work_bind (w_orders trivial) fun _ => work_bind (w_does (calm_map (calm_mapM _ fun _ => calm_map (c_order trivial))))
      fun _ => work_bind (w_orders h) fun _ => work_bind (w_raise _) fun _ => acc rfl
  · exact acc rfl
theorem c_digest (k m) : Calm (On (X := X) L) (digest hashed k m) := by
  unfold digest; exact only_bind (c_hashed _) fun _ => only_bind (c_hashed _) fun _ => trivial
theorem c_candidates (k l toss i) : Calm (On (X := X) L) (candidates k l toss i) :=
  only_bind (c_order trivial) fun _ => only_bind (c_digest ..) fun _ => only_bind (calm_each fun _ => by
    unfold challengeOf; exact only_bind (c_hashed _) fun _ => only_bind (c_hashed _) fun _ => trivial) fun _ => trivial
theorem c_assembled (k e v i z) : Calm (On (X := X) L) (assembled k e v i z) := only_bind (c_candidates ..) fun _ => trivial
theorem c_accepts (k m σ) : Calm (On (X := X) L) (accepts hashed 55 k m σ) := by
  unfold accepts verify recompute
  exact only_bind (only_bind (only_bind (c_digest ..) fun _ => only_bind (c_hashed _) fun _ => trivial) fun _ => only_bind (c_hashed _) fun _ => trivial) fun _ => trivial
theorem c_met {v : View p} (h : L v.list) (i) (k : p.Party → X.Keyed) (t) : Calm (On L) (met v i k t) := only_bind (calm_each fun _ => c_order h) fun _ => trivial
theorem c_laneRest (x : Check p) (k : p.Party → X.R.K) (s χ) : Calm (On L) (laneRest x k s χ) := by
  unfold laneRest
  refine only_bind (c_order trivial) fun a => ?_
  dsimp only
  split
  · exact only_bind calm_pure fun _ => trivial
  · exact only_bind (c_verdicts fun _ _ _ _ e => by cases e) fun _ => trivial

theorem o_plain {E : α → Prop} {x : X.Office α} (h : Only (On L) E x) : Only (On' L) E (plain x) :=
  Only.via (G' := On' L) (fun z (h : On L z) => calm_call (x := (.inl z : X.Deed)) h) h
theorem w_works {x : X.Work α} (h : Work (On L) Any x) : Work (On' L) Any (works x) := o_plain h
theorem w_wd {x : X.Office α} (h : Calm (On L) x) : Work (On' L) Any (works (does x)) := w_works (w_does h)
theorem c_laneTest (x : Check p) (k : p.Party → X.R.K) : Calm (On' L) (laneTest' x k) := only_bind (calm_call trivial) fun _ => o_plain (c_laneRest ..)
set_option maxRecDepth 20000 in
theorem c_rescue (v i c) (k : p.Party → X.R.K) (y) : Calm (On' L) (rescue' v i c k y) := by
  unfold rescue'
  dsimp only
  refine only_bind (c_laneTest _ _) fun e => ?_
  refine only_ite calm_pure ?_
  refine only_bind (o_plain (by exact c_order trivial)) fun a => ?_
  exact only_ite (only_bind calm_pure fun _ => trivial) (only_bind (c_laneTest _ _) fun _ => trivial)
theorem w_release (k e m) (ns : List ℕ) {W : X.Walk} (h : L W.view.list) :
    Work (On' L) (fun r => ∀ W', r = .inl W' → L W'.view.list) (release' k e m ns W) := by
  induction ns generalizing W with
  | nil => exact work_pure fun _ e => by cases e; exact h
  | cons n ns ih =>
    unfold release'
    refine work_bind (w_wd (calm_each fun _ => c_order trivial)) fun b => work_bind (w_wd (c_met h ..)) fun no => work_bind (w_wd (c_met h ..)) fun yes =>
      work_ite (ih h) (work_ite (work_bind (w_wd (calm_each fun _ => c_order trivial)) fun _ => work_bind (w_wd (c_assembled ..)) fun _ =>
        work_bind (w_wd (c_accepts ..)) fun _ => work_ite (work_bind (w_works (w_orders trivial)) fun _ => work_pure fun _ e => by cases e)
          (work_bind (work_lift (c_rescue ..)) fun r => ?_))
        (work_bind (w_works (w_dispute h)) fun _ => work_bind (w_works (w_raise _)) fun _ => work_pure fun _ e => by cases e))
    rcases r with _ | ⟨e, z⟩
    · exact work_pure fun _ e => by cases e
    · exact work_bind (w_wd (c_assembled ..)) fun _ => work_pure fun _ e => by cases e
theorem w_rounds (k e toss) (plan : List ℕ) (D) {W : X.Walk} (h : L W.view.list) : Work (On' L) Any (rounds' k e toss plan D W) := by
  induction plan generalizing D W with
  | nil => exact work_pure trivial
  | cons more plan ih =>
    unfold rounds'
    refine work_bind (w_wd (calm_mapM _ fun _ => calm_map (c_candidates ..))) fun picks => ?_
    dsimp only
    split
    · exact work_bind (w_works (w_dispute h)) fun _ => work_pure trivial
    · refine work_bind (w_works (w_round _ _)) fun m => ?_
      split <;> refine work_bind (by first | exact w_wd (c_met (by exact h) ..) | exact work_pure trivial) fun fit => work_ite
        ((w_release k e m _ (by exact h)).bind fun r hr => ?_)
        (work_bind (w_works (w_dispute (by exact h))) fun _ => work_bind (w_works (w_raise _)) fun _ => work_pure trivial)
      all_goals cases r with
        | inl W => exact ih _ (hr W rfl)
        | inr _ => exact work_pure trivial
set_option maxRecDepth 20000 in
theorem c_serve (k e) {l : Listing p} (plan) (h : L l) : Calm (On' (X := X) L) (serve' k e l plan) := by
  unfold serve'
  refine only_bind (Only.calm (?_ : Work (On' L) Any _)) fun r => only_bind (o_plain (by exact c_order trivial)) fun _ => calm_pure
  refine work_bind (w_works (w_round _ _)) fun m => ?_
  dsimp only
  refine work_ite (w_rounds _ _ _ _ _ (by exact h)) ?_
  exact work_bind (w_works (w_dispute (by exact h))) fun _ => work_pure trivial

end RobustTables.Sound.Timing
